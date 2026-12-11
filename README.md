# Scalar MinGRU True-Online SARSA

Agda2HS implementation of an action-count-agnostic scalar-action-value learner. The model combines a linear observation encoder, PufferLib-style MinGRU recurrence, highway output interpolation, and a list-valued action head. It has no CNN, IQN, dueling head, quantile head, epsilon-greedy exploration, or n-step return.

## Numeric representation

The runtime uses the Agda2HS prelude types according to their mathematical roles:

- **Haskell.Prelude.Int** for signed seeds and Philox keys.
- **Haskell.Prelude.Nat** for nonnegative counters, episode/step/noise coordinates, action indices, lengths, and CHAD variable indices.
- **Haskell.Prelude.Bool** for flags.
- **Haskell.Prelude.Double** for continuous model values: weights, biases, gates, probabilities, traces, gradients, optimizer state, and Gaussian noise.
- **Haskell.Prelude.Integer** remains available as the arbitrary-precision signed scalar and participates in the same audited copy boundary; the hot learner path does not replace machine Int or counter Nat with it.

Continuous neural values are genuinely fractional. Keeping them in Int without a fixed-point format would change the mathematics. No Q26, Q24, or other Q.M.N format remains.

The only host-side operations are qualified Prelude division, exp, log, and sqrt from GHC base. Hackage packages are reference material only; no Hackage package is imported as a learner runtime dependency. Philox itself remains a pure Agda Nat specification with modulo-2^32 word reduction and no Random123 runtime library.

## Recurrent cell

The recurrent implementation follows the MinGRU/PufferNet step:

- Linear input projections produce candidate, update-gate, and highway-gate preactivations.
- Candidate is x + 1/2 for nonnegative preactivation and sigmoid for negative preactivation.
- Update and highway gates use the stable sigmoid 1 / (1 + exp(-x)).
- Recurrent state update is h' = h + z * (candidate - h).
- Output is highway * h' + (1 - highway) * encodedInput.

There is no independent GeLU, ReLU, tanh, or SiLU block. Hidden width is currently one; action count is represented by a list.

## Policy and learning rule

The policy computes scalar action values, applies sparsemax probabilities, and samples by inverse CDF. It does not use argmax or epsilon-greedy. Sparsemax is the Tsallis-entropy q=2 policy. Its matching Munchausen dual q-log has index q*=0, so ln_0(p)=p-1; the correction is alpha * tau * (pi(a|s) - 1).

Learning is on-policy scalar SARSA(lambda). The model stores the pending action, value, and Munchausen probability term. When the next observation and sampled next action arrive, the previous transition is updated using that sampled action's value. Terminal transitions bootstrap from zero and clear Dutch traces.

The eligibility update follows True-Online SARSA/Dutch-trace structure:

    e <- gamma*lambda*e + (1 - alpha*gamma*lambda*(e dot g))*g
    theta <- theta + alpha*(delta + Q - Qold)*e - alpha*(Q - Qold)*g

The SARSA increment is an ascent direction. Before passing it to the descent-form optimizer, the implementation negates it into a loss gradient: (Q - Qold) * gradQ - (delta + Q - Qold) * trace. One global StoSignSGD-v2-style update then subtracts the signed, noise-perturbed loss gradient, with a beta2-damped coordinatewise envelope and decoupled L2 decay.

## Philox and factorized noise

Philox4x32-10 is a pure Agda Nat implementation. Each arithmetic word is explicitly reduced to 32 bits; the ten-round schedule, multiply-high/low steps, and XOR operations normalize in Agda. The learner uses signed Int keys and Nat counters. Identical keys and coordinates reproduce identical noise independent of evaluation order, supporting common random numbers and antithetic experiments.

Factorized Gaussian weight noise uses bounded-rejection Marsaglia polar sampling, which produces two standard-normal variates without trigonometric functions. The Fortunato transform sign(x) * sqrt(abs(x)) is applied to sampled normals. CI checks Philox4x32-10 against Random123 reference vectors and checks the deterministic normal sample stream's approximate mean and variance.

Random123 and other Hackage resources are references, never runtime dependencies.

## Canonical Kelly objective

For a simple return R, wealth changes by gross factor 1 + R. Canonical full-Kelly utility is per-transition log-wealth growth:

    r_K(R) = log(1 + R)
    L_K(R) = -log(1 + R)

The SARSA update uses r_K as its reward (maximization convention); L_K is the corresponding loss under minimization. The domain condition is 1 + R > 0, equivalently R > -1. Returns outside this domain represent zero or negative gross wealth and are inadmissible; the implementation does not clip them to an arbitrary floor.

This is the textbook Kelly log-growth criterion, not a robust TD-error loss and not a learned exposure estimator. It is valid only when the supplied environment reward is a dimensionless simple return. For arbitrary shaped RL rewards, log(1 + R) has no Kelly interpretation. With discount gamma < 1, SARSA learns discounted log-growth; exact undiscounted finite-horizon Kelly accumulation uses gamma = 1.

Foundational reference: J. L. Kelly Jr., “A New Interpretation of Information Rate,” Bell System Technical Journal 35(4), 917–926 (1956), DOI 10.1002/j.1538-7305.1956.tb03809.x. Busseti, Ryu, and Boyd, “Risk-Constrained Kelly Gambling,” The Journal of Investing 25(3), 118–134 (2016), develops drawdown-constrained alternatives and discusses fractional Kelly as a risk-reduction heuristic. This learner uses fixed canonical full-Kelly log growth, not fractional Kelly.

## Iterative cotangent evaluator and affine boundary

The recurrent Q expression is assembled as a cotangent AST over shared parameter variables. cotTape constructs a reverse tape and exact worklist fuel; cotangentWorklist accumulates cotangents iteratively. The CHAD root and reflected whitelist cover the AST, tape rules, and evaluator closure. No handwritten recursive BPTT is used.

A single generic split2 is the only scalar-copy interface. Its explicit duplicator argument is accepted only for audited Int, Integer, Bool, Nat, and Double primitives. The reflected audit rejects a raw duplicator used outside the first argument of split2. The contraction whitelist names those five scalar types.

## Build and target

CI extracts with pinned Agda2HS and typechecks/compiles using GHC 9.14.1. The x86-64 build uses -O2 -fasm -XStrictData -mavx2; non-x86 targets omit the AVX2 option. An AVX2-capable processor is required for the x86-64 build. FMA remains disabled to avoid fused multiply-add rounding changes. StrictData makes fields strict; -O2 already enables -funbox-small-strict-fields for eligible strict fields, so the more aggressive global -funbox-strict-fields switch is not used.

GHC's native backend is retained as the default. LLVM is not enabled without measurements showing a benefit for this scalar/list-based learner. The Haskell side uses GHC base only.
