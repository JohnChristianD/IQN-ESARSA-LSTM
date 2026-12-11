# Integer MinGRU True-Online SARSA

Agda2HS implementation of an action-count-agnostic, scalar-action-value recurrent learner. The current model is a scalar-width PufferNet-style network: linear observation encoder, PufferLib MinGRU state update, highway output interpolation, and a list-valued linear action head. It contains no CNN, IQN, dueling head, quantile head, epsilon-greedy exploration, or n-step return.

The executable path currently uses signed Q26 fixed-point integers. Runtime arithmetic is integer-valued. The foreign host boundary uses `Data.Bits` for bit operations and qualified `Prelude` only for exact `Integer` setup arithmetic; machine-width learner values use `Haskell.Prelude.Int`.

## Recurrent cell

The recurrent implementation follows the MinGRU/PufferNet step used by PufferLib:

- Linear input projections produce candidate, update-gate, and highway-gate preactivations.
- Candidate is x + 1/2 for nonnegative preactivation and the stable sigmoid derived from the Q26 exponential approximation for negative preactivation.
- Update and highway gates use the same integer sigmoid approximation.
- Recurrent state update is h' = h + z * (candidate - h).
- Output is highway * h' + (1 - highway) * encodedInput.

There is no independent GeLU, ReLU, tanh, or SiLU block and no CNN. The candidate's piecewise mapping and sigmoid gates are part of the MinGRU cell, not separate activation layers.

PufferLib's MinGRU and PufferNet structure are the reference. This is a one-dimensional Q26 adaptation, not a byte-for-byte copy of the vectorized CUDA/C implementation. Hidden width is currently one. The action head is a list, so action count is not fixed by a record layout.

The concrete rounded state transition is an endomorphism on the Q26 state type. MinGruStep stores one such transition, and appendMinGruSteps composes sequences by chronological list append. Exact monoid laws are proved in CanonicalLearnerTheorems.agda. This is intentionally a free monoid of actual rounded endomorphisms: Q26 multiply-and-shift rounds, so associativity of a compact pair-of-coefficients representation must not be assumed.

## Policy and learning rule

The policy computes scalar action values for the current recurrent state and chooses an action by sparsemax probabilities and inverse-CDF sampling. It does not use argmax or epsilon-greedy. Sparsemax is the Tsallis-entropy q=2 policy. Its matching Munchausen term uses the dual q-log index q*=2-q=0, for which ln_0(p)=p-1 exactly. Thus the correction is alpha*tau*(pi(a|s)-1), with the next-state correction carrying the opposite sign. No natural-log approximation is used in this sparsemax Munchausen term.

The transition is on-policy scalar SARSA(lambda). The model stores the pending action, value, and log policy probability. When the next observation and sampled next action arrive, the previous transition is updated using that sampled action's value. Terminal transitions bootstrap from zero and clear Dutch traces.

The eligibility update follows True-Online SARSA / Dutch-trace structure:

    e <- gamma*lambda*e + (1 - alpha*gamma*lambda*(e dot g))*g
    theta <- theta + alpha*(delta + Q - Qold)*e - alpha*(Q - Qold)*g

The scalar TD error includes the Munchausen log-policy terms. The learner sends the resulting corrected score through one global StoSignSGD-v2-style update rather than using separate optimizers for different layers or parameter groups.

## NoisyNet and common random numbers

Noise is generated from counter-addressed Philox4x32-10, implemented as a pure Agda `Nat` core in the Philox section. Each intermediate word is explicitly reduced modulo 2^32, and the ten-round key schedule, multiply-high/low steps, and XOR operations are reducible by Agda. The extraction uses this same Agda definition; it does not carry a second Haskell Philox implementation or a Hackage Random123 runtime dependency. The implementation is checked against Random123 v1.07 / Hackage zero and nonzero 4x32 reference vectors.

The counter is addressed by key words plus episode, step, noise-site, and block coordinates. Identical keys and coordinates reproduce the same noise independent of iteration order, allowing paired policies and evaluation runs to share common random numbers. Antithetic mode negates selected centered noise lanes. Factorized Gaussian weight noise first samples standard-normal values with the bounded-rejection Marsaglia polar method from counter-addressed Philox Q26 uniforms. Each accepted polar pair yields two normal variates without trigonometric evaluation. The Fortunato transform f(x)=sign(x)*sqrt(abs(x)) is then approximated by a bounded piecewise-linear integer square-root map.

CI executes .ci/PhiloxSmoke.hs against the published zero-key, zero-counter Philox4x32-10 reference vector: 6627e8d5, e169c58d, bc57ac4c, 9b00dbd8.

## Global optimizer and Kelly log-growth objective

All mean and noise-scale parameters share one global optimizer. Momentum is absent (beta1=0). The per-parameter envelope is updated by a decaying maximum of absolute gradient magnitude; the perturbation vector is counter-based; the update uses the sign of gradient plus envelope-scaled noise. Decoupled L2 weight decay is applied uniformly to every parameter.

The update kernel is the beta1=0 specialization of the StoSignSGD-v2 equation. It uses the supplied gradient, updates the coordinatewise envelope by a beta2-damped maximum, obtains signed Q26 perturbations from Philox, and applies decoupled L2 decay. The supplied gradient is the True-Online SARSA/Dutch-trace correction, not a minibatch gradient. Its finite Q26 noise lies on [-1,1), and signAff returns zero on an exact tie; the paper's continuous-uniform unbiasedness identity remains a separate proof obligation for this discrete implementation.

The transition reward is a dimensionless simple return R in Q26 units. With wealth update W[t+1] = W[t] * (1 + f*R[t]), the finite-horizon Kelly objective maximizes expected log terminal wealth. Since wealth compounds multiplicatively, this is equivalent to maximizing the sum of per-transition log returns:

    J_Kelly(π; f) = E_π[Σ_t log(1 + f*R_t)]
    L_Kelly(π; f) = -J_Kelly(π; f)

The long-run form maximizes asymptotic average expected log growth. The per-transition utility `log(1 + f*R)` is therefore the Kelly reward. The current SARSA implementation applies its configured discount factor γ to future rewards; it exactly matches the undiscounted finite-horizon Kelly objective only when γ = 1. With γ < 1 it learns a discounted log-growth variant, not canonical long-run Kelly. The usual positive-gross-wealth constraint `1 + f*R > 0` applies on every transition. In this implementation `champHyper` fixes `f = 1/2` (`kellyExposureDivisor = 2`). That is a fixed half-Kelly exposure, not an estimate of the full-Kelly-optimal fraction: the learner does not optimize f from the return distribution. The exposure divisor is configurable.

`kellyReturnAdmissibleQ26` exposes the positive-wealth check. Positive gross wealth is passed to `qlogUnitAff` without clipping. `kellyRuinWealthFloor` supplies a finite sentinel only when gross wealth is nonpositive, making the extracted function total; this sentinel is an engineering convention, not the Kelly utility at bankruptcy. Valid task data must satisfy the positive-wealth condition if the exact Kelly objective is intended.

## Iterative cotangent evaluator

The recurrent Q expression is assembled across stored episode frames as one cotangent AST with shared parameter variables. cotTape constructs a reverse tape and exact worklist fuel; cotangentWorklist accumulates cotangents iteratively. The CHAD root and whitelist enumerate this AST, constructors, tape rules, and evaluator dependencies. There is no handwritten BPTT recursion.

This is an in-repository iterative reverse-cotangent evaluator over a fixed-point computational graph. Its Q26 multiply rule is a straight-through fixed-point cotangent rule; it is not a claim that a discontinuous rounded integer function has an ordinary derivative over the integers. The episode frame tape grows with episode length. The current design trades memory for replaying the complete recurrent expression under the current parameter values.

## Source organization

`CanonicalLearnerMonolith.agda` has three domain sections: Section I contains metatheory and metaprogramming (including the reflection/manifest closure at the end, where the quoted runtime declarations are already in scope); Section II contains the pure Philox4x32-10 specification and Q26 adapters; Section III contains the RNN learner and iterative CHAD runtime. Shared Agda2HS primitives remain in a short host prelude. No additional Agda module is required.

## Numeric policy

- Runtime values are integers, booleans, lists, and products.
- No `Float`, `Double`, `Rational`, or `Real` values cross the Agda2HS runtime boundary.
- `champHyper` retains Q26 as its default representation. The `exp`, `log`, sigmoid, and Kelly exposure/log-growth helpers derive their fractional shift from `qOne`; CI checks these scalar kernels at both Q26 and Q8.24. The whole learner still has Q26-specific noise, sparsemax, initializer, cotangent, and optimizer constants, so it is not yet end-to-end Q-format agnostic.
- The exponential uses symmetric ln(2) range reduction: `k = floor(x/ln(2) + 1/2)`, so `|r| <= ln(2)/2`, followed by the diagonal `[3/3]` Padé rational. For `exp(-x)`, it evaluates `(120 - 60r + 12r² - r³)/(120 + 60r + 12r² + r³)`, then applies the binary shift `2^-k`. All runtime operations and coefficients are integer fixed-point.
- The logarithm normalizes `x = 2^k*m`, `m in [1,2)`, evaluates the standard identity `ln(m) = 2*atanh((m-1)/(m+1))` with odd-power coefficients generated at the active fixed-point scale, and adds `k*ln(2)`.
- Sigmoid follows PufferLib's stable `exp(-abs(x))` identity. No host `Floating` operation or trigonometric call occurs at runtime.
- Rational trigonometry, including spread and quadrance, remains appropriate for geometric constructions and angle-free trigonometric identities. It is not an evaluator for exp/log/sigmoid, so it is not substituted for the scalar learner's logarithmic kernel; no unused geometry layer is added.
- Roots use integer arithmetic. Marsaglia polar supplies the Gaussian variates; the Fortunato signed-square-root transform uses the project's bounded integer square-root approximation.
- The only general division path is the approved signed-64 libdivide implementation: one-time descriptor generation followed by a branchfree multiply/shift quotient.
- `.ci/TranscendentalSmoke.hs` checks Q26 exponential, logarithm, and sigmoid errors against independent test-only Double calculations and checks moments of a fixed Marsaglia sample stream.
- GHC compiles extracted code with `-O2 -fasm -XStrictData`. `StrictData` makes extracted constructor fields strict to weak head normal form; use explicit lazy field annotations only where a field must remain lazy. GHC `-O2` enables `-funbox-small-strict-fields` where eligible; only suitable strict, pointer-sized fields may be unpacked. `List Int` remains an ordinary linked list.
- CI enforces the integer-only numeric boundary and reflected Agda runtime/rewrite manifests. It does not restrict source imports with a separate allowlist.

## Constructive theorem layer

All neural-network-specific statements are in CanonicalLearnerTheorems.agda; TheoremsMonolith.agda remains the general logic/metatheory layer. The theorem module proves MinGRU sequence-monoid laws and constructive dependent-choice rollout/invariant statements.

The TypeTopology interface retained in the monolith is the decidability-of-non-continuity proposition for f : N-infinity -> N:

    not continuous(f)  +  not-not continuous(f)

This erased interface records the TypeTopology theorem statement; it is not a local proof of the full TypeTopology development. The upstream module is parameterized by function extensionality. It does not establish not-WLPO as a corollary of MLTT plus funext.

## References

### Recurrent network and reinforcement learning

- Feng et al., Were RNNs All We Needed? (2024): https://arxiv.org/abs/2410.01201
- PufferLib MinGRU/PufferNet implementation: https://github.com/PufferAI/PufferLib
- Munchausen Reinforcement Learning: https://arxiv.org/abs/2007.14430
- Kelly Jr., A New Interpretation of Information Rate, Bell System Technical Journal 35(4), 917–926 (1956), DOI: https://doi.org/10.1002/j.1538-7305.1956.tb03809.x
- Sparsemax: https://arxiv.org/abs/1602.02068
- Fortunato et al., Noisy Networks for Exploration: https://arxiv.org/abs/1706.10295
- CleanRL Rainbow/NoisyLinear reference: https://github.com/vwxyzjn/cleanrl
- True Online TD(lambda) / SARSA(lambda): https://jmlr.org/papers/v17/14-488.html
- Elsayed, Vasan, and Mahmood, Streaming Deep Reinforcement Learning Finally Works (2024): https://arxiv.org/abs/2410.14606
- Yu, Pan, Liu, and Zhang, StoSignSGD (2026): https://arxiv.org/abs/2604.15416

### Randomness, neural libraries, and automatic differentiation

- Hackage Random123: https://hackage.haskell.org/package/Random123
- Hackage math-functions (algorithm/API comparison only; not imported): https://hackage.haskell.org/package/math-functions
- Haskell Random123 source: https://github.com/fjarri/haskell-random123
- Stack extra-deps configuration: https://docs.haskellstack.org/en/stable/configure/yaml/project/#extra-deps
- Lux.jl: https://lux.csail.mit.edu/
- Grenade on Hackage: https://hackage.haskell.org/package/grenade
- HaskTorch on Hackage: https://hackage.haskell.org/package/hasktorch
- Reactant.jl: https://github.com/EnzymeAD/Reactant.jl
- Smeding and Vakar, Efficient CHAD: https://arxiv.org/abs/2307.05738

This repository uses Nix and does not depend on Random123 at runtime; the hand-written integer Philox implementation keeps the original host imports unchanged. A Stack consumer can add Random123 as an optional independent cross-check:

    extra-deps:
      - Random123-0.2.0

### Constructive continuity and quotation

- Escardo, TypeTopology, DecidabilityOfNonContinuity: https://martinescardo.github.io/TypeTopology/TypeTopology.DecidabilityOfNonContinuity.html
- Pedrot, Upon This Quote I Will Build My Church Thesis (LICS 2024): https://github.com/ppedrot/quote-mltt-lics24

The monolith now contains a one-universe `MLTTTerm` syntax with dependent products, Sigma, Nat, Empty, identity, and the `mlQuote`, `mlStep`, and `mlReflect` operators. `mlClosedn` and `mlIsNf` encode the closedness and DNF/neutral guards used by the quotation rules. `mlQuoteKernel` quotes closed normal terms after erasing binder annotations. `mlStepKernel` searches fuel in increasing order, and `mlReflectKernel` builds the corresponding `mlQEvalTerm` trace syntax.

`CT` is the sole public computability statement and lives in `Prop`: one outer squash encloses the complete dependent package of a program code and its per-input fuel witnesses. Thus none of those computational witnesses can be eliminated into runtime data. `mlttProgramCT` maps a program-realization certificate into `CT`; no untruncated computational `CTSigma` interface is exported. `--prop` supplies proof-irrelevant `Prop`.

This is a partial syntax and operator layer, not a complete port of Pédrot's development. The current kernels use the repository's abstract `qStep` interface. The monolith does not yet provide the universal MLTT evaluator, the full eta-contraction behavior of Pédrot's `erase`, a typing judgement for every MLTT constructor, or the logical-relations proof of canonicity and consistency. In particular, `mlStepKernel` and `mlReflectKernel` compute only when the abstract `qStep` equations expose a bounded halting trace. Agda's built-in reflection API remains a separate compile-time facility. The monolith opts into Agda's builtin `--erased-funext`, `--erased-quotients`, and `--erased-propext` interfaces; it imports `Agda.Builtin.Erased.Funext`, `Agda.Builtin.Erased.Quotient`, and `Agda.Builtin.Erased.Propext` instead of defining replacement extensionality principles.
