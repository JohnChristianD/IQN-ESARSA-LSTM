# Scalar MinGRU True-Online q-Munchausen SARSA

Agda2HS implementation of an action-count-agnostic scalar-action-value learner. The runtime combines a linear observation encoder, a one-unit PufferLib-style MinGRU/highway cell, a list-valued action head, sparsemax policy sampling, factorized parameter noise, and true-online SARSA(\(\lambda\)).

This is a specific on-policy SARSA adaptation of q-Munchausen and NoisyNet components; it is not an exact reproduction of the original q-Munchausen-DQN or NoisyNet-DQN training pipeline.

## Numeric representation

The Agda2HS prelude types are used according to their roles:

- `Haskell.Prelude.Int`: signed Philox keys/seeds.
- `Haskell.Prelude.Nat`: nonnegative episode/step/noise coordinates, sample and action indices, list lengths, worklist indices, and shared cotangent handles.
- `Haskell.Prelude.Integer`: arbitrary-precision signed integer available at the audited affine-copy boundary; it is not the default hot-path integer.
- `Haskell.Prelude.Bool`: flags and masks.
- `Haskell.Prelude.Double`: continuous weights, gates, probabilities, traces, cotangents, optimizer values, and noise scales.

No Q26, Q24, or other Q.M.N representation remains. Continuous neural quantities require fractional values; substituting machine `Int` would change the model. The native math boundary uses GHC `base` operations for division, `exp`, `log`, and `sqrt`. Hackage remains reference material only, not a learner runtime dependency.

Philox uses four 32-bit counter lanes. Each `Nat` coordinate is reduced modulo \(2^{32}\); callers must keep coordinates within that range when unique counter addressing is required. Reuse or wraparound repeats a counter lane and can repeat samples.

The reflected contraction whitelist is exactly `Bool`, `Nat`, `Int`, and `Integer`. `Double` remains a primitive scalar type but is not in the Data contraction policy. One generic `split2` receives an explicit duplicator for one of the four approved types. The reflected audit rejects raw duplicators outside the first runtime argument of `split2`.

## PufferLib MinGRU/highway cell

The recurrent cell follows PufferLib 5.0's MinGRU kernel:
- candidate transform: `x + 0.5` for nonnegative preactivation, sigmoid for negative preactivation;
- update gate: sigmoid;
- recurrent state: `h' = h + z * (candidate - h)`;
- highway output: `s * h' + (1 - s) * encodedInput`.

This is the kernel recurrence, with a narrower one-unit implementation and explicit linear projections. It is not a claim that the whole learner architecture is identical to PufferNet.

## True-Online SARSA(lambda)

The learner is on-policy scalar SARSA. It stores the pending action, Q estimate, and Munchausen correction; the next sampled action supplies the bootstrap value. Terminal transitions bootstrap from zero and clear Dutch traces.

The update uses Kelly log-growth and the Dutch eligibility trace. Let \(R_t\) be the environment's dimensionless simple return, \(m_t = \alpha_M\tau(\pi_t(a_t\mid s_t)-1)\) the q-log Munchausen correction, and \(Q_t\) the selected action value:

    rK_t = log(1 + R_t)
    delta = rK_t + m_t + gamma * (Q_(t+1) - m_(t+1)) - Q_t
    e_t = gamma * lambda * e_(t-1)
          + (1 - eta * gamma * lambda * dot(e_(t-1), gradQ_t)) * gradQ_t
    lossGradient = (Q_t - Qold) * gradQ_t
                   - (delta + Q_t - Qold) * e_t

Here \(\eta\) is the learning rate used in the Dutch-trace correction. The implementation negates the SARSA ascent increment into `lossGradient` before passing it to the optimizer's descent interface. It applies this formula to a nonlinear recurrent Q network; the original exact online-forward-view equivalence result is not claimed, and no convergence theorem is established here.

The runtime calls \(\log(1+R_t)\) directly. Therefore \(R_t>-1\) is an input precondition, not a dynamically enforced guard: `kellyReturnAdmissible` is available as a predicate, but `stepModelRaw` does not reject inadmissible rewards. Shaped rewards require an explicit return mapping before they can be interpreted as Kelly wealth returns.

## q-Munchausen and sparsemax

The policy scales scalar Q scores by temperature `tau`, applies sparsemax, and samples by inverse CDF. It does not use argmax or epsilon-greedy. The current Tsallis index is `q = 2`, the sparsemax case; the dual q-log index is `q* = 0`, so `ln_0(p) = p - 1`. The Munchausen term is `alpha * tau * (pi(a|s) - 1)`. The same `tau` appears in score scaling and the correction.

This is the (q=2) sparsemax policy with the dual q-log convention (q^*=2-q=0). The same temperature (	au) scales Q scores and the Munchausen correction. This is a q-Munchausen reward/target correction adapted to sampled on-policy SARSA. It should not be labelled as the original q-Munchausen-DQN algorithm, which has its own off-policy Q-learning and target-network machinery.

## Factorized NoisyNet parameters

The layer uses Fortunato-style factorized Gaussian noise:
- (f(x)=\operatorname{sign}(x)\sqrt{|x|});
- weight perturbation (\epsilon^w_{ij}=f(\epsilon_i)f(\epsilon_j));
- bias perturbation (\epsilon^b_j=f(\epsilon_j)).

The factorization uses an input-noise term and output-noise term per layer. The implementation stores a separate counter-addressed noise vector on each recurrent frame. Thus it applies Fortunato's factorized parameterization, but noise is resampled per frame rather than holding one coherent perturbed parameter vector across a whole recurrent rollout. It is a per-frame NoisyNet adaptation, not the policy-consistent deep-exploration mechanism of the original paper. Repeated keys and coordinates reproduce the same sample. The Gaussian pair is generated by bounded-rejection Marsaglia polar sampling with a finite 64-attempt bound and deterministic zero fallback; finite-grid Philox values make the resulting normal sample an approximation.

Sparse initialization retains zero bias means. Bias noise scales remain active, so biases are perturbed around zero; this is a deliberate SparseInit hybrid, not Fortunato's exact default bias-mean initialization. The 5% target is rounded down from total weight slots, with a minimum of five connections to preserve one connection in the encoder, candidate, update gate, highway gate, and action head. For tiny networks this connectivity floor can exceed 5% density. The layer-aware mask is applied at initialization only; all retained model parameters remain trainable.

## StoSignSGD-v2 and decoupled L2

The optimizer is the `beta1 = 0` specialization of StoSignSGD-v2. With (g_t) denoting the loss gradient:

    m_t = g_t
    G_t = max(beta2 * G_(t-1), abs(m_t))
    n_t ~ Uniform([-1, 1])
    theta_(t+1) = theta_t
                 - lr * sign(m_t + G_t * n_t)
                 - lr * l2Decay * theta_t

The L2 term is decoupled from the stochastic sign direction. There is no first-moment state; `beta2` controls the damped coordinatewise envelope. This is not AdamW and not the general `beta1 > 0` StoSignSGD-v2 variant.

## Kelly log-growth and Markowitz

For a dimensionless simple return (R), full-Kelly wealth growth is `log(1 + R)`; the corresponding minimization loss is `-log(1 + R)`. The admissible domain is (R > -1). This has a Kelly interpretation only when the environment reward is a simple return on wealth, not for arbitrary shaped RL rewards. With discount `gamma < 1`, the learner optimizes discounted log-growth; ordinary finite-horizon Kelly accumulation uses `gamma = 1`.

Markowitz mean-variance selection is related but is not generally identical. For portfolio return (R_p=w^\top r), a small-return expansion gives:

    E[log(1 + R_p)]
      ~= w' * mu - 0.5 * w' * (Sigma + mu * mu') * w

When the (\mu\mu^\top) term is small relative to (\Sigma), this is approximated by (w^\top\mu - \tfrac12 w^\top\Sigma w), a particular mean-variance objective. The exact log-growth criterion retains higher-order distributional effects and the positive-gross-wealth domain; Markowitz's quadratic criterion is an approximation/alternative portfolio objective, not a synonym for Kelly.

References:
- J. L. Kelly Jr., “A New Interpretation of Information Rate,” *Bell System Technical Journal* 35(4), 917–926 (1956), DOI: https://doi.org/10.1002/j.1538-7305.1956.tb03809.x.
- H. Markowitz, “Portfolio Selection,” *The Journal of Finance* 7(1), 77–91 (1952), DOI: https://doi.org/10.1111/j.1540-6261.1952.tb01525.x.

## Non-sigma iterative CHAD

The runtime CHAD representation is a cotangent AST, iterative tape, and explicit worklist. Cotangent scalars are stored once in a scalar arena; the worklist carries `Nat` handles. Add-node fan-out copies only the handle. Multiplication emits two distinct cotangent values through a single-input/multi-output scalar primitive. The live CHAD path does not use dependent `Sigma` data and does not include `Double` in the contraction whitelist.

This describes the implementation shape, not a completed CHAD correctness proof: the repository still needs a theorem relating the iterative worklist's accumulated cotangents to the derivative semantics of the evaluated cotangent expression. The list-backed arena also has linear lookup/append costs; it is not yet a cache-optimal unboxed vector implementation.

`Sigma` remains in the separate object-language/reflection metatheory where existential and dependent-pair syntax is modeled; that is not the runtime CHAD representation.

## Church thesis and quote operators: scope

The source contains a small object-language AST with `quote`, `step`, and `reflect` nodes, together with bounded evaluators and a realization-conditional CT lemma. The lemma derives CT for a function given an explicit closed, normal program and a proof that it realizes the function on every input. It does not establish the internal Church thesis for arbitrary functions.

This is a prototype interface, not a completed port of Pédrot's LICS 2024 development. The current object language has a syntax AST, closedness and normal-form predicates, an encoding, and bounded numeric step/reflect searches. It does not yet supply the paper's complete typed MLTT judgment, exact quotation reduction system, or logical-relations proof. The conditional CT lemma consumes a realization witness; it does not prove that every function has such a program.

The paper's quote/step/reflect operators are primitive type-theoretic syntax with carefully specified typing and operational semantics. The correct port is to formalize those judgments and reduction relations first, then prove their preservation/normalization properties. Agda's global rewrite rules are type-preserving conversion rules applied after ordinary reduction, and `--confluence-check` checks confluence conditions, not termination. The existing qStep/SMN rewrites are not the paper's quote-operator semantics; adding arbitrary kernel equations as conversion rules would not reproduce its consistency, strong-normalization, canonicity, or CT result.

The source contains no Markov-principle postulate or substitute. Its bounded interpreter search returns an option with a fuel-bounded trace; it does not infer an unbounded termination witness from double negation. No MP is needed for that bounded computation. For decidable (P:mathbb{N}	omathrm{Bool}), Markov's principle is the unbounded-search implication (
eg
eg(exists n.,P(n))	oexists n.,P(n)). It is not intuitionistically derivable in general and has distinct propositional, Boolean, and realizability/model-computable variants. There is no single canonical constructive replacement; retain none unless a specific theorem requires a named variant with a model/consistency argument.

No universe-resizing axiom or resizing rewrite is present. The reflected universe list admits only `lzero`, `lsuc`, and level join for type-level inspection; it does not assert a resizing equivalence. Agda's universe checks remain enabled. The four-type affine Data contraction policy is a term-use restriction, not a universe axiom, so the two mechanisms are orthogonal in this source. There is no resizing extension whose consistency could be proved here. Any future resizing rule requires an exact formulation and a separate relative-consistency model. Negative polarity alone does not make postulates mutually consistent: for example, (
eg P) and (
eg
eg P) are incompatible.

## Build and verification

CI checks the documentation and Nix closure, host numeric boundary, four-type affine contraction policy, global rewrite whitelist, and theorem modules. It then extracts the canonical learner, typechecks and compiles the generated Haskell, and runs a base-only regression executable against that extracted module. The regression suite checks Philox4x32-10 reference vectors, sparsemax examples, Kelly domain/log-growth behavior, deterministic finite Gaussian samples, and the True-Online loss-gradient sign. These tests verify selected concrete cases; they do not establish statistical distributional equivalence or learner convergence.

The pinned compiler wrapper uses `-O2 -fasm -XStrictData` and conditionally `-mavx2` on x86-64. FMA remains disabled. `-O2` enables eligible small strict-field unboxing; no blanket claim is made that all fields become unboxed. `-mavx2` is an ISA feature selection, not a cross-CPU floating-point determinism guarantee. The native GHC backend remains the default; LLVM is not enabled without benchmarks.
