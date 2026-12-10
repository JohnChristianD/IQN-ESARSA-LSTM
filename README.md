# Integer MinGRU True-Online SARSA

Agda2HS implementation of an action-count-agnostic, scalar-action-value recurrent learner. The current model is a scalar-width PufferNet-style network: linear observation encoder, PufferLib MinGRU state update, highway output interpolation, and a list-valued linear action head. It contains no CNN, IQN, dueling head, quantile head, epsilon-greedy exploration, or n-step return.

The executable path uses signed Q26 fixed-point integers. Runtime arithmetic is integer-valued. The foreign host boundary keeps the repository's original Data.Bits, Data.Int, Data.Word, and Prelude imports.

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

The counter is addressed by key words plus episode, step, noise-site, and block coordinates. Identical keys and coordinates reproduce the same noise independent of iteration order, allowing paired policies and evaluation runs to share common random numbers. Antithetic mode negates selected centered noise lanes. Factorized Gaussian weight noise uses the Fortunato transform f(x)=sign(x)*sqrt(abs(x)), approximated by a bounded piecewise-linear integer square-root map. Its Gaussian-like input is a twelve-uniform sum, centered and scaled in Q26.

CI executes .ci/PhiloxSmoke.hs against the published zero-key, zero-counter Philox4x32-10 reference vector: 6627e8d5, e169c58d, bc57ac4c, 9b00dbd8.

## Global optimizer and robust TD score

All mean and noise-scale parameters share one global optimizer. Momentum is absent (beta1=0). The per-parameter envelope is updated by a decaying maximum of absolute gradient magnitude; the perturbation vector is counter-based; the update uses the sign of gradient plus envelope-scaled noise. Decoupled L2 weight decay is applied uniformly to every parameter.

The update kernel is the beta1=0 specialization of the StoSignSGD-v2 equation: the supplied gradient is used directly, the coordinatewise envelope is updated by a beta2-damped maximum, Philox supplies the signed Q26 perturbation, and decoupled L2 decay is applied. The supplied gradient is the learner's robust-score-weighted True-Online SARSA/Dutch-trace correction, not a minibatch gradient. Its finite Q26 noise lies on [-1,1), and signAff returns zero on an exact tie; the paper's continuous-uniform unbiasedness identity therefore remains a separate proof obligation for this discrete implementation.

The robust score is the derivative of the project-defined Kelly log-quadratic loss

    L_kappa(delta) = (kappa^2 / 2) * log(1 + (delta/kappa)^2)

with its score clipped to a bounded interval. The integer implementation uses an odd bounded score and an integer logarithm approximation. This bounded-score property is useful for martingale-difference control, but it is not itself a martingale CLT proof. Such a theorem additionally needs predictable quadratic-variation convergence and the conditional Lindeberg condition; those remain explicit hypotheses in the theorem interface.

## Iterative cotangent evaluator

The recurrent Q expression is assembled across stored episode frames as one cotangent AST with shared parameter variables. cotTape constructs a reverse tape and exact worklist fuel; cotangentWorklist accumulates cotangents iteratively. The CHAD root and whitelist enumerate this AST, constructors, tape rules, and evaluator dependencies. There is no handwritten BPTT recursion.

This is an in-repository iterative reverse-cotangent evaluator over a fixed-point computational graph. Its Q26 multiply rule is a straight-through fixed-point cotangent rule; it is not a claim that a discontinuous rounded integer function has an ordinary derivative over the integers. The episode frame tape grows with episode length. The current design trades memory for replaying the complete recurrent expression under the current parameter values.

## Source organization

`CanonicalLearnerMonolith.agda` has three domain sections: Section I contains metatheory and metaprogramming (including the reflection/manifest closure at the end, where the quoted runtime declarations are already in scope); Section II contains the pure Philox4x32-10 specification and Q26 adapters; Section III contains the RNN learner and iterative CHAD runtime. Shared Agda2HS primitives remain in a short host prelude. No additional Agda module is required.

## Numeric policy

- Runtime values are integers, booleans, lists, and products.
- No `Float`, `Double`, `Rational`, or `Real` values cross the Agda2HS runtime boundary.
- `exp`, `log`, and sigmoid are integer-Q26 approximations. No host `Floating` operation or trigonometric function is used at runtime.
- The exponential uses a range-reduced Cephes-style polynomial. The logarithm uses a normalized atanh series through t^15. Sigmoid uses the stable exponential identity.
- Rational trigonometry, including spread and quadrance, is not part of the learner's current numerical path. Those operations replace angle-based trigonometry in geometric problems; they do not supply exponential, logarithm, or sigmoid.
- Roots use integer arithmetic. The factorized Gaussian transform uses the project's bounded integer square-root approximation.
- The only general division path is the approved signed-64 libdivide implementation: one-time descriptor generation followed by a branchfree multiply/shift quotient.
- `.ci/TranscendentalSmoke.hs` checks Q26 exponential, logarithm, and sigmoid errors against independent test-only Double calculations.
- The CI workflow checks opaque Agda2HS host code and the reflected Agda runtime/rewrite manifests.

The exponential uses a Cephes-style range-reduced polynomial with Q26 integer coefficients. The logarithm normalizes its positive input into [1, 2) and evaluates the atanh series through t^15, where t = (m - 1)/(m + 1). The stable sigmoid derives from exp(-abs(x)) and integer division. These kernels use signed Q26 integers at runtime. Their approximation tests use Double only as an independent CI oracle.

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
- Sparsemax: https://arxiv.org/abs/1602.02068
- Fortunato et al., Noisy Networks for Exploration: https://arxiv.org/abs/1706.10295
- CleanRL Rainbow/NoisyLinear reference: https://github.com/vwxyzjn/cleanrl
- True Online TD(lambda) / SARSA(lambda): https://jmlr.org/papers/v17/14-488.html
- Elsayed, Vasan, and Mahmood, Streaming Deep Reinforcement Learning Finally Works (2024): https://arxiv.org/abs/2410.14606
- Yu, Pan, Liu, and Zhang, StoSignSGD (2026): https://arxiv.org/abs/2604.15416

### Randomness, neural libraries, and automatic differentiation

- Hackage Random123: https://hackage.haskell.org/package/Random123
- Hackage math-functions: https://hackage.haskell.org/package/math-functions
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

`CTSigma` is the computational form that exposes a program code and per-input fuel witnesses. `CTExists` is the proposition-valued truncated form. It hides the program witness and truncates each computation witness. `--prop` supplies proof-irrelevant `Prop`; `ctSigmaToCTExists` maps computational evidence into the truncated statement.

This is a partial syntax and operator layer, not a complete port of Pédrot's development. The current kernels use the repository's abstract `qStep` interface. The monolith does not yet provide the universal MLTT evaluator, the full eta-contraction behavior of Pédrot's `erase`, a typing judgement for every MLTT constructor, or the logical-relations proof of canonicity and consistency. In particular, `mlStepKernel` and `mlReflectKernel` compute only when the abstract `qStep` equations expose a bounded halting trace. Agda's built-in reflection API remains a separate compile-time facility.
