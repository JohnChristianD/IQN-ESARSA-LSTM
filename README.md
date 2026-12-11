# Scalar MinGRU True-Online Tsallis-q Munchausen SARSA

Agda2HS implementation of an action-count-agnostic scalar-action-value learner. The runtime combines a linear observation encoder, a one-unit PufferLib-style MinGRU/highway cell, a list-valued action head, full-support Tsallis-q policy sampling, factorized parameter noise, and true-online SARSA(\(\lambda\)).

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

The learner is sampled on-policy scalar SARSA. It stores the pending action, Q estimate, and matching Tsallis q-log Munchausen correction; the next sampled action supplies the bootstrap value. Terminal transitions bootstrap from zero and clear Dutch traces.

For each observation, let \(\pi_{\tau,2}(a\mid s)=\operatorname{sparsemax}(Q(s,\cdot)/\tau)_a\), and let \(V_{\tau,2}(s)=\sum_b\pi_{\tau,2}(b\mid s)Q(s,b)\). For selected action \(a_t\), the Munchausen correction is \(m_t=\alpha_M(Q_t-V_{\tau,2}(s_t))\). Then:

    rK_t = log(1 + R_t)
    delta = rK_t + m_t + gamma * (Q_(t+1) - m_(t+1)) - Q_t
    e_t = gamma * lambda * e_(t-1)
          + (1 - eta * gamma * lambda * dot(e_(t-1), gradQ_t)) * gradQ_t
    lossGradient = (Q_t - Qold) * gradQ_t
                   - (delta + Q_t - Qold) * e_t

Here \(\eta\) is the learning rate used in the Dutch-trace correction. The implementation negates the SARSA ascent increment into lossGradient before passing it to the optimizer's descent interface. The trace and correction terms follow the true-online SARSA construction, but the final parameter displacement is supplied by StoSignSGD's stochastic sign rule rather than Seijen's ordinary learning-rate-scaled gradient step. This is therefore a true-online trace adaptation with a different optimizer, not an exact reproduction of Seijen's complete update. The nonlinear recurrent Q network also lies outside the linear-function-approximation forward-view equivalence theorem; no convergence theorem is claimed here.

The runtime calls \(\log(1+R_t)\) directly. Therefore \(R_t>-1\) is an input precondition, not a dynamically enforced guard: kellyReturnAdmissible is available as a predicate, but stepModelRaw does not reject inadmissible rewards. Shaped rewards require an explicit return mapping before they can be interpreted as Kelly wealth returns.

## Full-support Tsallis-q and Munchausen

The action policy maximizes expected Q plus Tsallis entropy at index \\(q_*=1/2\\), paired with its dual q-log index \\(q=3/2\\). Use the standard entropy normalization

    S_(1/2)(pi) = 2 * (sum_a sqrt(pi_a) - 1).

The first-order condition gives a single threshold \\(\\lambda>\\max_a Q_a\\):

    pi(a|s) = (tau / (lambda - Q(s,a)))^2
    sum_a pi(a|s) = 1.

Equivalently, set \\(g_a=(Q_{max}-Q_a)/\\tau\\) and \\(z=(\\lambda-Q_{max})/\\tau\\). Then

    sum_a 1 / (z + g_a)^2 = 1
    pi(a|s) = 1 / (z + g_a)^2.

The mass function is strictly decreasing in \\(z>0\\). For \\(n\\) actions, its unique root lies in \\((0,n]\\): it diverges at the lower endpoint because at least one gap is zero, while its value at \\(n\\) is at most \\(1/n\\). The implementation uses a fixed 64-step bisection driven by a finite list. It needs only addition, multiplication, division, comparison, and list traversal for policy construction; there is no exponential, logarithm, square root, polynomial approximation, sorting, or new foreign numeric import in this policy.

The matching dual q-log Munchausen term is computed from the same threshold:

    tau * ln_(3/2)(pi_i)
      = 2 * tau * (1 - 1/sqrt(pi_i))
      = 2 * tau * (1 - z - g_i)
      = 2 * (Q_i + tau - lambda).

Substitution removes the square root, so both action probabilities and the q-log correction share one rational threshold solve. The sampled on-policy SARSA update uses \\(\\alpha_M\\tau\\ln_{3/2}\\pi(a\\mid s)\\) for the pending and bootstrap actions. This is a full-support Tsallis/q-Munchausen SARSA adaptation, not the published MVI(q) value-iteration algorithm or an exact reproduction of q-Munchausen-DQN: the bootstrap remains the next sampled SARSA action, not the paper's full policy expectation and target-update machinery.

The mathematical support claim assumes \\(\\tau>0\\) and finite Q scores: every exact probability is positive. The implementation uses IEEE `Double`, so an extreme score gap can underflow to machine zero; there is no algorithmic sparse support threshold or deliberate zero-probability action. `Hyper` remains a plain record, so positive temperature is a documented caller precondition, not a checked smart-constructor invariant.
## Factorized NoisyNet parameters

The layer uses Fortunato-style factorized Gaussian noise:
- \(f(x)=\operatorname{sign}(x)\sqrt{|x|}\);
- weight perturbation \(\epsilon^w_{ij}=f(\epsilon_i)f(\epsilon_j)\);
- bias perturbation \(\epsilon^b_j=f(\epsilon_j)\).

The factorization uses an input-noise term and output-noise term per layer. A counter-addressed perturbation vector is keyed by episode and held fixed across all recurrent frames in that episode, so the recurrent policy sees one coherent noisy parameterization rather than frame-wise resampling. This is a recurrent exploration adaptation of the factorized NoisyNet parameterization, not an exact reproduction of every NoisyNet-DQN training detail. Repeated keys and coordinates reproduce the same sample. The Gaussian pair is generated by bounded-rejection Marsaglia polar sampling with a finite 64-attempt bound and deterministic zero fallback; finite-grid Philox values make the resulting normal sample an approximation.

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

The runtime cotangent path is non-\(\Sigma\): a cotangent expression tree is converted into a tape tree, then traversed by an explicit iterative worklist carrying Nat handles into a scalar arena. Addition shares its incoming handle through the audited split2 dupNat boundary; multiplication creates two distinct cotangent scalars. The current representation is not yet a canonical flattened/normal-form tape: tape construction is recursive, and the scalar arena and worklist are list-backed with linear lookup/append costs.

This is an implementation prototype, not a completed CHAD correctness result. The missing theorem is a correspondence between worklist accumulation and the derivative semantics of the evaluated cotangent expression, including a proof that the generated fuel is sufficient for every pending node. Do not treat the current implementation as a canonical normalizing or cache-optimal CHAD engine.

Sigma remains in the separate object-language/reflection metatheory where existential and dependent-pair syntax is modeled; it is not part of the runtime cotangent representation.

## Church thesis and quote operators: scope

The source contains a small object-language AST with quote, step, and reflect nodes, bounded evaluators, and a realization-conditional CT lemma. That lemma derives CT for a function only after receiving an explicit closed normal program and a proof that it realizes the function on every input. It does not establish the internal Church thesis for arbitrary functions.

This is a prototype interface, not a completed port of Pédrot's LICS 2024 development. The current object language has syntax, closedness and normal-form predicates, encoding, and bounded numeric step/reflect searches. It does not supply the paper's complete typed MLTT judgments, exact quotation reduction system, or logical-relations proof. The conditional CT lemma consumes a realization witness; it does not prove that every function has such a program.

The paper's quote/step/reflect operators are primitive type-theoretic syntax with specified typing and operational semantics. A faithful port first formalizes those judgments and reduction relations, then proves preservation, strong normalization, canonicity, and the logical-relation result. Agda global rewrite rules are type-preserving conversion rules applied after ordinary reduction; --confluence-check checks confluence conditions, not termination. The existing qStep/SMN rewrites are unrelated to Pédrot's quote-operator semantics. Adding arbitrary kernel conversion rules would not establish the paper's consistency, strong-normalization, canonicity, or CT theorems.

The source contains no Markov-principle postulate or substitute. Its bounded interpreter search returns an option with an explicit fuel-bounded trace; it does not infer an unbounded termination witness from double negation. For decidable \(P:\mathbb{N}\to\mathsf{Bool}\), Markov's principle is the unbounded-search implication
\[
\neg\neg\bigl(\exists n:\mathbb{N}.\;P(n)\bigr)\;\to\;\exists n:\mathbb{N}.\;P(n).
\]
This is not derivable in Heyting arithmetic in general. Bounded fuel search is constructive, but is not a general replacement for MP. MP is nevertheless compatible with recursive Church's Thesis in Heyting arithmetic under number-realizability; this is a consistency result for that arithmetic theory, not a derivation of MP and not a model of this repository's MLTT quote-operator extension. There is no single canonical constructive substitute; retain no MP axiom unless a specific theorem requires this exact decidable-predicate schema and an appropriate model.

No universe-resizing axiom or resizing rewrite is present. The reflected universe list admits only lzero, lsuc, and level join for type-level inspection; it does not assert a resizing equivalence. Distinguish (i) a mathematical resizing principle stating that a proposition is equivalent to a small proposition from (ii) strong Voevodsky-style resizing rules that change the universe assignment of types. TypeTopology's Size development uses the former as a mathematical principle and separates it from the latter syntax-level rules; published UniMath analysis distinguishes strong RR1/RR2 from weak resizing and notes the separate univalence-consistency problem. Agda's universe checks remain enabled. The four-type affine Data contraction policy is a syntactic runtime-use restriction, not a universe axiom. It therefore neither proves nor refutes consistency of any resizing scheme. There is no resizing extension whose consistency could be proved here. Any future resizing principle requires an exact formulation and a separate relative-consistency model. Negative polarity alone does not make postulates mutually consistent: for example, \(\neg P\) and \(\neg\neg P\) are incompatible.

## Build and verification

CI typechecks the standalone proof metatheory and canonical learner theorem layer with Agda2HS, extracts the canonical learner, then typechecks and compiles the generated Haskell with GHC. There is no standalone Haskell smoke-test or regression executable; verification remains at the Agda proof/typechecking layer and the extracted-module typecheck/compile boundary. Affine contraction and rewrite checks live in the Agda reflection audit and are checked by Agda itself rather than duplicated as shell text-match policies.

The pinned compiler wrapper uses -O2 -fasm -XStrictData and conditionally -mavx2 on x86-64. FMA remains disabled. -O2 enables eligible small strict-field unboxing; no blanket claim is made that all fields become unboxed. -mavx2 is an ISA feature selection, not a cross-CPU floating-point determinism guarantee. The native GHC backend remains the default; LLVM is not enabled without benchmarks.
