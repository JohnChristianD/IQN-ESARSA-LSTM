### Constructive Payoff-and-Deadline Replacement for 3SRD Matt Parker Hasktorch Physics

Never evaluate a game mechanic at its average roll ($`f(\mathbb{E}[X])`$). Evaluate the exact rational payoff functional $`\mathbb{E}[\Phi(X)]`$ directly on the discrete roll distribution $`p(x)`$, then optimize finite-horizon survival against ruin.

#### 1. Universal Single-Action Payoff Functional (Attacks, Crits, Saves, SR, Concealment, DR, Skills)

Let $`X \in \{1,\dots,s\}`$ have discrete PMF $`p(x)`$ (standard $`1/s`$, Fortune, Misfortune, or rolled sum), with independent binary gates $`g_{\mathrm{SR}}`$ (Spell Resistance pass probability) and $`g_{\mathrm{miss}}`$ (concealment / miss-chance pass probability), flat damage reduction or energy resistance $`R \ge 0`$, and target threshold $`T`$:

```math
\mathbb{E}[\Phi] = g_{\mathrm{SR}} \, g_{\mathrm{miss}} \sum_{x=1}^{s} p(x) \, \Phi(x)
```

where the piecewise outcome map $`\Phi(x)`$ instantiates every D&D 3.x / PF1e mechanic:

- **Skill / Ability / Concentration / Caster-Level / CMB Check** (no auto-1 or auto-20 except PF1e CMB):
```math
\Phi_{\mathrm{check}}(x) = u_{\mathrm{pass}} \, \mathbf{1}_{[x \ge T]} + u_{\mathrm{fail}} \, \mathbf{1}_{[x < T]}
```

- **Attack Roll with Threat Range $`[t_{\mathrm{crit}}, s]`$, Confirmation Prob $`p_{\mathrm{conf}}`$, and Multiplier $`m_{\mathrm{crit}} \in \{2,3,4\}`$** (Nat-1 auto-miss, Nat-$`s`$ auto-hit):
```math
\Phi_{\mathrm{atk}}(x) = \mathbf{1}_{[x > 1]} \, \mathbf{1}_{[x \ge T \lor x = s]} \Bigl( \max(0, D - R) + \mathbf{1}_{[x \ge t_{\mathrm{crit}}]} \, p_{\mathrm{conf}} \bigl(\max(0, m_{\mathrm{crit}} D - R) - \max(0, D - R)\bigr) \Bigr)
```

- **Saving Throw (Negates, Save-or-Die, or Save-for-Half)** with enemy save success prob $`q_{\mathrm{save}} = \sum_{y=2}^{s} p_{\mathrm{enemy}}(y)\,\mathbf{1}_{[y \ge T_{\mathrm{DC}} \lor y = s]}`$:
```math
\Phi_{\mathrm{save}} = (1 - q_{\mathrm{save}})\, u_{\mathrm{fail}} + q_{\mathrm{save}} \, u_{\mathrm{pass}}, \qquad u_{\mathrm{pass}}^{\mathrm{half}} = \max\!\bigl(0,\, \lfloor D / 2 \rfloor - R\bigr)
```

- **Iterative Full-Attack Sequence** ($`k = 1 \dots N_{\mathrm{atk}}`$ swings at descending BAB thresholds $`T_k = T_1 + 5(k-1)`$): sum $`\mathbb{E}[\Phi_{\mathrm{atk}}^{(k)}]`$ (or convolve the discrete damage PMFs when checking exact kill probabilities).

#### 2. Multi-Round Convex Payoff & $G/G/1/K$ Replacement (Bar-Bounded Cap-Safe Survival)

Let $`K_{\mathrm{you}}`$ be your finite HP / save-survival buffer, $`h`$ the round horizon bar, and $`B_t`$ the cumulative damage/incapacitation load at round $`t`$. Replace unbounded $`\min \mathbb{E}[\mathrm{TTK}_{\mathrm{enemy}}]`$ with:

```math
\pi^* = \arg\max_{\pi} \; \mathbb{P}\!\Bigl(\mathrm{TTK}_{\mathrm{enemy}}(\pi) \le h \;\land\; \mathrm{TTK}_{\mathrm{enemy}}(\pi) < \mathrm{TTK}_{\mathrm{you}}(\pi) \;\land\; \max_{0 \le t \le h} B_t(\pi) < K_{\mathrm{you}}\Bigr)
```

Across multiple active enemies $`i \in \{1,\dots,m\}`$ generating incoming arrival threat rates $`\lambda_i`$ and deadlines $`D_i`$, focus fire by **Generalized $`c\mu`$ / Earliest Lethal Deadline** rather than raw SRPT ($`\arg\min \mathbb{E}[\mathrm{TTK}_i]`$):

```math
\text{Target priority} = \arg\max_i \frac{\lambda_i}{\mathbb{E}[\mathrm{TTK}_i]} \qquad \text{(breaking ties to smallest slack } D_i - \mathrm{TTK}_i\text{)}
```

### Exact Algebraic Identities for Arbitrary Fortune, Disadvantage, Rounding & Threshold Policy

Let $`n \ge 1`$ agents each roll $`d \ge 1`$ independent fair $`s`$-sided dice ($`s \ge 2`$), giving $`K = n \cdot d`$ total rolls $`X_1, \dots, X_K \sim \mathrm{Unif}\{1,\dots,s\}`$, with:
- Fortune (highest): $`M_{K,s} = \max(X_1, \dots, X_K)`$
- Misfortune (lowest): $`L_{K,s} = \min(X_1, \dots, X_K)`$

#### 1. Exact Finite-$`s`$ Expectation (Telescoping & Birthday-Paradox + Gap-Symmetry)

```math
\begin{aligned}
\mathbb{E}[M_{K,s}]
  &= s - \frac{1}{s^K} \sum_{j=1}^{s-1} j^K \\
  &= \frac{s+1}{s^K} \sum_{r=1}^{\min(K,s)} \frac{r}{r+1} \, s^{\underline{r}} \, \begin{Bmatrix} K \\ r \end{Bmatrix}
\end{aligned}
```

where $`s^{\underline{r}} = s(s-1)\cdots(s-r+1)`$ and $`\begin{Bmatrix} K \\ r \end{Bmatrix}`$ is the Stirling number of the second kind. By reflection symmetry $`X_i \mapsto s + 1 - X_i`$:

```math
\mathbb{E}[L_{K,s}] = (s + 1) - \mathbb{E}[M_{K,s}] = 1 + \frac{1}{s^K} \sum_{j=1}^{s-1} j^K
```

Closed form for $`d = 2`$ ($`K = 2`$, arbitrary $`s \ge 1`$):

```math
\mathbb{E}[M_{2,s}] = \frac{s(4s + 3) - 1}{6s}, \qquad \mathbb{E}[L_{2,s}] = \frac{s(2s + 3) + 1}{6s}
```

Standupmaths / Parker asymptotic limit (fixed $`K`$, $`s \to \infty`$, Birthday ties vanish as $`O(K^2/s)`$):

```math
\lim_{s \to \infty} \frac{\mathbb{E}[M_{K,s}]}{s} = \frac{K}{K + 1}, \qquad \lim_{s \to \infty} \frac{\mathbb{E}[L_{K,s}]}{s} = \frac{1}{K + 1}
```

#### 2. Exact Integer $`m`$-ary Floor Rounding Identity

```math
\mathbb{E}\bigl[\lfloor M_{K,s} / m \rfloor\bigr] = \sum_{t=1}^{\lfloor s / m \rfloor} \Bigl(1 - \bigl((m t - 1) / s\bigr)^K\Bigr)
```

Exact closed form for half-rounding ($`m = 2, K = 2`$, arbitrary $`s \ge 1`$):

```math
\mathbb{E}\bigl[\lfloor M_{2,s} / 2 \rfloor\bigr] = \begin{cases} \dfrac{2s^2 + 1}{6s} & \text{if } s \equiv 0 \pmod 2, \\[8pt] \dfrac{s^2 - 1}{3s} & \text{if } s \equiv 1 \pmod 2. \end{cases}
```

#### 3. Exact Constructive Threshold, Duel Deadline & 4-Outcome Policy (PF1e / D&D 3.5e & PF2e)

For a PF1e / D&D 3.5e attack vs. target $`T`$ (Nat-1 auto-miss, Nat-$`s`$ auto-hit, threat range $`[t_{\mathrm{crit}}, s]`$, confirmation prob $`p_{\mathrm{conf}}`$, multiplier $`m_{\mathrm{crit}} \in \{2,3,4\}`$, base damage $`d_0`$):

```math
\mathbb{E}[D(M_{K,s})] = d_0 \sum_{x=\min(s,\max(2,T))}^{s} \frac{x^K - (x-1)^K}{s^K} \bigl(1 + (m_{\mathrm{crit}} - 1)\, p_{\mathrm{conf}} \, \mathbf{1}_{[x \ge t_{\mathrm{crit}}]}\bigr)
```

For finite-horizon duel bar $`h \in \mathbb{N}`$ and finite HP buffer $`K_{\mathrm{you}}`$ (Bar-Bounded Cap-Safe Survival):

```math
V_h(\pi) = \mathbb{P}\bigl(\mathrm{TTK}_{\mathrm{enemy}}(\pi) \le h \;\land\; \mathrm{TTK}_{\mathrm{enemy}}(\pi) < \mathrm{TTK}_{\mathrm{you}}(\pi) \;\land\; \max_{0 \le t \le h} \mathrm{Backlog}_t < K_{\mathrm{you}}\bigr)
```

For PF2e 4-outcome checks ($`T = \mathrm{DC} - \mathrm{mod}`$, payoffs $`w_0 \le w_1 \le w_2 \le w_3`$, $`\deg_{\mathrm{raw}}(x,T) = \mathbf{1}_{[x > T-10]} + \mathbf{1}_{[x \ge T]} + \mathbf{1}_{[x \ge T+10]}`$):

```math
\begin{aligned}
c_1(s, T) &= \mathrm{clamp}_{[0,s]}(T - 10) + \mathbf{1}_{[\deg_{\mathrm{raw}}(1,T) = 1]} - \mathbf{1}_{[\deg_{\mathrm{raw}}(s,T) = 0]} \\
c_2(s, T) &= \mathrm{clamp}_{[0,s]}(T - 1)  + \mathbf{1}_{[\deg_{\mathrm{raw}}(1,T) = 2]} - \mathbf{1}_{[\deg_{\mathrm{raw}}(s,T) = 1]} \\
c_3(s, T) &= \mathrm{clamp}_{[0,s]}(T + 9)  + \mathbf{1}_{[\deg_{\mathrm{raw}}(1,T) = 3]} - \mathbf{1}_{[\deg_{\mathrm{raw}}(s,T) = 2]}
\end{aligned}
```

```math
\mathbb{E}\bigl[w(\deg(M_{K,s}, T))\bigr] = w_3 - \frac{(w_3 - w_2)c_3^K + (w_2 - w_1)c_2^K + (w_1 - w_0)c_1^K}{s^K}
```

Exact division-free Fortune ($`d=2`$) vs. flat bonus $`+b`$ ($`T \mapsto T - b`$) decision rule:

```math
s\bigl(s w_3 - (w_3-w_2)c_3(s, T-b) - (w_2-w_1)c_2(s, T-b) - (w_1-w_0)c_1(s, T-b)\bigr) < s^2 w_3 - (w_3-w_2)c_3(s,T)^2 - (w_2-w_1)c_2(s,T)^2 - (w_1-w_0)c_1(s,T)^2
```


---

## Counter-addressed common random numbers

The learner exposes `philox4Q26` and `stepModelConnectedCRN`. The raw generator is Hackage `Random123-0.2.0`'s `System.Random.Random123.Philox.philox4`, which is Philox4x32-10. Its Haskell implementation is isolated behind one typed Agda primitive; Q26 centering, antithetic sign selection, learner application, and the CRN rollout theorem are Agda definitions.

The key is two 32-bit words. The four counter words are supplied as `episode`, `stepIndex`, `noiseSite`, and `blockIndex`. The Agda API accepts these as signed `Int` values and the foreign boundary converts them to `Word32`, so each coordinate and key word is reduced modulo 2^32. The first two generated words become signed centered Q26 uniforms. The learner currently consumes their product as multiplicative noise. Reuse the same key and four counter coordinates across agents/policies for common random numbers. Use `anti = False` and `anti = True` with the same coordinates for an antithetic pair; this flips the sign of the second product factor. The remaining two Philox words are returned by `philox4Q26` for additional noise sites.

### Haskell, Nix, and Stack

- Hackage package: [Random123-0.2.0](https://hackage.haskell.org/package/Random123), including [System.Random.Random123.Philox](https://hackage.haskell.org/package/Random123-0.2.0/docs/System-Random-Random123-Philox.html).
- Upstream Haskell source: [fjarri/haskell-random123](https://github.com/fjarri/haskell-random123), [Philox.hs](https://github.com/fjarri/haskell-random123/blob/develop/System/Random/Random123/Philox.hs).
- Nix adds `haskellPackages.Random123` to the GHC environment, pinned by this flake's nixpkgs input. The Agda2HS CI build validates the selected package set.
- This repository uses Nix rather than Stack. For a Stack consumer whose snapshot does not provide the package, add:

```yaml
extra-deps:
  - Random123-0.2.0
```

Stack's [`extra-deps` documentation](https://docs.haskellstack.org/en/stable/configure/yaml/project/#extra-deps) describes Hackage package pinning. The Hackage release is old, so the pinned Nix build and end-to-end GHC check are the compatibility gate.

### Cross-framework references

- [Lux.jl randomness](https://lux.csail.mit.edu/v1/tutorials/beginner/1_Basics): `Lux.replicate(rng)` clones an RNG state, allowing identical draws for paired evaluations. This is useful state-copy CRN, but it remains a stateful stream rather than a counter-addressed mapping.
- [Reactant.jl](https://github.com/EnzymeAD/Reactant.jl): its [Random123 extension](https://github.com/EnzymeAD/Reactant.jl/blob/main/ext/ReactantRandom123Ext.jl) recognizes Julia Random123 `Philox4x` and selects the `PHILOX` backend algorithm.
- [Grenade on Hackage](https://hackage.haskell.org/package/grenade): a dependently typed Haskell neural-network library with recurrent networks and reverse automatic differentiation. It is a comparison/reference, not a dependency of this Agda2HS learner.
- [Efficient CHAD](https://arxiv.org/abs/2307.05738) by Tom Smeding and Matthijs Vákár, with its [Agda formalisation](https://github.com/tomsmeding/efficient-chad-agda), is the reference for the iterative reverse-mode accumulation used by the recurrent step.

### Streaming DRL optimizer and normalization

The 2024 paper's official implementation uses ObGD/AdaptiveObGD: an eligibility trace with a global L1-based step-size bound. Its Stream-X networks use LayerNorm on layer pre-activations. The 2026 reference implementation is a separate revision and adds `StreamingOptimizer`, whose per-coordinate max-envelope update is the family implemented here. These are different optimizer algorithms; this learner is currently aligned with the 2026 optimizer, not 2024 ObGD.

The paper does not prescribe coupled or decoupled L2 weight decay, and it does not use BatchRenorm. The recurrent minLSTM cell has no L2 state normalization, LayerNorm, or BatchRenorm. The optimizer retains decoupled L2 parameter shrink as a project-level choice; that decay acts on weights, not recurrent activations.

### 2024 minLSTM recurrence

The recurrent transition follows the 2024 minLSTM construction:

`f = sigmoid(W_f x)`, `i = sigmoid(W_i x)`, `g = W_g x`,
`f' = f / (f + i)`, `i' = 1 - f'`, and
`h' = f' * h + i' * g`.

Gates and candidate depend on the current input only. The candidate activation is the minLSTM piecewise function: `g(x) = x + 0.5` for nonnegative `x`, and `sigmoid(x)` for negative `x`. The cell has no output gate, candidate tanh, hidden tanh, or recurrent-state normalization. The implementation uses Q26 integer arithmetic and the existing quantmoid4 sigmoid approximation; the gate pair is normalized with `inputGate = 1 - forgetGate` so gate mass is exactly one in Q26. The executable sequence monoid is the free monoid of step lists under append; its associativity is exact even though Q26 multiplication truncation means a compact coefficient-pair composition need not be associative bit-for-bit.

### HaskTorch reference

- [HaskTorch on Hackage](https://hackage.haskell.org/package/hasktorch) and its [GitHub project](https://github.com/hasktorch/hasktorch) provide Haskell tensor and neural-network APIs backed by libtorch. This is a framework comparison, not a dependency of the Agda2HS learner. The present learner keeps its explicit integer Q26 recurrence and reflected affine/CHAD audit.

### Recurrent differentiation boundary

The minLSTM cell's Q26 recurrence products pass through `iterativeCotangents`, and the pullback returns the previous-state cotangent. A separate sequence-level CHAD expression composes chronological minLSTM steps, and the manifest audits its closure under an independent `chadWhitelist`. The current online optimizer applies step-local parameter updates and forces the returned previous-state cotangent at the update boundary; sequence-level CHAD is exposed and audited as an independent evaluator, not yet used as a sequence-training update path. There is no hand-written BPTT loop.
