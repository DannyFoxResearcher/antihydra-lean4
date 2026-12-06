# Obstruction to $L^2$ / Fourier / Selberg Majorant Disjointness on $\Sigma_{3,4}$

## Provenance & Attribution
- **Prior / Classical Foundations:** Selberg and Erdős–Turán extremal trigonometric majorants for intervals; Parseval's identity and Hölder's inequality on finite abelian groups $\mathbb{Z}/2^L\mathbb{Z}$; Moran self-similar Cantor sets.
- **Formalizations of Known Material:** Complementary non-Fourier syzygy and synthetic IFS obstructions on $\Sigma_{3,4}$ are formalized in `obstructions/synthetic_ifs_and_additive_energy.lean`.
- **Original Contributions:** Bi-place Moran Cantor characterization of $\Sigma_{3,4} = \{10^3, 10^4\}^*$ ($\mathcal{C}_{3,4} \subset [16/211, 8/65]$, entropy $\log_2 \rho \approx 0.2232$), exact dynamic-programming computation of $u_{\min}(L)$ up to $L = 65$, and the Parseval RMS floor proof showing that Fourier-magnitude / Selberg majorant bounds fail across the entire sparse disjointness gap $M \in [2^{0.468 L}, 2^{0.7768 L})$.

---

## 1. Blocked Proof Family

Consider the positive-entropy halting subshift $\Sigma_{3,4} := \{10^3, 10^4\}^*$ in $q$-parities (equivalently $\{0111, 01111\}^*$ in $a$-parities, maximum odd run $C = 4$). Concatenating blocks of length $4$ ($\Delta b = -1$) and length $5$ ($\Delta b = -2$) erodes counter height $b_n \approx n / 2$ in $L \in [1.25\, n,\, 2\, n]$ steps; since $u_n = \mathrm{seqA}(n) - 1 < 8(3/2)^n$, at the worst-case horizon $L \approx 1.25\, n$ the target initial state satisfies

$$u_n \;\le\; M \;\asymp\; (3/2)^{0.80 L} \;\approx\; 2^{0.4680 L}.$$

Let $A_L \subset \mathbb{Z}/2^L\mathbb{Z}$ denote the set of 2-adic parity residues (`patternResidue`) of length-$L$ prefixes of $\Sigma_{3,4}^\infty$:
1. The block count obeys $N_L = N_{L-4} + N_{L-5}$ with characteristic root $\rho > 1$ solving $\rho^{-4} + \rho^{-5} = 1$ ($\rho \approx 1.16730398$, topological entropy $h_{\text{top}} = \log_2 \rho \approx 0.223182$ bits/step), so $|A_L| \asymp \rho^L \approx 2^{0.2232 L}$ (`100%` injective in $\mathbb{Z}/2^L\mathbb{Z}$).
2. In $\mathbb{R}$, $\Sigma_{3,4}^\infty$ generates a Strong-Separation Moran Cantor set $\mathcal{C}_{3,4} \subset [\frac{16}{211}, \frac{8}{65}]$ of Hausdorff dimension $\frac{\ln \rho}{\ln(3/2)} \approx 0.3815$, keeping $\theta_j < \frac{27}{65} \approx 0.4154 < \frac{1}{2}$ forever.
3. Because $M \cdot |A_L| / 2^L \asymp 2^{(0.4680 + 0.2232 - 1)L} = 2^{-0.3088 L} \to 0$, expected random intersection size vanishes exponentially.

The Fourier / Selberg majorant strategy replaces $\mathbf{1}_{[1, M]}$ on $G := \mathbb{Z}/2^L\mathbb{Z}$ by a band-limited non-negative majorant $M_I : G \to \mathbb{R}_{\ge 0}$ ($\mathbf{1}_{[1, M]} \le M_I$, $\mathrm{supp}(\widehat{M_I}) \subseteq [-H, H]$ with $H \asymp 2^L / M$, $\widehat{M_I}(0) \asymp M$) and bounds

$$|A_L \cap [1, M]| \;\le\; \sum_{x \in A_L} M_I(x) \;=\; \frac{\widehat{M_I}(0)\, |A_L|}{2^L} \;+\; \frac{1}{2^L} \sum_{0 < |h| \le H} \widehat{M_I}(h)\, \overline{\widehat{\mathbf{1}_{A_L}}(h)},$$

hoping to prove $\sum_{x \in A_L} M_I(x) < 1$, which would immediately force $A_L \cap [1, M] = \emptyset$.

---

## 2. The Parseval Phase-Destruction Floor

### 2.1 Theorem (Parseval RMS Lower Bound on Triangle-Inequality Majorant Sums)
For **every** subset $A \subseteq G = \mathbb{Z}/2^L\mathbb{Z}$ of cardinality $1 \le |A| \le 2^{L-1}$ and **every** band-limited non-negative majorant $M_I \ge \mathbf{1}_{[1, M]}$ whose Fourier transform satisfies $|\widehat{M_I}(h)| \ge c_0 M$ on $|h| \le H := \lfloor c_1 2^L / M \rfloor$ ($c_0, c_1 > 0$ absolute constants, $M \le c_1 2^{L-1}$), applying the triangle inequality to the oscillatory sum yields an upper bound strictly exceeding $c_2 \sqrt{|A|} \to \infty$ whenever $|A| \to \infty$ (unless strong local concentration inside $|h| > H$ makes the bound even larger on translates). Specifically, under optimal square-root Fourier cancellation $|\widehat{\mathbf{1}_A}(h)| \asymp \sqrt{|A|}$ ($h \ne 0$):

$$\frac{1}{2^L} \sum_{0 < |h| \le H} |\widehat{M_I}(h)|\, |\widehat{\mathbf{1}_A}(h)| \;\asymp\; \frac{1}{2^L} \cdot H \cdot M \cdot \sqrt{|A|} \;\asymp\; \sqrt{|A|}.$$

**Proof via Parseval's Identity and Single-Point Translation Invariance.**
1. By Parseval's identity on $G = \mathbb{Z}/2^L\mathbb{Z}$,

   $$\sum_{h \in G} |\widehat{\mathbf{1}_A}(h)|^2 \;=\; 2^L |A| \;\Longrightarrow\; \frac{1}{2^L - 1} \sum_{h \ne 0} |\widehat{\mathbf{1}_A}(h)|^2 \;=\; |A| \!\left(\frac{2^L - |A|}{2^L - 1}\right) \;\ge\; \frac{|A|}{2}.$$

   Thus the root-mean-square magnitude of $\widehat{\mathbf{1}_A}(h)$ across non-zero frequencies $h \ne 0$ is at least $\sqrt{|A|/2} = 2^{0.1116 L - 1/2} \gg 1$ (even for a perfectly pseudorandom set $A$).
2. Taking absolute values $|\widehat{\mathbf{1}_A}(h)|$ destroys all translation phases $e(-h x_0)$: for every shift $A + x_0 \subseteq G$, $|\widehat{\mathbf{1}_{A + x_0}}(h)| = |\widehat{\mathbf{1}_A}(h)|$ is **identically invariant** at every $h \in G$. Yet choosing $x_0 \equiv 1 - a_0 \pmod{2^L}$ ($a_0 \in A$) guarantees $(A + x_0) \cap [1, M] \ni 1$ is **non-empty** (`|(A + x_0) ∩ [1, M]| ≥ 1`).
3. Therefore, **any** upper bound depending only on $|A|$, $M$, and the modulus profile $\{|\widehat{\mathbf{1}_A}(h)| : h \in G\}$ must evaluate to **at least $1$** on $A$ (because it takes the exact same numerical value on $A + (1 - a_0)$, whose true intersection count is $\ge 1$). In fact, under square-root cancellation $|\widehat{\mathbf{1}_{A_L}}(h)| \sim c \sqrt{|A_L|}$, the oscillatory error term evaluates to $\Theta(\sqrt{|A_L|}) = \Theta(\rho^{L/2}) = \Theta(2^{+0.1116 L}) \gg 1$. $\square$

### 2.2 Asymmetric Hitting Threshold vs. Disjointness Threshold
On $A_L = \Phi_L(\Sigma_{3,4}^{(L)})$ ($|A_L| \asymp 2^{0.2232 L}$):
- **Proving Hitting ($|A_L \cap [1, M]| \ge 1$):** Requires the main term $M |A_L| / 2^L$ to dominate the Parseval error $\sqrt{|A_L|}$, which occurs for

  $$M \;\gg\; \frac{2^L}{\sqrt{|A_L|}} \;\asymp\; 2^{(1 - 0.1116)L} \;=\; 2^{0.8884 L}.$$

- **True Minimal Element Threshold:** Because $|A_L| \asymp 2^{0.2232 L}$, the true minimum $u_{\min}(L) := \min A_L^{\text{pref}}$ scales at the Poisson spacing threshold

  $$u_{\min}(L) \;\asymp\; \frac{2^L}{|A_L|} \;\asymp\; 2^{(1 - 0.2232)L} \;=\; 2^{0.7768 L} \;\gg\; 2^{0.4680 L}.$$

- **Proving Disjointness ($|A_L \cap [1, M]| = 0$):** Impossible via $|\widehat{\mathbf{1}_{A_L}}(h)|$ at **every** $M \ge 1$ once $|A_L| \ge 2$, because phase destruction equates $A_L$ with its hitting translate $A_L + (1 - a_0)$ (and on $\Sigma_{3,4}$, low-order dyadic frequencies $h = 2^{L-4}$ even satisfy $|\widehat{\mathbf{1}_{A_L}}(2^{L-4})| = |A_L|$ identically since every $u \in A_L$ satisfies $u \equiv 5 \pmod{16}$).

---

## 3. Exact Dynamic-Programming Table of $u_{\min}(L)$ on $\Sigma_{3,4}$ ($L = 20..65$)

Exhaustive pruned dynamic programming over all length-$L$ prefixes $A_L^{\text{pref}}$ of $\{1000, 10000\}^\infty$ confirms both the exact Poisson scaling $u_{\min}(L) \asymp 2^{0.7768 L}$ and $\mathrm{Exp}(1)$ behavior of $\frac{u_{\min}(L)\, |A_L^{\text{pref}}|}{2^L}$ (mean $1.0580$ across $L = 20..65$):

| Length $L$ | $|A_L^{\text{pref}}|$ | Exact $u_{\min}(L)$ | $\frac{\log_2 u_{\min}(L)}{L}$ *(vs. $0.7768$)* | Normalized $\frac{u_{\min}(L)|A_L^{\text{pref}}|}{2^L}$ | Target Height $\frac{\log_2 M}{L}$ |
|---:|---:|---:|---:|---:|---:|
| $20$ | $16$ | $7{,}221$ | $0.64090$ | $0.11018$ | $0.4680$ |
| $28$ | $58$ | $4{,}187{,}813$ | $0.78563$ | $0.90485$ | $0.4680$ |
| $36$ | $192$ | $22{,}011{,}813$ | $0.67755$ | $0.06150$ | $0.4680$ |
| $44$ | $641$ | $29{,}963{,}171{,}381$ | $0.79097$ | $1.09176$ | $0.4680$ |
| $52$ | $2{,}224$ | $390{,}874{,}748{,}581$ | $0.74054$ | $0.19302$ | $0.4680$ |
| $56$ | $4{,}163$ | $74{,}774{,}754{,}630{,}709$ | $0.82299$ | $4.31998$ | $0.4680$ |
| $60$ | $7{,}776$ | $119{,}567{,}699{,}640{,}229$ | $0.77941$ | $0.80644$ | $0.4680$ |
| $64$ | $14{,}473$ | $978{,}468{,}040{,}629{,}301$ | $0.77809$ | $0.76769$ | $0.4680$ |
| $65$ | $16{,}763$ | $978{,}468{,}040{,}629{,}301$ | $0.76612$ | $0.44458$ | $0.4680$ |

---

## 4. Scope Boundary

- **Excluded:** All $L^2$ / Parseval, Erdős–Turán, and Selberg majorant disjointness proofs on $\mathbb{Z}/2^L\mathbb{Z}$ that discard Fourier phase information via $|\widehat{\mathbf{1}_{A_L}}(h)|$ (and, as generalized in `obstructions/synthetic_ifs_and_additive_energy.lean`, all $L^{2k}$ additive-energy and $L^\infty$ Fourier-magnitude bounds for $2k \in [2, \infty]$).
- **Required Ingredient:** Any proof of $A_L \cap [1, 2^{0.468 L}] = \emptyset$ must preserve exact arithmetic phase alignment relative to $0 \in \mathbb{Z}/2^L\mathbb{Z}$, simultaneously exploiting the $3^{-s}$ denominators and $O(1)$ rational translation constants $(-1/3, -1/3)$ of $\Sigma_{3,4}$.
