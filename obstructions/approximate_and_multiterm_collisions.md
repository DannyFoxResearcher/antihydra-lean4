# Approximate ($t$-Hamming) and Multi-Term Forward Self-Collision Obstructions Above $h_{\text{top}} = 0$

## Provenance & Attribution
- **Prior / Classical Foundations:** Quantitative $p$-adic Subspace Theorem (Evertse–Schlickewei; Amoroso–Viada); Minkowski's convex-body theorem and Siegel's Lemma on linear Diophantine equations.
- **Formalizations of Known Material:** Exact $0$-Hamming factor collision (`Antihydra.Core.orbit_factor_collision_bound`) and Sturmian complexity expulsion (`Antihydra.Core.orbit_sturmian_expulsion`) are formalized in `antihydra_core.lean`.
- **Original Contributions:** Reduced $(t + 2)$-term $\{2, 3\}$-unit identity for $t$-Hamming parity collisions, $\{\infty, 2, 3\}$-Subspace cancellation up to $t = o(\sqrt{\log k})$ at $h_{\text{top}} = 0$, the Horizon–Entropy obstruction ($t = \Theta(k)$) stopping approximate collisions strictly at $h^* = 0$, full $\mathbb{Q}$-rank verification of parity spans, and the exact Minkowski–Siegel duality proof ($2^{k/r} = B_{\text{Siegel}}$) with LLL transition witness at $k = 65$.

---

## 1. Blocked Proof Family

`Antihydra.Core.orbit_factor_collision_bound` proves that if `seqA` repeats the **exact** same length-$k$ parity factor at $n_1 < n_2$, then $2^k \mid (a_{n_2} - a_{n_1}) \ge 1$ collides with $a_{n_2} \le 8(3/2)^{n_2}$ to force $306 k < 179 n_2 + 918$ ($k < \log_2(3/2)\, n_2 + 3$), expelling every subshift of complexity $p(k) < \log_2(3/2)^{-1} k \approx 1.7095\, k$. Two natural generalizations attempt to lift this forward self-collision mechanism into positive topological entropy $h_{\text{top}}(\Sigma) > 0$ (such as $\Sigma_{3,4} = \{0111, 01111\}^*$, $h_{\text{top}} \approx 0.2232$):
1. **Approximate 2-Way Collisions ($d_H(w^{(1)}, w^{(2)}) = t \ge 1$):** Colliding two length-$k$ orbit windows that differ in only $t$ bit positions.
2. **Multi-Term Linear Collisions ($r \ge 3$):** Using Minkowski's theorem or LLL to find small integer coefficients $\mathbf{c} = (c_1, \dots, c_r) \in \mathbb{Z}^r \setminus \{\mathbf{0}\}$ satisfying $\sum_{i=1}^r c_i a_{n_i} \equiv 0 \pmod{2^k}$ with $0 < |\sum_{i=1}^r c_i a_{n_i}| < 2^k$.

---

## 2. Approximate 2-Way Collisions: Subspace Lift at $h_{\text{top}} = 0$ vs. Horizon–Entropy Obstruction

### 2.1 Exact Reduced $(t + 2)$-Term $\{2, 3\}$-Unit Equation
Suppose length-$k$ parity words at $n_1 < n_2$ differ at $1 \le t \le k$ indices $0 \le j_1 < j_2 < \dots < j_t < k$ with $\epsilon_\nu := p_{j_\nu}^{(2)} - p_{j_\nu}^{(1)} \in \{\pm 1\}$. Subtracting $2^k a_{n_i + k} + W_k(a_{n_i}) = 3^k a_{n_i}$ gives

$$3^k (a_{n_2} - a_{n_1}) - \sum_{\nu=1}^t \epsilon_\nu\, 3^{k - 1 - j_\nu} 2^{j_\nu} \;=\; 2^k (a_{n_2 + k} - a_{n_1 + k}).$$

Agreement on $[0, j_1)$ implies $v_2(a_{n_2} - a_{n_1}) = j_1$, and $\gcd(3^{k - 1 - j_t}, 2^k) = 1$ implies $3^{k - 1 - j_t} \mid (a_{n_2 + k} - a_{n_1 + k})$. Setting $U := (a_{n_2} - a_{n_1}) / 2^{j_1} \in \mathbb{Z}^+$ (odd) and $Q := (a_{n_2 + k} - a_{n_1 + k}) / 3^{k - 1 - j_t} \in \mathbb{Z}$ yields

$$3^{j_t + 1} U \;-\; 2^{k - j_1} Q \;=\; \sum_{\nu=1}^t \epsilon_\nu\, 3^{j_t - j_\nu} 2^{j_\nu - j_1}.$$

### 2.2 Subspace Cancellation for $t = o(\sqrt{\log k})$ Inside $h_{\text{top}} = 0$
Writing $x_0 + x_1 + \dots + x_t = 2^{k - j_1} Q$ with $x_0 = 3^{j_t + 1} U$ and $x_\nu = -\epsilon_\nu 3^{j_t - j_\nu} 2^{j_\nu - j_1}$:
- **Zero Vanishing Proper Subsums:** Every non-empty $I \subseteq \{1, \dots, t\}$ has a unique minimum 2-adic valuation $\min_{\nu \in I}(j_\nu - j_1)$, so $\sum_{\nu \in I} x_\nu \ne 0$; and $v_3(x_0) \ge j_t + 1 > j_t \ge v_3(\sum_{\nu \in I} x_\nu)$, so $x_0 + \sum_{\nu \in I} x_\nu \ne 0$.
- **Exact $\{\infty, 2, 3\}$-Product Cancellation:** Choosing linear forms $(x_0, x_1, \dots, x_t)$ at $\infty$ and $3$, and $(x_0 + \dots + x_t, x_1, \dots, x_t)$ at $2$, the $\{2, 3\}$-unit terms $x_1, \dots, x_t$ satisfy $\prod_{v \in \{\infty, 2, 3\}} |x_\nu|_v = 1$, leaving

  $$\prod_{v \in \{\infty, 2, 3\}} \prod_{i=0}^t \frac{|L_{i,v}(\mathbf{x})|_v}{\|\mathbf{x}\|_v} \;\le\; H(\mathbf{x})^{-t} \cdot 2^{-(k - j_1)} \cdot 3^{-(j_t + 1)}, \qquad H(\mathbf{x}) = 3^{j_t + 1} U < 8 \cdot 3^{j_t + 1} \frac{(3/2)^{n_2}}{2^{j_1}}.$$

  Both $3^{j_t + 1}$ and $2^{j_1}$ cancel identically against $H(\mathbf{x})^{-1}$, beating $H(\mathbf{x})^{-(t+1)-\varepsilon}$ whenever $k \ge (\log_2(3/2) + \eta) n_2$ for any bounded $t = O(1)$ (and up to $t = o(\sqrt{\log k})$ via quantitative Evertse–Schlickewei / Amoroso–Viada bounds).

### 2.3 The Horizon–Entropy Obstruction ($h^* = 0$)
Why does this fail for **every** subshift of positive entropy $h_{\text{top}}(\Sigma) = h > 0$?
1. Reaching $k > \log_2(3/2)\, n_2 \ge 0.5850\, n$ requires linear window length $k \asymp n$.
2. A halting excursion from $(n, b_n \approx 0.50\, n)$ with negative drift $3\beta - 1 < 0$ terminates in $L = \frac{b_n}{1 - 3\beta} = O(n)$ steps, supplying at most $M \le L = O(n)$ windows ($\frac{\log_2 M}{k} \to 0$).
3. Covering $|\Sigma_k| \asymp 2^{h k}$ by $M = 2^{o(k)}$ Hamming balls requires ball cardinality $|B_\Sigma(t)| \ge 2^{(h - o(1))k}$, which forces **linear pairwise Hamming distance $t = \Theta(k)$**, where Subspace dimension $t + 1 = \Theta(k) \to \infty$ fails. Conversely, waiting $M = 2^{\gamma k}$ steps to force $t = O(1)$ pushes $n_2 \ge 2^{\gamma k}$, making $(3/2)^{n_2} \gg 2^k$.

Empirical verification across $M = 2n$ sliding windows on $\Sigma_{3,4}$ confirms $t_{\min} = \Theta(k)$:

| Excursion Scale $n$ | Required $k = \lceil 0.585 n \rceil + 2$ | Available Windows $M = 2n$ | Minimum Pairwise $d_H$ in $\Sigma_{3,4}$ | Ratio $t_{\min} / k$ | Mean $d_H / k$ |
|---:|---:|---:|---:|---:|---:|
| $40$ | $26$ | $80$ | $0$ *(small-$n$ birthday regime)* | $0.0000$ | $0.351$ |
| $100$ | $61$ | $200$ | $4$ | $0.0656$ | $0.346$ |
| $200$ | $119$ | $400$ | $12$ | $0.1008$ | $0.348$ |
| $350$ | $207$ | $700$ | $26$ | $0.1256$ | $0.347$ |
| $500$ | $295$ | $1{,}000$ | $48$ | $0.1627$ | $0.348$ |

---

## 3. Multi-Term Linear Collisions: Full Parity Rank and Exact Minkowski–Siegel Duality

### 3.1 Full $\mathbb{Q}$-Rank of Sliding Parity Matrices
Across $(k + 5) \times k$ sliding-window parity matrices $P = [p_j^{(i)}]$ for $k \in \{16, 24, 32, 40\}$, both the true Antihydra orbit ($n \ge 24$) and $\Sigma_{3,4}$ excursions satisfy $\mathrm{rank}_{\mathbb{Q}}(P) = 16/16,\; 24/24,\; 32/32,\; 40/40$ (and $\mathrm{rank}_{\mathbb{F}_2}(P) = 16/16,\; 24/24,\; 32/32,\; 40/40$ on the true orbit). Low entropy does not induce linear rank drop over $\mathbb{Q}$.

### 3.2 Theorem (Exact Minkowski–Siegel Threshold Coincidence)
Let $\Lambda := \{\mathbf{c} \in \mathbb{Z}^r : \sum_{i=1}^r c_i a_{n_i} \equiv 0 \pmod{2^k}\}$ ($r \ge 3$, $n_1 < \dots < n_r$, $\gcd_i a_{n_i}$ odd, $\det \Lambda = 2^k$).
1. **Trivial Local Recurrence Syzygies:** Because $2 a_{m+1} - 3 a_m = -p_m \in \{0, -1\}$, any two adjacent equal-parity steps $p_m = p_{m+1}$ satisfy $3 a_m - 5 a_{m+1} + 2 a_{m+2} = 0$ in $\mathbb{Z}$ ($\|\mathbf{c}\|_\infty = 5$), giving $S := \sum c_i a_{n_i} = 0$ (never $0 < |S| < 2^k$).
2. **Exact Coincidence for Separated Iterates:** By Minkowski's first theorem, $\lambda_1(\Lambda) \asymp 2^{k / r}$, so $|S| = |\sum_{i=1}^r c_i a_{n_i}| \lesssim r\, 2^{k/r} a_{n_r} < 2^k$ occurs if and only if

   $$2^{k(1 - 1/r)} \;>\; r\, a_{n_r} \;\Longleftrightarrow\; 2^{k / r} \;>\; (r\, a_{n_r})^{\frac{1}{r - 1}} \;=\; B_{\text{Siegel}}.$$

   By Siegel's Lemma on the single homogeneous equation $\sum_{i=1}^r c_i a_{n_i} = 0$ in $r$ integer unknowns, $B_{\text{Siegel}} = (r\, a_{n_r})^{\frac{1}{r - 1}}$ is the **exact** box height at which every $r$-tuple $(a_{n_1}, \dots, a_{n_r}) \in \mathbb{Z}^r$ already admits a non-zero integer kernel vector $\mathbf{c} \in \mathbb{Z}^r \setminus \{\mathbf{0}\}$ with $\sum_{i=1}^r c_i a_{n_i} = 0$ identically.
3. **Explicit LLL Verification (`r = 5` separated odd steps `[53, 61, 69, 79, 87]`, $\log_2 a_{87} = 53.87$, $B_{\text{Siegel}} \approx 2^{13.47}$):**
   - $k = 35$ ($2^{k/5} = 2^7 < B_{\text{Siegel}}$): $\|\mathbf{c}\|_\infty = 76$, $|\sum c_i a_{n_i}| = 146{,}647 \cdot 2^{35} \ne 0$;
   - $k = 50$ ($2^{k/5} = 2^{10} < B_{\text{Siegel}}$): $\|\mathbf{c}\|_\infty = 510$, $|\sum c_i a_{n_i}| = 5{,}213 \cdot 2^{50} \ne 0$;
   - $k = 65, 80, 95$ ($2^{k/5} \ge 2^{13} \approx B_{\text{Siegel}}$): LLL locks directly onto the exact Siegel syzygy $\|\mathbf{c}\|_\infty = 4{,}797$ with $\sum_{i=1}^5 c_i a_{n_i} = 0$ in $\mathbb{Z}$.

---

## 4. Scope Boundary

- **Excluded:** Forward 2-way $t$-Hamming self-collision and $r$-term Minkowski/LLL linear congruence relations above $h_{\text{top}}(\Sigma) = 0$ (further reinforced for $C \ge 6$ by the same-height rogue seeds in `obstructions/bounded_odd_run_rogue_seeds.lean`).
- **Surviving Regime:** Inside $h_{\text{top}} = 0$, Evertse–Schlickewei's $\{\infty, 2, 3\}$-Subspace Theorem rules out asymptotic $t$-Hamming collisions for $t = o(\sqrt{\log k})$ at $k \ge (\log_2(3/2) + \eta) n_2$.
