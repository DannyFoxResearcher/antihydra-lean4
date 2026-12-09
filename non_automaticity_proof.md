# Non-$k$-Regularity and Non-$k$-Automaticity of Antihydra and Rational Ceiling/Floor Remainder Words via $p$-Adic Mahler Lifting

## 1. Main Results and Attribution

Let $1 < q < p$ be coprime integers and let $r$ be a prime dividing $q$. Consider the integer ceiling and floor orbits
$$u_0 \in \mathbb{Z}_{\ge 1},\quad u_{n+1} = \left\lceil \frac{p}{q}\, u_n \right\rceil, \qquad w_n := q u_{n+1} - p u_n \in \{0, \dots, q - 1\},$$
$$a_0 \in \mathbb{Z}_{\ge 1},\quad a_{n+1} = \left\lfloor \frac{p}{q}\, a_n \right\rfloor, \qquad v_n := p a_n - q a_{n+1} \in \{0, \dots, q - 1\}.$$
Special cases of particular interest are $(p, q, r) = (3, 2, 2)$:
- **Antihydra:** $a_0 = 8$, $a_{n+1} = \lfloor \frac{3}{2} a_n \rfloor$, parity word $p_n = a_n \bmod 2 = v_n$, and Odlyzko–Wilf dual $u_n = a_n - 1$ ($u_0 = 7$, $q_n = u_n \bmod 2 = 1 - p_n = w_n$).
- **Minimal base-$3/2$ word $g_{3/2}$ (OEIS A061419):** $u_0 = 1$, $u_{n+1} = \lceil \frac{3}{2} u_n \rceil$, $w_n = u_n \bmod 2$.

We establish a self-contained one-variable $r$-adic linear-relation lifting theorem for Mahler systems, deduce a bi-place value equality principle for $M_k$-Mahler and $k$-regular series, and apply it to prove unconditional non-$k$-regularity and non-$k$-automaticity across all bases $k \ge 2$ and all residue moduli $m \ge q$.

> **Theorem 1 ($r$-Adic Linear-Relation Lifting).** *Let $k \ge 2$, let $r$ be a prime, and let $\mathbf{h}(z) = (h_1(z), \dots, h_t(z))^T \in \mathbb{Q}[[z]]^t$ be a vector of power series converging on the open $r$-adic disc $\{z \in \mathbb{C}_r : |z|_r < R_r\}$ ($R_r > 0$) that are linearly independent over $\mathbb{Q}(z)$ and satisfy a Mahler system*
> $$\mathbf{h}(z) \;=\; B(z)\, \mathbf{h}(z^k), \qquad B(z) \in \mathrm{GL}_t(\mathbb{Q}(z)).$$
> *Let $\beta \in \mathbb{Q}^\times$ satisfy $0 < |\beta|_r < \min(1, R_r)$ and suppose $\beta$ is a regular point of $B(z)$ (meaning $B(\beta^{k^n})$ is well-defined and invertible for every $n \ge 0$). Then the $r$-adic values $h_{1, r}(\beta), \dots, h_{t, r}(\beta) \in \mathbb{Q}_r$ are linearly independent over $\mathbb{Q}$.*

No height condition relating $|\beta|_r^{-1}$ to the Weil height $H(\beta)$ is required: the single valuation hypothesis $0 < |\beta|_r < \min(1, R_r)$ suffices.

> **Theorem 2 (Bi-Place Value Equality).** *Let $W(z) = \sum_{n=0}^\infty c_n z^n \in \mathbb{Q}[[z]]$ be an $M_k$-Mahler power series ($k \ge 2$) over $\mathbb{Q}(z)$, and let $\alpha \in \mathbb{Q}^\times$ satisfy $0 < |\alpha|_{v_i} < \min(1, R_{v_i}(W))$ at two distinct places $v_1, v_2$ of $\mathbb{Q}$. If $W_{v_1}(\alpha) \in \mathbb{Q}$, then $W_{v_2}(\alpha) = W_{v_1}(\alpha)$.*
>
> *In particular, if $(c_n)_{n \ge 0}$ is a $\mathbb{Q}$-valued $k$-regular sequence (including every $k$-automatic sequence), then $R_v(W) \ge 1$ automatically at every place $v$ of $\mathbb{Q}$, so for every $\alpha \in \mathbb{Q}^\times$ with $0 < |\alpha|_{v_1}, |\alpha|_{v_2} < 1$, rationality of $W_{v_1}(\alpha)$ forces $W_{v_2}(\alpha) = W_{v_1}(\alpha)$ without any regularity assumption at $\alpha$.*

> **Corollary 3 (Unconditional Non-$k$-Mahlerity, Non-$k$-Regularity, and Non-$k$-Automaticity).** *Let $1 < q < p$ with $\gcd(p, q) = 1$, and let $k \ge 2$.*
> 1. *For every integer ceiling seed $u_0 \ge 1$, the remainder generating series $W(z) = \sum_{n \ge 0} w_n z^n$ is not an $M_k$-Mahler function over $\mathbb{Q}(z)$. In particular, $(w_n)_{n \ge 0}$ is neither $k$-regular nor $k$-automatic.*
> 2. *For every integer floor seed $a_0 > \frac{q - 1}{p - q}$, the remainder generating series $V(z) = \sum_{n \ge 0} v_n z^n$ is not an $M_k$-Mahler function over $\mathbb{Q}(z)$. In particular, $(v_n)_{n \ge 0}$ is neither $k$-regular nor $k$-automatic. (The threshold is sharp: when $a_0 \le \frac{q - 1}{p - q}$, $a_n \equiv a_0$ is constant.)*
> 3. *For every modulus $m \ge q$, the residue sequences $(u_n \bmod m)_{n \ge 0}$ ($u_0 \ge 1$) and $(a_n \bmod m)_{n \ge 0}$ ($a_0 > \frac{q - 1}{p - q}$) are not $k$-automatic (and not $k$-regular).*
> 4. *Specializing to $(p, q) = (3, 2)$: for **Antihydra** ($a_0 = 8$), the minimal base-$3/2$ word **$g_{3/2}$** ($u_0 = 1$, OEIS A061419), and every non-constant $(3, 2)$ orbit, $(a_n \bmod m)_{n \ge 0}$ and $(u_n \bmod m)_{n \ge 0}$ are not $k$-automatic for any $k \ge 2$ and any modulus $m \ge 2$.*

### Attribution and Prior Art

- **Antihydra:** The 6-state, 2-symbol BB(6) Turing machine `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` and its counter abstraction $(a_0, b_0) = (8, 0)$ originate with BBChallenge (`mxdys`, Racheline).
- **The $2$-adic identity $Q_2(2/3) = -3 u_0$:** Proved and Lean 4-formalized in **Ralf Stephan (`arXiv:2609.19007`, Sept 2026, Proposition 6.1)** for ceiling orbits $x_{n+1} = \lceil \frac{3}{2} x_n \rceil$. Stephan applied *Archimedean* Mahler lifting to $Q_\infty(2/3) = 3(K(x_0) - x_0)$, leaving non-automaticity conditional on the algebraicity of $K(x_0)$. Combining Stephan's $2$-adic evaluation with strict bi-place separation $Q_2(2/3) < 0 < Q_\infty(2/3)$ and Theorem 1 removes all transcendence assumptions on $K(x_0)$ unconditionally.
- **Mahler lifting architecture:** The relation-matrix auxiliary-function method follows **Adamczewski–Faverjon (`arXiv:2210.14528` / *C. R. Math.* 361 (2023))**, originally proved over $\mathbb{C}$. Concurrent related work on multivariate Mahler functions over $\mathbb{C}^n$ and $\mathbb{C}_p^n$ appears in **Enzo Brechler (`arXiv:2607.24877`, July 2026)**; the proof of Theorem 1 below is completely self-contained and relies on no external lifting theorem.
- **Background:** Shifted $Z$-numbers $K(u_0)$ (Odlyzko–Wilf 1991); finite-valued $k$-regular sequences (Allouche–Shallit 1992, Theorem 2.3); rational base-$3/2$ numeration $\mathcal{L}_{3/2}$ (Akiyama–Frougny–Sakarovitch 2008); complexity lower bound $P(w, n) > 1.7095 n$ (Dubickas 2009); repetition function $r(L, p)$ (Bugeaud–Kim 2019); polynomial-matrix Mahler equations for $k$-regular series (Becker 1994).

---

## 2. Bi-Place Identities, Basis Reduction, and Elementary Cases ($t \le 2$)

### 2.1 Exact Bi-Place Separation at $\alpha = q/p$

Let $\alpha := q/p \in \mathbb{Q}^\times$. Since $1 < q < p$ with $\gcd(p, q) = 1$ and $r \mid q$ is prime,
$$0 < |\alpha|_\infty = \frac{q}{p} < 1, \qquad 0 < |\alpha|_r = r^{-v_r(q)} \le \frac{1}{r} < 1.$$
Any power series with polynomial-growth rational coefficients (in particular bounded $\{0, \dots, q - 1\}$ coefficients) converges at $\alpha$ in both $\mathbb{R}$ and $\mathbb{Q}_r$.

**Lemma 2.1 (Ceiling and Floor Telescoping Separation).**
1. *Ceiling ($u_0 \ge 1$):* For every $N \ge 1$,
   $$\sum_{n=0}^{N-1} w_n q^n p^{N-1-n} + (p u_0) p^{N-1} \;=\; q^N u_N.$$
   Dividing by $p^{N-1}$ gives $\sum_{n=0}^{N-1} w_n (q/p)^n = p u_N (q/p)^N - p u_0$. Since $u_N \in \mathbb{Z}$, $|p u_N (q/p)^N|_r \le r^{-v_r(q) N} \to 0$, yielding $W_r(q/p) = -p u_0 \le -p < 0$. On the other hand, $w_n \ge 0$ for all $n$ gives $W_\infty(q/p) \ge 0$ (and in fact $0 < W_\infty(q/p) < \frac{p(q-1)}{p-q}$; for $(p, q) = (3, 2)$ and odd $u_0$, $1 \le Q_\infty(2/3) < 3$). Thus
   $$W_\infty(q/p) - W_r(q/p) \;\ge\; p u_0 \;\ge\; p \;>\; 0.$$
2. *Floor ($a_0 > \frac{q-1}{p-q}$):* For every $N \ge 1$,
   $$\sum_{n=0}^{N-1} v_n q^n p^{N-1-n} + q^N a_N \;=\; (p a_0) p^{N-1},$$
   hence $V_r(q/p) = +p a_0$. Writing $\delta := (p - q) a_0 - (q - 1) \ge 1$, the exact step inequality $q a_{n+1} \ge p a_n - (q - 1)$ implies
   $$q \big((p - q) a_{n+1} - (q - 1)\big) \;\ge\; (p - q)(p a_n - (q - 1)) - q(q - 1) \;=\; p \big((p - q) a_n - (q - 1)\big),$$
   so by induction $q^n (p - q) a_n \ge p^n \delta$ for all $n \ge 0$. Substituting into the telescoping identity gives
   $$V_r(q/p) - V_\infty(q/p) \;=\; \lim_{N \to \infty} p a_N (q/p)^N \;\ge\; \frac{p \delta}{p - q} \;>\; 0.$$
   Conversely, when $(p - q) a_0 \le q - 1$, $q a_0 \le p a_0 < q(a_0 + 1)$ forces $a_n = a_0$ for all $n$, with $V_r(q/p) = V_\infty(q/p) = p a_0$. $\square$

### 2.2 Regular Basis Reduction and Singular-Point Bypass

**Lemma 2.2 (Basis Extraction and Regular Shift).**
1. *$\mathbb{Q}$-valued $k$-regular case (Becker 1994):* Suppose $W(z) = \sum c_n z^n \in \mathbb{Q}[[z]]$ is $k$-regular ($k \ge 2$). Its $k$-kernel spans a finite-dimensional $\mathbb{Q}$-vector space with basis series $g_1(z), \dots, g_R(z) \in \mathbb{Q}[[z]]$ ($g_1 = W$) satisfying
   $$\mathbf{g}(z) \;=\; M(z)\, \mathbf{g}(z^k), \qquad M(z) \in M_R(\mathbb{Q}[z]), \quad \deg M \le k - 1.$$
   From the linear representation $c_n = \mathbf{v}^T M_{d_0} \cdots M_{d_\ell} \mathbf{u}$ ($\ell = \lfloor \log_k n \rfloor + 1$) with $B_v := \max_a \|M_a\|_v < \infty$, submultiplicativity gives $|c_n|_v \le C_v\, n^{\log_k \max(1, B_v)}$ for all $n \ge 1$ at every place $v$ of $\mathbb{Q}$ (both Archimedean and $p$-adic), so $R_v(g_j) \ge 1$ at every place $v$.

   Let $\mathcal{W} := \mathrm{span}_{\mathbb{Q}(z)}\{1, g_1(z), \dots, g_R(z)\} \subset \mathbb{Q}((z))$ of dimension $t \ge 1$, and pick a $\mathbb{Q}(z)$-basis $\mathbf{h}(z) = (h_1(z), \dots, h_t(z))^T$ with $h_1(z) = 1$ and $h_2, \dots, h_t \in \{g_1, \dots, g_R\}$. Write $\mathbf{g}(z) = C(z)\mathbf{h}(z)$ ($C \in M_{R \times t}(\mathbb{Q}(z))$). Since $\mathbf{g}(z) = M(z) C(z^k) \mathbf{h}(z^k)$, we obtain $\mathbf{h}(z) = B(z) \mathbf{h}(z^k)$ with $B(z) \in M_t(\mathbb{Q}(z))$. If $\mathbf{u}(z)^T B(z) = \mathbf{0}$ ($\mathbf{u} \in \mathbb{Q}(z)^t$), then $\mathbf{u}(z)^T \mathbf{h}(z) = \mathbf{u}(z)^T B(z) \mathbf{h}(z^k) = 0$, forcing $\mathbf{u}(z) = \mathbf{0}$ by $\mathbb{Q}(z)$-independence of $h_1, \dots, h_t$; hence $B(z) \in \mathrm{GL}_t(\mathbb{Q}(z))$.

   Let $\mathcal{S} \subset \overline{\mathbb{Q}}$ be the finite union of poles of $C(z)$, poles of $B(z)$, and zeros of $\det B(z)$. For any $\alpha \in \mathbb{Q}^\times$ with $0 < |\alpha|_{v_1}, |\alpha|_{v_2} < 1$, the powers $\alpha^{k^n}$ are pairwise distinct and tend to $0$ at both $v_1$ and $v_2$, so there exists $s \ge 0$ such that $\beta := \alpha^{k^s}$ satisfies $\beta^{k^n} \notin \mathcal{S} \cup \{0\}$ for all $n \ge 0$. Iterating the **pole-free** polynomial matrix $s$ times gives $\mathbf{g}(z) = M_s(z) \mathbf{g}(z^{k^s})$ where $M_s(z) := M(z) M(z^k) \cdots M(z^{k^{s-1}}) \in M_R(\mathbb{Q}[z])$. Clearing the common polynomial denominator $D_C(z) \in \mathbb{Z}[z]$ of $C(z)$ ($D_C(\beta) \neq 0$) gives
   $$D_C(z^{k^s})\, \mathbf{g}(z) \;=\; M_s(z)\big(D_C(z^{k^s}) C(z^{k^s})\big)\mathbf{h}(z^{k^s}) \qquad \text{in } \mathbb{Q}[[z]]^R.$$
   Evaluating row $1$ at $z = \alpha$ in both completions $\mathbb{Q}_{v_1}$ and $\mathbb{Q}_{v_2}$ and dividing by $D_C(\beta) \neq 0$ produces the **identical rational vector** $\boldsymbol{\mu}^T := e_1^T M_s(\alpha) C(\beta) \in \mathbb{Q}^t$ at both places:
   $$W_{v}(\alpha) \;=\; \sum_{i=1}^t \mu_i\, h_{i, v}(\beta) \qquad (v \in \{v_1, v_2\}).$$
   Note that this identity holds even when $B(\alpha)$ or $C(\alpha)$ has a pole or $\det B(\alpha) = 0$.

2. *General $M_k$-Mahler case (including singular points):* Suppose $W(z) \in \mathbb{Q}[[z]]$ satisfies a minimal homogeneous $k$-Mahler equation $P_0(z) W(z) + P_1(z) W(z^k) + \dots + P_d(z) W(z^{k^d}) = 0$ ($P_i \in \mathbb{Q}[z]$, $P_0, P_d \not\equiv 0$) and $0 < |\alpha|_{v_i} < \min(1, R_{v_i}(W))$ ($i = 1, 2$). Let $E_0 := \sum_{j = 0}^\infty \mathrm{ord}_{z = \alpha^{k^j}} P_0(z) < \infty$ (finite because the iterates $\alpha^{k^j}$ are pairwise distinct). Differentiation does not decrease radii of convergence in either $\mathbb{R}$ or $\mathbb{Q}_r$ (since $|n(n-1)\cdots(n-j+1)|_r \le 1$). The finite-dimensional $\mathbb{Q}(z)$-space
   $$\mathcal{W}_{E_0} \;:=\; \mathrm{span}_{\mathbb{Q}(z)}\big\{1,\, W^{(j)}(z^{k^i}) : 0 \le j \le E_0,\, 0 \le i < d\big\}$$
   is closed under $z \mapsto z^k$; selecting a $\mathbb{Q}(z)$-basis $\widetilde{\mathbf{h}}(z) = (1, \widetilde{h}_2(z), \dots, \widetilde{h}_{\widetilde{t}}(z))^T$ directly as a subset of $\{1, W^{(j)}(z^{k^i}) : 0 \le j \le E_0,\, 0 \le i < d\}$ ensures that every $\widetilde{h}_a \in \mathbb{Q}[[z]]$ inherits $R_v(\widetilde{h}_a) \ge \min(1, R_v(W))$ and satisfies $\widetilde{\mathbf{h}}(z) = \widetilde{B}(z) \widetilde{\mathbf{h}}(z^k)$ with $\widetilde{B} \in \mathrm{GL}_{\widetilde{t}}(\mathbb{Q}(z))$. Choose $s \ge 0$ so that $\beta := \alpha^{k^s}$ is regular for $\widetilde{B}$ and avoids all poles of the coordinate matrix $\widetilde{C}$ expressing $\{W^{(j)}(z^{k^i})\}$ in the basis $\widetilde{\mathbf{h}}$. At each step $j = 0, \dots, s - 1$, if $P_0(\alpha^{k^j}) = 0$ with order $e_j \ge 1$, differentiating $P_0(z) W(z) = -\sum_{i=1}^d P_i(z) W(z^{k^i})$ up to order $m + e_j$ and solving the lower-triangular system (dividing only by $P_0^{(e_j)}(\alpha^{k^j}) \neq 0$) expresses $W_v^{(m)}(\alpha^{k^j})$ as a $\mathbb{Q}$-linear combination of derivatives of order $\le m + e_j$ at $\alpha^{k^{j+1}}, \dots, \alpha^{k^{j+d}}$. Inducting from $j = 0$ to $j = s$ uses total derivative order $\le \sum_{j < s} e_j \le E_0$ and expresses $W_v(\alpha) = \sum_{a=1}^{\widetilde{t}} \widetilde{\mu}_a \widetilde{h}_{a, v}(\beta)$ with the **identical** rational vector $\widetilde{\boldsymbol{\mu}} \in \mathbb{Q}^{\widetilde{t}}$ at both $v_1$ and $v_2$. $\square$

### 2.3 Self-Contained Elementary Proofs for Ranks $t = 1$ and $t = 2$

Before proving Theorem 1 in full generality, we record the two elementary low-rank cases that are formalized **100% unconditionally** in `antihydra_non_automatic.lean` (Part B, zero external hypotheses):

- **Rank $t = 1$ (Rationality / Ultimate Periodicity, all $(p, q)$):** If $R(z) W(z) = P(z)$ ($P, R \in \mathbb{Z}[z]$, $R \not\equiv 0$), cancelling any common $(p z - q)$ factors via Gauss's Lemma ($\gcd(p, q) = 1$) reduces to $R(q/p) \neq 0$. The polynomial–series product identity gives $R(q/p) W_v(q/p) = P(q/p)$ at both $v = r$ and $v = \infty$, forcing $W_r(q/p) = W_\infty(q/p)$ and contradicting Lemma 2.1.
- **Rank $t = 2$ at $(p, q, r) = (3, 2, 2)$ (Elementary $2$-Adic Mahler Lifting):** Suppose $Q(z) \notin \mathbb{Q}(z)$ satisfies $V(z) Q(z) = U(z) Q(z^k) + W(z)$ ($\deg(U, V, W) \le \Delta$), $U((2/3)^{k^{s+n}}) \neq 0$ for all $n \ge 0$, and $Q_2((2/3)^{k^s}) = a_0 / b_0 \in \mathbb{Q}$. Set $D := 4\Delta + 1$ so that $3^{D + \Delta} = 3^{5\Delta + 1} \le 4^{4\Delta + 1} = 2^{2 D}$ (via $3^5 = 243 < 256 = 2^8$). Solving the $2D + 1$ homogeneous integer equations in $2D + 2$ unknowns yields $(P_0, P_1) \in \mathbb{Z}[z]^2_{\le D} \setminus \{(0, 0)\}$ such that $E(z) := P_0(z) + P_1(z) Q(z)$ vanishes to order $m \ge 2D + 1$. Since $Q \notin \mathbb{Q}(z)$, $E \not\equiv 0$, so $E_m \neq 0$ is fixed. Pushing $Q_2((2/3)^{k^{s+n}}) = a_n / b_n$ forward via the functional equation gives $\max(|a_n|, b_n) \le H_0 C^n 3^{\Delta L_n}$ ($L_n := k^{s + n}$). For $L_n > v_2(|E_m|)$, exact $2$-adic leading-term dominance forces the integer $A_n := b_n \cdot 3^{D L_n} P_0((2/3)^{L_n}) + a_n \cdot 3^{D L_n} P_1((2/3)^{L_n})$ to satisfy $A_n \neq 0$ and $2^{m L_n} \mid A_n$, yielding
  $$2^{(2 D + 1) L_n} \;\le\; 2^{m L_n} \;\le\; |A_n|_\infty \;\le\; C_{\mathrm{tot}} C^n 3^{(D + \Delta) L_n} \;\le\; C_{\mathrm{tot}} C^n 2^{2 D L_n},$$
  hence $2^{2^n} \le 2^{L_n} \le C_{\mathrm{tot}} C^n$, contradiction for large $n$. This unconditionally rules out all rank-$\le 2$ $M_k$-Mahler equations (including Period-Doubling, Thue–Morse, and Regular Paperfolding) for Antihydra, $g_{3/2}$, and every base-$3/2$ orbit.

---

## 3. Complete Proof of Theorem 1 ($r$-Adic Linear-Relation Lifting)

We prove Theorem 1 for any $\beta = q/p \in \mathbb{Q}^\times$ ($p, q \in \mathbb{Z}$, $p \ge 1$, $\gcd(p, q) = 1$, $v_r(q) \ge 1$, $0 < |\beta|_r = r^{-v_r(q)} < \min(1, R_r)$; note $|q|_\infty$ need not be smaller than $p$, so set $H := \max(|q|_\infty, p) \ge 2$). Suppose for contradiction that there exists a nonzero vector $\boldsymbol{\lambda} \in \mathbb{Q}^t \setminus \{\mathbf{0}\}$ such that
$$\boldsymbol{\lambda}^T \mathbf{h}_r(\beta) \;=\; 0 \qquad \text{in } \mathbb{Q}_r.$$

### 3.1 Step (Rel): Joint Relation Ideal $\mathcal{I}_0$ and Smooth Étale Curve Slice $C_0 \subseteq W$

For $n \ge 0$, define $\mathcal{B}_n(z) := B(z) B(z^k) \cdots B(z^{k^{n-1}}) \in \mathrm{GL}_t(\mathbb{Q}(z))$, so $\mathbf{h}(z) = \mathcal{B}_n(z) \mathbf{h}(z^{k^n})$ and $\mathcal{B}_{n+m}(z) = \mathcal{B}_n(z) \mathcal{B}_m(z^{k^n})$. Let $\mathbf{Y} = (Y_{i, j})_{1 \le i, j \le t}$ be $t^2$ indeterminates and define the linear form
$$F(\mathbf{Y}, z) \;:=\; \boldsymbol{\lambda}^T \mathbf{Y} \mathbf{h}(z) \;\in\; \mathbb{Q}[\mathbf{Y}][[z]].$$
For every $n \ge 0$, $F_r(\mathcal{B}_n(\beta), \beta^{k^n}) = \boldsymbol{\lambda}^T \mathcal{B}_n(\beta) \mathbf{h}_r(\beta^{k^n}) = \boldsymbol{\lambda}^T \mathbf{h}_r(\beta) = 0$.

Define the **joint** Zariski-closure ideal in $(\mathbf{Y}, z)$ (not in $\mathbf{Y}$ alone):
$$\mathcal{I}_0 \;:=\; \Big\{ P \in \mathbb{Q}[\mathbf{Y}, z] : \exists\, n_0,\; \forall n \ge n_0,\; P\big(\mathcal{B}_n(\beta), \beta^{k^n}\big) = 0 \Big\}, \qquad \mathcal{I} \;:=\; \mathcal{I}_0 \cdot \mathbb{Q}(z)[\mathbf{Y}].$$

**Properties of $\mathcal{I}_0$ and $\mathcal{I}$:**
1. *Proper radicality and saturation ($\mathcal{I} \cap \mathbb{Q}[\mathbf{Y}, z] = \mathcal{I}_0$):* Clearly $\mathcal{I}_0$ is a proper radical ideal with $\mathcal{I}_0 \cap \mathbb{Q}[z] = (0)$ (the points $\{\beta^{k^n}\}_{n \ge 0}$ are pairwise distinct since $0 < |\beta|_r < 1$) and $\det \mathbf{Y} \notin \mathcal{I}_0$. Moreover, if $P \in \mathcal{I} \cap \mathbb{Q}[\mathbf{Y}, z]$, clearing denominators gives $q(z) \in \mathbb{Q}[z] \setminus \{0\}$ with $q(z) P(\mathbf{Y}, z) \in \mathcal{I}_0$. Because $q$ has finitely many roots and $\{\beta^{k^n}\}$ are pairwise distinct, $q(\beta^{k^n}) \neq 0$ for all $n \gg 1$, forcing $P(\mathcal{B}_n(\beta), \beta^{k^n}) = 0$ for all $n \gg 1$, hence $P \in \mathcal{I}_0$.
2. *Forward invariance:* For every $G \in \mathcal{I}_0$ and $m \ge 0$, let $q_m(z) \in \mathbb{Q}[z] \setminus \{0\}$ clear all poles of $\mathcal{B}_m(z)$. Then $Q_m(\mathbf{Y}, z) := q_m(z)^{\deg_{\mathbf{Y}} G} G(\mathbf{Y}\mathcal{B}_m(z), z^{k^m}) \in \mathbb{Q}[\mathbf{Y}, z]$ satisfies $Q_m(\mathcal{B}_n(\beta), \beta^{k^n}) = q_m(\beta^{k^n})^{\deg G} G(\mathcal{B}_{n+m}(\beta), \beta^{k^{n+m}}) = 0$ for all $n \gg 1$, hence $Q_m \in \mathcal{I}_0$.

**Smooth Étale Curve Slice $C_0 \subseteq W$ at a $\mathbb{Q}$-Rational Point (Avoiding Wild Ramification at $z = 0$):**
Let $W := V(\mathcal{I}_0) \subset \mathbb{A}^{t^2}_{\mathbf{Y}} \times \mathbb{A}^1_z$. By Noetherianity of $\mathbb{Q}[\mathbf{Y}, z]$, fixing a finite generating set of $\mathcal{I}_0$ and letting $N_0$ be the maximum of their vanishing indices, we have $W = \overline{\{(\mathcal{B}_n(\beta), \beta^{k^n}) : n \ge N\}}^{\mathrm{Zar}}$ for every $N \ge N_0$. Every irreducible component $W_i$ of $W$ dominates $\mathbb{A}^1_z$ (a component with constant $z = c$ can contain at most one point $(\mathcal{B}_n(\beta), \beta^{k^n})$, impossible for large $N$). In characteristic $0$, the locus $W_{\mathrm{et}} \subset W$ of smooth points belonging to a unique irreducible component $W_i$ (of dimension $d_i + 1 \ge 1$) at which the projection $W_i \to \mathbb{A}^1_z$ is smooth—equivalently, where the vertical Jacobian $\frac{\partial(G_1, \dots, G_L)}{\partial \mathbf{Y}}$ has full rank $m_0 := t^2 - d_i$—is Zariski-open and dense in $W$.

Write $B(w) = \frac{1}{w^{d_0} \widetilde{Q}_B(w)} N_B(w)$ with $\widetilde{Q}_B \in \mathbb{Z}[w]$, $\widetilde{Q}_B(0) \neq 0$, $N_B \in M_t(\mathbb{Z}[w])$, and set $r_B := \min\{|\zeta|_r : \widetilde{Q}_B(\zeta) = 0\} > 0$ (or $r_B := 1$ if $\widetilde{Q}_B$ is constant). Choose $k_0 \in \mathbb{N}$ large enough that:
1. $|\xi|_r < \min(r_B, R_r, 1)$, where $\xi := \beta^{k^{k_0}} \in \mathbb{Q}^\times$, and
2. $p_{k_0} := (\mathcal{B}_{k_0}(\beta), \xi) \in W_{\mathrm{et}}$.

Let $W_i$ be the unique irreducible component of $W$ containing $p_{k_0}$, of dimension $d_i + 1$ ($d_i \ge 0$). Choose $m_0 = t^2 - d_i$ generators $H_1, \dots, H_{m_0} \in \mathcal{I}_0$ whose Jacobian with respect to $m_0$ matrix coordinates $\mathbf{Y}'$ is invertible at $p_{k_0}$.
- **Explicit Hyperplane Slicing when $d_i > 0$:** When $d_i > 0$, slice $W_i$ at $p_{k_0}$ by the $d_i$ affine $\mathbb{Q}$-hyperplanes freezing the remaining $d_i$ transverse coordinates $\mathbf{Y}''$ to their exact rational values $\mathbf{Y}''_{k_0}$ in $\mathcal{B}_{k_0}(\beta)$ (more generally, any $d_i$ generic $\mathbb{Q}$-hyperplanes through $p_{k_0}$ transverse to the vertical fiber $W_i \cap \{z = \xi\}$). Because $\det\frac{\partial(H_1, \dots, H_{m_0})}{\partial \mathbf{Y}'}(p_{k_0}) \neq 0$, the intersection
  $$C \;:=\; W_i \cap \{\mathbf{Y}'' = \mathbf{Y}''_{k_0}\} \;\subseteq\; W$$
  is smooth of dimension $1$ at the $\mathbb{Q}$-rational point $p_{k_0}$ and étale over $\mathbb{A}^1_z$ at $z = \xi$. Hence $p_{k_0}$ lies on a unique irreducible (and, being smooth at a $\mathbb{Q}$-point, geometrically irreducible and $\mathbb{Q}$-defined) $1$-dimensional component $C_0 \subseteq C \subseteq W$, étale over $\mathbb{A}^1_z$ at $z = \xi$. (When $d_i = 0$, $W_i$ is already a $1$-dimensional curve étale over $\mathbb{A}^1_z$ at $p_{k_0}$, so $C_0 = C = W_i$ with zero slicing needed.)

By Hensel's Lemma / the formal Implicit Function Theorem over $\mathbb{Q}$ applied to $\mathbf{H}(\mathbf{Y}', \mathbf{Y}''_{k_0}, z) = \mathbf{0}$ at $p_{k_0}$, there is a unique formal power series vector $\mathbf{Y}'(z) \in \mathbb{Q}[[z - \xi]]^{m_0}$ with $\mathbf{Y}'(\xi) = \mathbf{Y}'_{k_0}$ and $\mathbf{H}(\mathbf{Y}'(z), \mathbf{Y}''_{k_0}, z) \equiv \mathbf{0}$. Because $\boldsymbol{\Theta}_{k_0}(z) := (\mathbf{Y}'(z), \mathbf{Y}''_{k_0}) \in \mathrm{GL}_t(\mathbb{Q}[[z - \xi]])$ parametrizes the unique irreducible $\mathbb{Q}$-defined curve component $C_0$ through $p_{k_0}$, every coordinate of $\boldsymbol{\Theta}_{k_0}(z)$ is **strictly algebraic over $\mathbb{Q}(z)$** (essential for the Galois-norm descent in §3.3). By **Eisenstein's Theorem (1852)** applied in the local parameter $u := z - \xi$, there exists $A_0 \in \mathbb{Z}_{\ge 1}$ with $A_0^{n+1} c_n \in \mathbb{Z}$ for all Taylor coefficients $c_n$ of $\boldsymbol{\Theta}_{k_0}(z)$, so $\boldsymbol{\Theta}_{k_0}(z)$ converges on an $r$-adic closed disc $\overline{D}_r(\xi, \rho_0) := \{z \in \mathbb{C}_r : |z - \xi|_r \le \rho_0\}$ with $0 < \rho_0 < |\xi|_r$.

Since $p_{k_0}$ lies smoothly on the unique component $W_i$, $H_1, \dots, H_{m_0}$ generate $\mathcal{I}_0 \cdot \mathcal{O}_{\mathbb{A}^{t^2+1}, p_{k_0}}$, so every $G \in \mathcal{I}_0$ vanishes identically on $W_i$, hence on $C_0 \subseteq C$, hence $G(\boldsymbol{\Theta}_{k_0}(z), z) \equiv 0$ on $\overline{D}_r(\xi, \rho_0)$ (even when $W$ is reducible).

**Iterated Relation Matrices $\boldsymbol{\Theta}_n(z)$:** For every $n \ge k_0$, define
$$\boldsymbol{\Theta}_n(z) \;:=\; \boldsymbol{\Theta}_{k_0}(z)\, \mathcal{B}_{n - k_0}(z).$$
Because $\rho_0 < |\xi|_r < \min(r_B, R_r, 1)$ and $|\cdot|_r$ is ultrametric, every $z \in \overline{D}_r(\xi, \rho_0)$ satisfies $|z|_r = |\xi|_r$, hence $|z^{k^j}|_r = |\xi|_r^{k^j} \le |\xi|_r < \min(r_B, R_r, 1)$ for all $j \ge 0$. Every nonzero pole $\zeta'$ of $B(z^{k^j})$ satisfies $|\zeta'|_r \ge \min(r_B, 1) > |\xi|_r = |z|_r$, so $B(z^{k^j})$ has zero poles on $\overline{D}_r(\xi, \rho_0)$ and $|\widetilde{Q}_B(z^{k^j})|_r = |\widetilde{Q}_B(0)|_r > 0$ identically. Consequently, for **every** $n \ge k_0$ (even if $W$ is reducible and $(\mathcal{B}_n(\beta), \beta^{k^n})$ hops between components):
1. $\boldsymbol{\Theta}_n(z)$ is analytic on $\overline{D}_r(\xi, \rho_0)$ with exact evaluation $\boldsymbol{\Theta}_n(\xi) = \mathcal{B}_{k_0}(\beta) \mathcal{B}_{n - k_0}(\beta^{k^{k_0}}) = \mathcal{B}_n(\beta)$;
2. By forward invariance of $\mathcal{I}_0$, $Q_{n - k_0} \in \mathcal{I}_0$ vanishes on $W_i$, so $G(\boldsymbol{\Theta}_n(z), z^{k^{n - k_0}}) \equiv 0$ on $\overline{D}_r(\xi, \rho_0)$ for every $G \in \mathcal{I}_0$;
3. Since $\mathbf{h}_r(z) = \mathcal{B}_{n - k_0}(z) \mathbf{h}_r(z^{k^{n - k_0}})$ on $\overline{D}_r(\xi, \rho_0)$,
   $$F\big(\boldsymbol{\Theta}_n(z), z^{k^{n - k_0}}\big) \;=\; \boldsymbol{\lambda}^T \boldsymbol{\Theta}_{k_0}(z)\mathcal{B}_{n - k_0}(z)\mathbf{h}_r(z^{k^{n - k_0}}) \;=\; \boldsymbol{\lambda}^T \boldsymbol{\Theta}_{k_0}(z)\mathbf{h}_r(z) \;=:\; g(z)$$
   is **strictly independent of $n$**.

---

### 3.2 Key Lemma: $g(z) := F(\boldsymbol{\Theta}_{k_0}(z), z) \equiv 0$ on $\overline{D}_r(\xi, \rho_0)$

Assume for contradiction that $g(z) \not\equiv 0$ on $\overline{D}_r(\xi, \rho_0)$. Since $g(\xi) = \boldsymbol{\lambda}^T \mathcal{B}_{k_0}(\beta) \mathbf{h}_r(\beta^{k^{k_0}}) = \boldsymbol{\lambda}^T \mathbf{h}_r(\beta) = 0$, we may factor
$$g(z) \;=\; (z - \xi)^e\, \tilde{g}(z), \qquad e := \mathrm{ord}_{z = \xi}\, g(z) \ge 1, \quad \tilde{g}(z) = \sum_{j = 0}^\infty a_{e + j}(z - \xi)^j, \quad \tilde{g}(\xi) = a_e \neq 0.$$
Because $\tilde{g}(z)$ converges on $\overline{D}_r(\xi, \rho_0)$, $\sup_{j \ge 1} |a_{e+j}|_r \rho_0^j < \infty$, so we may shrink $\rho \in (0, \rho_0) \cap |\mathbb{C}_r^*|_r$ small enough that $|a_{e+j}|_r \rho^j < |a_e|_r$ for all $j \ge 1$. By ultrametric dominance, on the boundary circle $|z - \xi|_r = \rho$ in $\mathbb{C}_r$,
$$|\tilde{g}(z)|_r \;=\; |\tilde{g}(\xi)|_r \;=\; |a_e|_r, \qquad |g(z)|_r \;=\; |a_e|_r \rho^e \;=:\; c_F \;>\; 0 \qquad \forall z \in \mathbb{C}_r,\; |z - \xi|_r = \rho,$$
where $c_F > 0$ is **strictly constant** on $|z - \xi|_r = \rho$ and **independent of $n, \delta_1, \delta_2$**.

#### Exact Bi-Graded Dimension Count (Valid for All $d \ge 0$, Including $d = 0$)

Let $K := \mathbb{Q}(z)$ and let $h(\delta) := \dim_K\big(K[\mathbf{Y}]_{\le \delta} / \mathcal{I}(\delta)\big)$, where $\mathcal{I}(\delta) := \mathcal{I} \cap K[\mathbf{Y}]_{\le \delta}$. Homogenizing $\mathcal{I}$ with $Y_0$ identifies $K[\mathbf{Y}]_{\le \delta} / \mathcal{I}(\delta) \cong (K[Y_0, \mathbf{Y}] / \mathcal{I}^h)_\delta$, so by the Hilbert–Serre theorem,
$$h(\delta) \;=\; \frac{D_0}{d!}\, \delta^d + O(\delta^{d - 1}) \qquad (\delta \gg 1),$$
where $d := \dim_K W_K = \max_i d_i \ge 0$ and $D_0 \in \mathbb{Z}_{\ge 1}$ is the projective degree of the $d$-dimensional locus of $W_K = \mathrm{Spec}(K[\mathbf{Y}]/\mathcal{I})$. In particular, in the $1$-dimensional graph case $d = 0$ (where $\mathbf{Y}$ is completely algebraic over $z$), $h(\delta) = D_0 \ge 1$ is a positive constant for all $\delta \gg 1$.

For each $\delta \ge 0$, fix monomials $e_1(\mathbf{Y}), \dots, e_{h(\delta)}(\mathbf{Y})$ of total degree $\le \delta$ forming a $K$-basis of $K[\mathbf{Y}]_{\le \delta} / \mathcal{I}(\delta)$, and set
$$V_{\delta, \delta_2} \;:=\; \bigoplus_{\nu = 1}^{h(\delta)} \mathbb{Q}[z]_{\le \delta_2}\, e_\nu(\mathbf{Y}) \;\subset\; \mathbb{Q}[\mathbf{Y}, z].$$
If $\sum_{\nu = 1}^{h(\delta)} a_\nu(z) e_\nu(\mathbf{Y}) \in \mathcal{I}$ with $a_\nu \in \mathbb{Q}[z]_{\le \delta_2} \subset K$, then $K$-linear independence of $e_1, \dots, e_{h(\delta)}$ modulo $\mathcal{I}$ forces $a_\nu = 0$ for every $\nu$. Hence:
$$V_{\delta, \delta_2} \cap \mathcal{I} \;=\; \{0\}, \qquad \dim_{\mathbb{Q}} V_{\delta, \delta_2} \;=\; h(\delta)(\delta_2 + 1) \quad \text{identically for all } d \ge 0.$$
Because $\mathcal{I}_0 \cap \mathbb{Q}[z] = (0)$, $\mathcal{I}$ can never diminish the $\delta_2 + 1$ freedom in $z$.

#### Step (AF): Auxiliary Function with Bilinear Vanishing Order

Fix $\delta_1, \delta_2 \in \mathbb{Z}_{\ge 1}$ (chosen below) and consider
$$E(\mathbf{Y}, w) \;:=\; \sum_{j = 0}^{\delta_1} P_j(\mathbf{Y}, w)\, F(\mathbf{Y}, w)^j, \qquad P_j \in V_{\delta_1 - j, \delta_2} \cap \mathbb{Z}[\mathbf{Y}, w].$$
Since $F(\mathbf{Y}, w)$ is linear in $\mathbf{Y}$, every monomial in $E$ has total $\mathbf{Y}$-degree $\le \delta_1$. Let $G_1, \dots, G_L \in \mathcal{I}_0$ generate $\mathcal{I}$. Reducing the finitely many monomials $\{\mathbf{Y}^{\mathbf{i}} : |\mathbf{i}| \le \delta_1\}$ modulo $\mathcal{I}$ over $\mathbb{Q}(w)$ onto $\{e_1(\mathbf{Y}), \dots, e_{h(\delta_1)}(\mathbf{Y})\}$ and clearing one common denominator $D_{\delta_1}(w) \in \mathbb{Z}[w] \setminus \{0\}$—depending **solely on $\delta_1$**, strictly independent of $\delta_2$ and $n$—yields exact polynomial identities
$$D_{\delta_1}(w)\, \mathbf{Y}^{\mathbf{i}} \;=\; \sum_{\ell = 1}^L \widetilde{A}_{\mathbf{i}, \ell}(\mathbf{Y}, w)\, G_\ell(\mathbf{Y}, w) \;+\; \sum_{\nu = 1}^{h(\delta_1)} \widetilde{R}_{\mathbf{i}, \nu}(w)\, e_\nu(\mathbf{Y}), \qquad \widetilde{A}_{\mathbf{i}, \ell} \in \mathbb{Z}[\mathbf{Y}, w],\; \widetilde{R}_{\mathbf{i}, \nu} \in \mathbb{Z}[w].$$
Substituting into $E(\mathbf{Y}, w) = \sum_{|\mathbf{i}| \le \delta_1} C_{\mathbf{i}}(w) \mathbf{Y}^{\mathbf{i}}$ yields the exact identity in $\mathbb{Q}[\mathbf{Y}][[w]]$:
$$D_{\delta_1}(w)\, E(\mathbf{Y}, w) \;=\; \sum_{\ell = 1}^L U_\ell(\mathbf{Y}, w)\, G_\ell(\mathbf{Y}, w) \;+\; \sum_{\nu = 1}^{h(\delta_1)} \widetilde{E}_\nu(w)\, e_\nu(\mathbf{Y}),$$
where $U_\ell(\mathbf{Y}, w) = \sum_{|\mathbf{i}| \le \delta_1} C_{\mathbf{i}}(w) \widetilde{A}_{\mathbf{i}, \ell}(\mathbf{Y}, w)$ and $\widetilde{E}_\nu(w) = \sum_{|\mathbf{i}| \le \delta_1} C_{\mathbf{i}}(w) \widetilde{R}_{\mathbf{i}, \nu}(w)$ have zero poles and converge on $|w|_r < R_r$.

- *Unknowns:* $(\delta_2 + 1) \sum_{j = 0}^{\delta_1} h(\delta_1 - j) = (\delta_2 + 1)\big(\frac{D_0}{(d + 1)!}\delta_1^{d+1} + O(\delta_1^d)\big)$ (for $d = 0$, $(\delta_2 + 1)(D_0 \delta_1 + O(1))$, where the factor $\delta_1$ comes from the $\delta_1 + 1$ powers $F^j$).
- *Equations to enforce $\mathrm{ord}_{w = 0} \widetilde{E}_\nu(w) \ge M$ for all $\nu = 1, \dots, h(\delta_1)$:* $h(\delta_1) \cdot M = \big(\frac{D_0}{d!}\delta_1^d + O(\delta_1^{d-1})\big) M$.

Thus for all $\delta_1 \ge \delta_1^{(0)}$, $\frac{\sum_{j=0}^{\delta_1} h(\delta_1 - j)}{h(\delta_1)} \ge \frac{\delta_1}{2(d + 1)}$ for **every** $d \ge 0$. Setting
$$M \;:=\; \left\lfloor \frac{\delta_1 \delta_2}{2(d + 1)} \right\rfloor$$
strictly ensures fewer homogeneous $\mathbb{Q}$-linear equations than unknowns. Elementary linear algebra over $\mathbb{Q}$ (clearing one integer denominator) yields a nonzero tuple $(P_0, \dots, P_{\delta_1}) \neq \mathbf{0}$ with $P_j \in V_{\delta_1 - j, \delta_2} \cap \mathbb{Z}[\mathbf{Y}, w]$ such that $\widetilde{E}_\nu(w) = w^M H_\nu(w)$, where each $H_\nu(w)$ converges on $|w|_r < R_r$.

#### Step (NV): $j_0$-Reduction and Infinite Non-Vanishing at $m = 0$

Let $j_0 := \min\{ j \in \{0, \dots, \delta_1\} : P_j \neq 0 \}$, and define directly (without dividing by $g(\xi) = 0$)
$$\widetilde{E}(\mathbf{Y}, w) \;:=\; \sum_{j = j_0}^{\delta_1} P_j(\mathbf{Y}, w)\, F(\mathbf{Y}, w)^{j - j_0}.$$
Because $P_{j_0} \in V_{\delta_1 - j_0, \delta_2} \setminus \{0\}$ and $V_{\delta_1 - j_0, \delta_2} \cap \mathcal{I} = \{0\}$, we have $P_{j_0} \notin \mathcal{I}$, hence $P_{j_0} \notin \mathcal{I}_0$ (since $\mathcal{I}_0 = \mathcal{I} \cap \mathbb{Q}[\mathbf{Y}, z]$). By definition of $\mathcal{I}_0$, there exist **infinitely many $n \ge k_0$** such that
$$\gamma_n \;:=\; P_{j_0}\big(\mathcal{B}_n(\beta),\, \beta^{k^n}\big) \;\in\; \mathbb{Q} \setminus \{0\}.$$

#### Step (UB): Constant-Term Isolation ($m = 0$) and Ultrametric Upper Bound

For every $n \ge k_0$, the function
$$u_n(z) \;:=\; \widetilde{E}\big(\boldsymbol{\Theta}_n(z),\, z^{k^{n - k_0}}\big) \;=\; \sum_{j = j_0}^{\delta_1} P_j\big(\boldsymbol{\Theta}_n(z),\, z^{k^{n - k_0}}\big)\, g(z)^{j - j_0} \;=\; \sum_{m = 0}^\infty b_m (z - \xi)^m$$
is manifestly analytic on $\overline{D}_r(\xi, \rho)$. At the center $z = \xi$, every term with $j > j_0$ vanishes because $g(\xi) = 0$, leaving the purely rational constant term
$$b_0 \;=\; u_n(\xi) \;=\; P_{j_0}\big(\boldsymbol{\Theta}_n(\xi),\, \xi^{k^{n - k_0}}\big) \;=\; P_{j_0}\big(\mathcal{B}_n(\beta),\, \beta^{k^n}\big) \;=\; \gamma_n \;\in\; \mathbb{Q}.$$
*Zero transcendental leakage:* Steps (UB) and (LB) evaluate **exclusively at $m = 0$** along the infinite subsequence where $\gamma_n \neq 0$; indices with $\gamma_n = 0$ are discarded, and no derivative coefficient $b_m$ ($m \ge 1$) of $u_n$ or $\mathbf{h}_r$ is ever inspected.

By the ultrametric maximum modulus principle on $\overline{D}_r(\xi, \rho)$ over $\mathbb{C}_r$ (whose residue field $\overline{\mathbb{F}}_r$ is infinite, ensuring $\max_{m \ge 0} |b_m|_r \rho^m = \max_{|z - \xi|_r = \rho} |u_n(z)|_r$),
$$|\gamma_n|_r \;=\; |b_0|_r \;\le\; \max_{m \ge 0} |b_m|_r \rho^m \;=\; \max_{\substack{z \in \mathbb{C}_r \\ |z - \xi|_r = \rho}} |u_n(z)|_r.$$
On the fixed circle $|z - \xi|_r = \rho$ in $\mathbb{C}_r$, set $w := z^{k^{n - k_0}}$. Since $\rho < |\xi|_r$, $|w|_r = |\xi|_r^{k^{n - k_0}} = |\beta|_r^{k^n} = r^{-v_r(q) k^n}$ identically on $|z - \xi|_r = \rho$. Moreover:
1. $G_\ell(\boldsymbol{\Theta}_n(z), w) = 0$ identically and $E(\boldsymbol{\Theta}_n(z), w) = g(z)^{j_0} u_n(z)$, so
   $$D_{\delta_1}(w)\, g(z)^{j_0}\, u_n(z) \;=\; w^M \sum_{\nu = 1}^{h(\delta_1)} H_\nu(w)\, e_\nu\big(\boldsymbol{\Theta}_n(z)\big).$$
2. On $|z - \xi|_r = \rho$, $|g(z)|_r^{j_0} = c_F^{j_0} \ge \min(1, c_F)^{\delta_1} > 0$ is strictly constant and independent of $n, \delta_2$. Dividing by $g(z)^{j_0}$ on $|z - \xi|_r = \rho$ causes **zero loss in the vanishing order $M$** (which lives in the shrinking variable $w \to 0$, whereas $g(z)$ lives on the fixed circle $|z - \xi|_r = \rho$).
3. Write $D_{\delta_1}(w) = w^{v_D(\delta_1)} \widetilde{D}(w)$ with $\widetilde{D}(0) \neq 0$. For all $n \gg 1$ (relative to fixed $\delta_1$), $|w|_r$ is strictly smaller than every nonzero root modulus of $\widetilde{D}$, so $|D_{\delta_1}(w)|_r = |\widetilde{D}(0)|_r \cdot r^{-v_r(q) v_D(\delta_1) k^n}$, where $v_D(\delta_1)$ is independent of $\delta_2$ and $n$.
4. For $n \gg 1$, $|w|_r \le R_r / 2$, so $|H_\nu(w)|_r \le C_H(\delta_1, \delta_2)$ is bounded independently of $n$ (for $\mathbf{h} \in \mathbb{Z}[[z]]^t$, $|H_\nu(w)|_r \le |L_0|_r^{-\delta_1}$ independently of both $n$ and $\delta_2$; for $R_r < 1$, a factor $(R_r/2)^{-M}$ enters $C_H(\delta_1, \delta_2)$, still strictly independent of $n$).
5. Set $v_Q := v_r(\widetilde{Q}_B(0)) \ge 0$ and $C_\Theta := \max\!\big(1,\, \sup_{|z - \xi|_r \le \rho} |\boldsymbol{\Theta}_{k_0}(z)|_r\big) \ge 1$. For all $j \ge 0$ on $|z - \xi|_r = \rho$, $|B(z^{k^j})|_r \le r^{v_Q} \cdot r^{v_r(q) d_0 k^{k_0 + j}}$, so multiplying $j = 0, \dots, n - k_0 - 1$ gives $|\boldsymbol{\Theta}_n(z)|_r \le C_\Theta r^{v_Q n} r^{\frac{v_r(q) d_0}{k - 1} k^n}$. Because this upper bound is $\ge 1$, every monomial $e_\nu(\boldsymbol{\Theta}_n(z))$ of degree $\le \delta_1$ satisfies $|e_\nu(\boldsymbol{\Theta}_n(z))|_r \le C_\Theta^{\delta_1} r^{v_Q \delta_1 n} r^{\frac{v_r(q) d_0 \delta_1}{k - 1} k^n}$ (even if $|\boldsymbol{\Theta}_n(z)|_r < 1$).

Combining (1)–(5), for all sufficiently large $n \ge k_0$:
$$|\gamma_n|_r \;\le\; C_1(\delta_1, \delta_2) \cdot r^{v_Q \delta_1 n} \cdot r^{-v_r(q)\left(M \;-\; v_D(\delta_1) \;-\; \frac{d_0}{k - 1}\delta_1\right) k^n}.$$
*(If all $\widetilde{E}_\nu \equiv 0$, then $u_n \equiv 0$ on $|z - \xi|_r = \rho$ and hence $\gamma_n = 0$ for all $n \gg 1$, immediately contradicting Step (NV).)*

#### Step (LB): Product-Formula Lower Bound and Asymptotic Contradiction

Write $B(w) = Q_B(w)^{-1} N_B(w)$ with $Q_B \in \mathbb{Z}[w] \setminus \{0\}$, $N_B \in M_t(\mathbb{Z}[w])$, both of degree $\le \Delta_B$. Evaluating at $\beta^{k^j} = q^{k^j}/p^{k^j}$ and clearing $p^{\Delta_B k^j}$ yields integer entries and denominator bounded in absolute value by $C_B H^{\Delta_B k^j}$ ($H = \max(|q|_\infty, p)$). Multiplying $j = 0, \dots, n - 1$ gives $\mathcal{B}_n(\beta) = \mathbf{M}_n / D_n$ ($D_n \in \mathbb{Z} \setminus \{0\}$, $\mathbf{M}_n \in M_t(\mathbb{Z})$) with
$$|D_n|_\infty,\; \|\mathbf{M}_n\|_\infty \;\le\; (t C_B)^n \cdot H^{\frac{\Delta_B}{k - 1} k^n}.$$
Since $P_{j_0} \in \mathbb{Z}[\mathbf{Y}, w]$ has degree $\le (\delta_1, \delta_2)$, for every $n$ with $\gamma_n \neq 0$ the integer $N_n := D_n^{\delta_1} p^{\delta_2 k^n} \gamma_n \in \mathbb{Z} \setminus \{0\}$ satisfies $|N_n|_\infty \le C_2(\delta_1, \delta_2) (t C_B)^{\delta_1 n} H^{\left(\frac{\Delta_B}{k - 1}\delta_1 + \delta_2\right) k^n}$. Because $|D_n^{\delta_1} p^{\delta_2 k^n}|_r \le 1$, the elementary product formula $|N_n|_r \ge |N_n|_\infty^{-1}$ yields (for infinitely many $n$):
$$|\gamma_n|_r \;\ge\; |N_n|_r \;\ge\; |N_n|_\infty^{-1} \;\ge\; C_2(\delta_1, \delta_2)^{-1} (t C_B)^{-\delta_1 n} \cdot H^{-\left(\frac{\Delta_B}{k - 1}\delta_1 + \delta_2\right) k^n}.$$

Comparing $-\frac{1}{k^n} \log |\gamma_n|_r$ from Steps (UB) and (LB) as $n \to \infty$ along the infinite sequence $\gamma_n \neq 0$ (all $O(n)$ and $C_1, C_2$ factors vanish in the limit), we obtain a contradiction whenever
$$\left(\frac{\delta_1 \delta_2}{2(d + 1)} - 1 - v_D(\delta_1) - \frac{d_0}{k - 1}\delta_1\right) v_r(q)\log r \;>\; \left(\frac{\Delta_B}{k - 1}\delta_1 + \delta_2\right)\log H.$$
1. First fix $\delta_1 \ge \delta_1^{(0)}$ with $\frac{\delta_1}{2(d + 1)} v_r(q)\log r > 2 \log H$.
2. Next fix $\delta_2$ large enough that $\delta_2 \log H > \big(1 + v_D(\delta_1) + \frac{d_0 \delta_1}{k - 1}\big) v_r(q)\log r + \frac{\Delta_B \delta_1}{k - 1}\log H$ (note $v_D(\delta_1)$ is already fixed and independent of $\delta_2$).
3. Send $n \to \infty$ along $\gamma_n \neq 0$ to obtain a contradiction.

Therefore **$F(\boldsymbol{\Theta}_{k_0}(z), z) = \boldsymbol{\lambda}^T \boldsymbol{\Theta}_{k_0}(z) \mathbf{h}_r(z) \equiv 0$ on $\overline{D}_r(\xi, \rho_0)$**. $\square$

---

### 3.3 Step (Desc): Galois Norm Elimination and RREF Branch-Point Descent to $\mathbb{Q}(z)$

Set $\mathbf{w}(z)^T := \boldsymbol{\lambda}^T \boldsymbol{\Theta}_{k_0}(z) \in \mathbb{Q}[[z - \xi]]^t$. Because $\mathbf{w}(\xi)^T = \boldsymbol{\lambda}^T \mathcal{B}_{k_0}(\beta) \neq \mathbf{0}$, $\mathbf{w}(z) \not\equiv \mathbf{0}$; because $\boldsymbol{\Theta}_{k_0}(z)$ parametrizes the irreducible $1$-dimensional algebraic curve $C_0 \subseteq W$, every entry $w_i(z)$ is **algebraic over $\mathbb{Q}(z)$**; and by §3.2, $\mathbf{w}(z)^T \mathbf{h}_r(z) = 0$ in $\mathbb{Q}_r[[z - \xi]]$.

1. **Galois Norm Elimination:** Let $L / \mathbb{Q}(z)$ be the Galois closure of $\mathbb{Q}(z)(w_1, \dots, w_t)$ inside $\overline{\mathbb{Q}_r((z - \xi))}$. Clearing a common polynomial denominator $D_G(z) \in \mathbb{Q}[z] \setminus \{0\}$, the Galois norm
   $$P(z; X_1, \dots, X_t) \;:=\; D_G(z) \prod_{\sigma \in \mathrm{Gal}(L / \mathbb{Q}(z))} \left(\sum_{i = 1}^t \sigma(w_i)\, X_i\right) \;\in\; \mathbb{Q}[z][X_1, \dots, X_t] \setminus \{0\}$$
   is a nonzero homogeneous polynomial in $\mathbf{X}$ divisible by $\sum_{i=1}^t w_i(z) X_i$ in $\overline{\mathbb{Q}_r((z - \xi))}[\mathbf{X}]$ (no analyticity of the other conjugates at $\xi$ is needed). Hence $P(z; h_{1, r}(z), \dots, h_{t, r}(z)) = 0$ in $\mathbb{Q}_r[[z - \xi]]$.
2. **Ultrametric Identity Theorem:** The formal power series $\widetilde{G}(z) := P(z; h_1(z), \dots, h_t(z)) \in \mathbb{Q}[[z]]$ converges on the entire open disc $D_r(0, R_r) = \{z \in \mathbb{C}_r : |z|_r < R_r\}$. Because $|\cdot|_r$ is ultrametric and $|\xi|_r < R_r$, $\{|z - \xi|_r < R_r\} = \{|z|_r < R_r\}$, so the Taylor expansion of $\widetilde{G}(z)$ around $\xi$ converges on all of $D_r(0, R_r)$. Vanishing identically in $\mathbb{Q}_r[[z - \xi]]$ forces **$\widetilde{G}(z) \equiv 0$ in $\mathbb{Q}[[z]]$**.
3. **Puiseux Factorization and RREF Branch-Point Descent:** Let $\mathbb{A}$ denote the algebraic closure of $\overline{\mathbb{Q}}(z)$ inside the Puiseux field $\bigcup_{e \ge 1} \overline{\mathbb{Q}}((z^{1/e}))$, and embed $L \hookrightarrow \mathbb{A}$. Since the Puiseux field is an integral domain and $P(z; \mathbf{h}(z)) = 0$, some conjugate linear form vanishes: $\sum_{i=1}^t \sigma_0(w_i)(z) h_i(z) = 0$. Thus $V := \{\mathbf{v} \in \mathbb{A}^t : \mathbf{v}^T \mathbf{h}(z) = 0\} \neq \{\mathbf{0}\}$.
   - **Formal Laurent Embedding at $z = 0$:** Write any $\mathbf{v} \in V$ as $\mathbf{v} = \sum_{j = 0}^{e - 1} z^{j/e} \mathbf{v}_j(z)$ with $\mathbf{v}_j \in \overline{\mathbb{Q}}((z))^t$. The Puiseux automorphism $\tau(z^{1/e}) = \zeta_e z^{1/e}$ ($\zeta_e$ a primitive $e$-th root of unity) fixes $\overline{\mathbb{Q}}(z)$ and therefore preserves $\mathbb{A}$, so $z^{j/e} \mathbf{v}_j(z) = \frac{1}{e}\sum_{m = 0}^{e - 1} \zeta_e^{-j m} \tau^m(\mathbf{v}) \in \mathbb{A}^t$ and hence $\mathbf{v}_j \in (\mathbb{A} \cap \overline{\mathbb{Q}}((z)))^t$. Because $\mathbf{h} \in \mathbb{Q}[[z]]^t$ has integer exponents, separating fractional powers modulo $\mathbb{Z}$ forces $\mathbf{v}_j \in V$ for every $j$. Consequently, the unique reduced row-echelon basis matrix $R(z)$ of $V$ has entries in $\mathbb{A} \cap \overline{\mathbb{Q}}((z))$, yielding a field embedding $K_0 := \overline{\mathbb{Q}}(z)(R(z)) \hookrightarrow \overline{\mathbb{Q}}((z))$ (i.e., $K_0 / \overline{\mathbb{Q}}(z)$ has a place over $z = 0$ of ramification index $1$).
   - **Linear Disjointness and Branch-Locus Pullback in $\mathbb{C}^*$:** From $\mathbf{h}(z) = B(z)\mathbf{h}(z^k)$ ($B \in \mathrm{GL}_t(\mathbb{Q}(z))$), the RREF of $R(z) B(z)$ equals $R(z^k)$, so $K_1 := \overline{\mathbb{Q}}(z)(R(z^k)) \subseteq K_0$. Set $w := z^k$ and $K_0^{(k)} := \overline{\mathbb{Q}}(w)(R(w))$, so $K_1 = K_0^{(k)} \cdot \overline{\mathbb{Q}}(z)$. Every nontrivial intermediate field of the cyclic Kummer Galois extension $\overline{\mathbb{Q}}(z) / \overline{\mathbb{Q}}(w)$ has the form $\overline{\mathbb{Q}}(w^{1/m})$ ($m \mid k$, $m > 1$), which contains $w^{1/m} \notin \overline{\mathbb{Q}}((w))$, whereas $K_0^{(k)} \subset \overline{\mathbb{Q}}((w))$. Hence $K_0^{(k)} \cap \overline{\mathbb{Q}}(z) = \overline{\mathbb{Q}}(w)$. Since $\overline{\mathbb{Q}}(z) / \overline{\mathbb{Q}}(w)$ is Galois, $K_0^{(k)}$ and $\overline{\mathbb{Q}}(z)$ are linearly disjoint over $\overline{\mathbb{Q}}(w)$; in particular $[K_1 : \overline{\mathbb{Q}}(z)] = [K_0^{(k)} : \overline{\mathbb{Q}}(w)] = [K_0 : \overline{\mathbb{Q}}(z)]$, so $K_1 = K_0$. Let $\Sigma \subset \mathbb{C}^*$ be the finite branch locus of $K_0 / \overline{\mathbb{Q}}(z)$ in $\mathbb{C}^*$. Because $\overline{\mathbb{Q}}(z) / \overline{\mathbb{Q}}(w)$ is unramified at every $w = a \in \mathbb{C}^*$, linear disjointness implies that ramification of $K_0^{(k)} / \overline{\mathbb{Q}}(w)$ at $w = a \in \Sigma$ lifts to ramification of $K_1 = K_0$ over $\overline{\mathbb{Q}}(z)$ at every $b \in \mathbb{C}^*$ with $b^k = a$. Inducting shows $\{b \in \mathbb{C}^* : b^{k^n} = a\} \subseteq \Sigma$ for every $n \ge 1$, contradicting $|\Sigma| < \infty$ unless $\Sigma = \emptyset$.
   - **Kummer Cover Classification over $\mathbb{C}^*$:** With $\Sigma = \emptyset$, $K_0 \otimes_{\overline{\mathbb{Q}}} \mathbb{C} / \mathbb{C}(z)$ corresponds to a connected finite cover unramified over $\mathbb{C}^* = \mathbb{P}^1(\mathbb{C}) \setminus \{0, \infty\}$. Since $\pi_1(\mathbb{C}^*) \cong \mathbb{Z}$, every connected finite cover of $\mathbb{C}^*$ is a cyclic Kummer cover $\mathbb{C}(z^{1/N})$ ($N := [K_0 : \overline{\mathbb{Q}}(z)]$), which has a unique place over $z = 0$ of ramification index $N$. The embedding $K_0 \hookrightarrow \overline{\mathbb{Q}}((z))$ provides a place over $z = 0$ of ramification index $1$, forcing $N = 1$, hence $K_0 = \overline{\mathbb{Q}}(z)$ and $R(z) \in M_{s \times t}(\overline{\mathbb{Q}}(z))$. Expanding a nonzero row of $R(z)\mathbf{h}(z) = 0$ in a $\mathbb{Q}$-basis of its finite coefficient field produces a nontrivial $\mathbb{Q}(z)$-linear relation among $h_1(z), \dots, h_t(z)$, contradicting $\mathbb{Q}(z)$-linear independence. $\blacksquare$

---

## 4. Proofs of Theorem 2, Corollary 3, and Sharpness Controls

### 4.1 Proof of Theorem 2 (Bi-Place Value Equality)

Let $W(z) \in \mathbb{Q}[[z]]$ be an $M_k$-Mahler (or $\mathbb{Q}$-valued $k$-regular) power series with $0 < |\alpha|_{v_i} < \min(1, R_{v_i}(W))$ ($i = 1, 2$), and assume $W_{v_1}(\alpha) \in \mathbb{Q}$. By Lemma 2.2, there exist a $\mathbb{Q}(z)$-linearly independent Mahler basis $\mathbf{h}(z) = (1, h_2(z), \dots, h_t(z))^T$ satisfying $\mathbf{h}(z) = B(z) \mathbf{h}(z^k)$ ($B \in \mathrm{GL}_t(\mathbb{Q}(z))$), a regular shift $\beta = \alpha^{k^s}$, and a **single rational vector** $\boldsymbol{\mu} = (\mu_1, \dots, \mu_t)^T \in \mathbb{Q}^t$ such that
$$W_v(\alpha) \;=\; \mu_1 + \sum_{i = 2}^t \mu_i\, h_{i, v}(\beta) \qquad (v \in \{v_1, v_2\}).$$
At $v = v_1$, $\boldsymbol{\lambda} := (\mu_1 - W_{v_1}(\alpha),\, \mu_2,\, \dots,\, \mu_t)^T \in \mathbb{Q}^t$ satisfies $\boldsymbol{\lambda}^T \mathbf{h}_{v_1}(\beta) = 0$. Applying **Theorem 1** (when $v_1$ is a finite prime $r$) or **Adamczewski–Faverjon (`arXiv:2210.14528`, Theorem 2.1)** (when $v_1 = \infty$) forces $\boldsymbol{\lambda} = \mathbf{0}$, i.e., $\mu_1 = W_{v_1}(\alpha)$ and $\mu_2 = \dots = \mu_t = 0$. Substituting into the $v = v_2$ equation yields $W_{v_2}(\alpha) = \mu_1 = W_{v_1}(\alpha)$. $\blacksquare$

### 4.2 Proof of Corollary 3 (Ceiling/Floor Orbits and Modulo-$m$ Residues)

1. **Parts (1) and (2):** Let $1 < q < p$ ($\gcd(p, q) = 1$) and pick any prime $r \mid q$. By Lemma 2.1, both ceiling remainder series ($u_0 \ge 1$) and floor remainder series ($a_0 > \frac{q-1}{p-q}$) converge on $\{|z|_v < 1\}$ at $v \in \{r, \infty\}$ with $W_r(q/p) \in \mathbb{Q}$ and $W_r(q/p) \neq W_\infty(q/p)$. By Theorem 2, $W(z)$ cannot be an $M_k$-Mahler power series over $\mathbb{Q}(z)$ for any $k \ge 2$ (and in particular $(w_n), (v_n)$ are neither $k$-regular nor $k$-automatic).
2. **Parts (3) and (4) (Arbitrary Modulus $m \ge q$):** For every modulus $m \ge q$ (even when $\gcd(m, p q) = 1$), because $v_n = p a_n - q a_{n+1} \in \{0, \dots, q - 1\} \subseteq \{0, \dots, m - 1\}$,
   $$v_n \;=\; \big(p (a_n \bmod m) - q (a_{n+1} \bmod m)\big) \bmod m,$$
   and analogously $w_n = (q (u_{n+1} \bmod m) - p (u_n \bmod m)) \bmod m$. Since $k$-automaticity is closed under $1$-step shifts and deterministic finite-alphabet codings of pairs, if $(a_n \bmod m)_{n \ge 0}$ or $(u_n \bmod m)_{n \ge 0}$ were $k$-automatic for any $m \ge q$, then $(v_n)$ or $(w_n)$ would be $k$-automatic, contradicting Parts (1)–(2). Moreover, finite-valued (equivalently, bounded $\mathbb{Z}$-valued) $k$-regularity coincides with $k$-automaticity by Allouche–Shallit (1992, Theorem 2.3), so $(a_n \bmod m)_{n \ge 0}$ and $(u_n \bmod m)_{n \ge 0}$ are not $k$-regular either. At $(p, q) = (3, 2)$, $q = 2$ covers **every** modulus $m \ge 2$. $\blacksquare$

### 4.3 Sharpness Controls

- **Why bi-place separation $W_r(\alpha) \neq W_\infty(\alpha)$ is load-bearing:** Let $F(z)$ be the generating series of Thue–Morse or Period-Doubling, and set $W(z) := (3z - 2) F(z)$. Then $W$ is non-rational and $2$-automatic, yet $W_2(2/3) = 0 \in \mathbb{Q}$. Here $B(2/3)$ is singular ($\det B(2/3) = 0$) and $C(2/3)$ has a pole; shifting via the pole-free $M_s(2/3)$ to regular $\beta = (2/3)^{2^s}$ ($s \ge 1$) yields $\boldsymbol{\mu} = \mathbf{0}$ identically, consistent with $W_\infty(2/3) = 0 = W_2(2/3)$ and producing no contradiction.
- **Why global positivity $u_0 \ge 1$ is necessary:** For the negative periodic rational seed $u_0 = -27/65$ with $q = (1000)^\infty$, $Q(z) = \frac{1}{1 - z^4} \in \mathbb{Q}(z)$ satisfies $Q_2(2/3) = Q_\infty(2/3) = \frac{81}{65} = -3 u_0$ at both places.
- **Why $a_0 > \frac{q-1}{p-q}$ is sharp for floor orbits:** When $a_0 \le \frac{q-1}{p-q}$, $a_n \equiv a_0$ is constant and $V_r(q/p) = V_\infty(q/p) = p a_0$.

---

## 5. Cross-Reference Table (`non_automaticity_proof.md` $\leftrightarrow$ `antihydra_non_automatic.lean`)

| Monograph Result | Lean 4 Identifier (`Antihydra.NonAutomaticity.*`) | Verification Status |
|---|---|---|
| Lemma 2.1(1) Ceiling $r$-adic identity ($Q_r(q/p) = -p u_0$) | `ceil_scaledPartialSum_eq`, `ceil_radic_congruence`, `ceil_3_2_2adic_congruence`, `antihydra_2adic_congruence` | `[Formalized Unconditionally]` |
| Lemma 2.1(1) Ceiling Archimedean sign separation | `ceil_3_2_archimedean_bounds_of_odd`, `antihydra_and_g32_archimedean_bounds`, `ceil_archimedean_separation` | `[Formalized Unconditionally]` |
| Lemma 2.1(2) Floor $r$-adic identity, separation & threshold sharpness | `floor_scaledPartialSum_eq`, `floor_radic_congruence`, `floorOrbit_const_of_le_threshold`, `floorOrbit_linear_shift_lower`, `floor_archimedean_separation` | `[Formalized Unconditionally]` |
| Mod-$m$ remainder recovery ($m \ge q$) | `floorRem_eq_mod_recovery`, `ceilRem_eq_mod_recovery`, `antihydra_parity_eq_mod_recovery` | `[Formalized Unconditionally]` |
| Bugeaud–Kim repetition, prefix stammering & $C$-LR expulsion | `iterStepA_factor_collision_pow`, `antihydra_bugeaud_kim_repetition_bound`, `antihydra_prefix_stammering_bound`, `antihydra_no_early_square`, `antihydra_no_early_cube`, `linear_recurrence_expulsion`, `antihydra_expels_canonical_lr_ratios` | `[Formalized Unconditionally]` |
| §2.3 Rank $t = 1$ rationality / periodicity expulsion | `rational_biplace_no_gap`, `ceiling_orbit_not_rational`, `floor_orbit_not_rational`, `antihydra_and_g32_not_rational` | `[Formalized Unconditionally]` |
| §2.3 Rank $t = 2$ elementary $2$-adic Mahler lifting | `exists_nonzero_int_kernel`, `rank2_2adic_pushforward`, `aux_form_2adic_lower_bound`, `rank2_mahler_2adic_irrationality`, `ceil_3_2_not_rank2_mahler`, `antihydra_and_g32_not_rank2_mahler` | `[Formalized Unconditionally]` |
| Shift / pair-coding closure & `k`-automatic $\to$ `k`-regular | `KAutomaticWitness.shift`, `KAutomaticWitness.pairMap`, `KAutomaticWitness.toKRegular`, `isKAutomatic_floorRem_of_mod`, `isKAutomatic_ceilRem_of_mod` | `[Formalized Unconditionally]` |
| Theorem 1 ($r$-adic linear-relation lifting, arbitrary rank $t$) | `RAdicMahlerLifting` (explicit `Prop`, zero axioms; allows composite $r \ge 2$, $r \mid q$ — see note below) | `[Analytic/Algebraic Proof in Monograph §3]` |
| Lemma 2.2 (Becker $k$-regular basis reduction & regular shift) | `KRegularBasisReduction` (explicit `Prop`, zero axioms; allows composite $r \ge 2$, $r \mid q$ — see note below) | `[Analytic/Algebraic Proof in Monograph §2.2]` |
| Theorem 2 (Bi-Place Value Equality for $k$-regular series) | `biplace_value_equality_of_lifting` | `[Formalized Reduction from RAdicMahlerLifting]` |
| Corollary 3(1)–(2), (4a)–(4c) (Non-$k$-regularity & non-$k$-automaticity of remainder words, all $k \ge 2$) | `ceiling_orbit_not_k_regular_of_lifting`, `floor_orbit_not_k_regular_of_lifting`, `antihydra_not_k_regular_of_lifting`, `antihydra_not_k_automatic_of_lifting`, `g32_not_k_regular_of_lifting`, `g32_not_k_automatic_of_lifting` | `[Formalized Reduction from RAdicMahlerLifting]` |
| Corollary 3(3), (4d) (Mod-$m$ non-$k$-automaticity for all $m \ge q$, $k \ge 2$; non-$k$-regularity via Allouche–Shallit 1992, Thm. 2.3) | `floor_orbit_mod_m_not_k_automatic_of_lifting`, `ceil_orbit_mod_m_not_k_automatic_of_lifting`, `antihydra_mod_m_not_k_automatic_of_lifting` | `[Formalized Reduction from RAdicMahlerLifting]` |

**Scope Alignment Notes (`non_automaticity_proof.md` $\leftrightarrow$ `antihydra_non_automatic.lean`):**
1. *Mod-$m$ non-$k$-regularity:* `antihydra_non_automatic.lean` directly formalizes `¬ IsKAutomaticSeq` for $(a_n \bmod m)_{n \ge 0}$ and $(u_n \bmod m)_{n \ge 0}$; Corollary 3(3) extends this to `¬ IsKRegularSeq` via Allouche–Shallit (1992, Theorem 2.3), which identifies finite-valued (equivalently, bounded $\mathbb{Z}$-valued) $k$-regular sequences with $k$-automatic sequences.
2. *Composite $r \ge 2$ in Lean hypotheses:* `RAdicMahlerLifting` and `KRegularBasisReduction` in `antihydra_non_automatic.lean` are stated for arbitrary integers $r \ge 2$ with $r \mid q$, which reduces immediately to Theorem 1 and Lemma 2.2 at any prime divisor $\ell \mid r$: every series $S.h_i$ has integer coefficients (hence $R_\ell \ge 1$), $r$-adic convergence implies $\ell$-adic convergence, and the integer tail congruence $r^N \mid \dots$ holds at every prime power $\ell^a \parallel r$.
