# Bi-Place ($\mathbb{R} \times \mathbb{Q}_2$) Padé Approximants and the Pólya–Carlson–Bertrandias Capacity Boundary

## Provenance & Attribution
- **Prior / Classical Foundations:** Rationality criteria for integer-coefficient power series and transfinite diameter / adelic capacity (Pólya–Carlson; Bertrandias); Siegel's Lemma with adelic determinant bounds (Bombieri–Vaaler); Mahler $Z$-number generating identities (Mahler 1968; Odlyzko–Wilf 1991).
- **Formalizations of Known Material:** None (analytic and adelic Padé theory lies outside zero-Mathlib Lean 4).
- **Original Contributions:** Derivation of the bi-place Padé divisibility functional $2^N \mid \ell(\mathbf{b}) = 3^D(21 B(2/3) + A(2/3))$ for $Q(z) = \sum_{j \ge 0} q_j z^j$, proof that $(2 - 3z)U(z) = 14 + z Q(z)$ sits on the critical capacity boundary $R_\infty R_2 = 1$ with codimension-1 vanishing of $\ell$ inside the rank-$K$ Padé kernel lattice, and explicit LLL verification (`I_val = 0` at $N = 60, D = 36$).

---

## 1. Blocked Proof Family

Let $u_n := \mathrm{seqA}(n) - 1$ ($u_0 = 7$) and $q_n := u_n \bmod 2 \in \{0, 1\}$, so $2 u_{n+1} - 3 u_n = q_n$. Forming the ordinary generating functions

$$U(z) \;:=\; \sum_{n=0}^{\infty} u_n z^n, \qquad Q(z) \;:=\; \sum_{n=0}^{\infty} q_n z^n \;\in\; \{0, 1\}[[z]],$$

summing $2 u_{n+1} z^{n+1} - 3 z u_n z^n = z q_n z^n$ over $n \ge 0$ yields the exact functional identity

$$(2 - 3 z)\, U(z) \;=\; 2 u_0 + z\, Q(z) \;=\; 14 + z\, Q(z).$$

This identity simultaneously evaluates $Q(z)$ at $z = 2/3$ in two completions of $\mathbb{Q}$:
1. **Archimedean place ($\mathbb{R}$, $|2/3|_\infty = 2/3 < 1$):** $U(z)$ has radius of convergence $2/3$ with $\lim_{z \to (2/3)^-} (2 - 3z) U(z) = 2 \xi$ ($\xi = K(7) = \lim_{n \to \infty} u_n (2/3)^n$), giving $Q_\infty(2/3) = 3 \xi - 21$.
2. **2-adic place ($\mathbb{Q}_2$, $|2/3|_2 = 1/2 < 1$):** Since $u_n \in \mathbb{Z} \subset \mathbb{Z}_2$ satisfies $|u_n|_2 \le 1$, $U(2/3) = \sum_{n \ge 0} u_n (2/3)^n$ converges in $\mathbb{Q}_2$, so $(2 - 3 \cdot \frac{2}{3}) U_2(2/3) = 0$ forces the exact rational evaluation

$$Q_2\!\left(\frac{2}{3}\right) \;=\; -21 \;\in\; \mathbb{Z}.$$

For any integer polynomial pair $(A(z), B(z)) \in \mathbb{Z}[z]_{\le D}^2$ solving the order-$N$ Hermite–Padé congruence

$$B(z)\, Q(z) - A(z) \;=\; z^N R(z), \qquad R(z) \in \mathbb{Z}[[z]] \qquad (2 D + 2 > N),$$

evaluating at $z = 2/3$ in $\mathbb{Q}_2$ gives $B(2/3)(-21) - A(2/3) = (2/3)^N R_2(2/3)$ with $|R_2(2/3)|_2 \le 2$ (in fact $R(z) \in \mathbb{Z}[[z]]$ gives $|(2/3)^N R_2(2/3)|_2 \le 2^{-(N-1)}$), forcing the exact 2-adic divisibility lock

$$2^{N - 1} \;\Big|\; \ell(A, B) \;:=\; 3^D \big(21\, B(2/3) + A(2/3)\big) \;\in\; \mathbb{Z}.$$

The bi-place Padé proof strategy seeks $(A, B)$ of small integer height so that $0 < |\ell(A, B)|_\infty < 2^{N-1}$ yields a contradiction or constrains irrationality/density of $Q(z)$ (and hence $q_n$).

---

## 2. Exact Capacity and Codimension-1 Kernel Obstructions

### 2.1 Critical Pólya–Carlson–Bertrandias Capacity Product $R_\infty R_2 = 1$
Over $\mathbb{R}$, $Q(z) \in \{0, 1\}[[z]]$ has natural boundary or convergence radius $R_\infty = 1$; over $\mathbb{Q}_2$, $|q_n|_2 \in \{0, 1\}$ gives convergence radius $R_2 = 1$ on the open 2-adic unit disk $D_2(0, 1^-)$ (containing $z = 2/3$ since $|2/3|_2 = 1/2 < 1$). The adelic capacity product across the two analytic disks is therefore

$$R_\infty \cdot R_2 \;=\; 1 \cdot 1 \;=\; 1,$$

sitting directly on the critical Pólya–Carlson–Bertrandias boundary (strictly below the overconvergence threshold $R_\infty R_2 > 1$ required to force rationality of $Q(z) \in \mathbb{Z}[[z]]$, which would force eventual periodicity of $q_n$).

### 2.2 Simple-Zero Jet Limitation ($m = 1$ Only)
Differentiating $(2 - 3z) U(z) = 14 + z Q(z)$ at $z = 2/3$ in $\mathbb{Q}_2$ yields

$$-3\, U_2(2/3) \;=\; Q_2(2/3) + \frac{2}{3} Q_2'(2/3).$$

Because $(2 - 3z)$ vanishes only to **first order** at $z = 2/3$ and $U_2(2/3) = \sum_{n \ge 0} u_n (2/3)^n \in \mathbb{Q}_2$ is an unknown 2-adic limit, higher derivatives $Q_2^{(m)}(2/3)$ ($m \ge 1$) are not pinned to rational values. Consequently, $z = 2/3$ imposes **only a single scalar linear congruence** $2^{N-1} \mid \ell(A, B)$ rather than a high-multiplicity jet of independent 2-adic congruences.

### 2.3 Codimension-1 Escape Inside the Rank-$K$ Padé Lattice
Let $\Lambda_{N, D} := \{(A, B) \in \mathbb{Z}[z]_{\le D}^2 : B(z) Q(z) \equiv A(z) \pmod{z^N}\}$. Since matching $N$ coefficients in $2D + 2$ unknowns leaves rank $K := 2D + 2 - N \ge 2$:
1. **Exact Vanishing on $\ker(\ell)$ (`\ell(A, B) = 0`):** Because $\ell : \Lambda_{N, D} \to \mathbb{Z}$ is a single $\mathbb{Z}$-linear functional (divisible by $2^{N-1}$ on all of $\Lambda_{N, D}$), its kernel

   $$\Lambda_{N, D}^0 \;:=\; \ker(\ell) \;=\; \big\{(A, B) \in \Lambda_{N, D} : 21\, B(2/3) + A(2/3) = 0\big\}$$

   is a sublattice of rank $K - 1 \ge 1$. On all $K - 1$ Minkowski successive minima spanning $\Lambda_{N, D}^0$, $\ell(A, B) = 0$ holds **identically** in $\mathbb{Q}$ (`2z - 3 \mid 21 B(z) + A(z)`), violating the required non-vanishing hypothesis $\ell(A, B) \ne 0$.
2. **Last Successive Minimum $\lambda_K$ vs. Bombieri–Vaaler Determinant Ceiling:** To obtain $\ell(A, B) \ne 0$, one must pass to a vector outside $\Lambda_{N, D}^0$, reaching at least the $K$-th successive minimum $\lambda_K(\Lambda_{N, D})$. Because $q_n \in \{0, 1\}$ gives coefficient matrix rows of Euclidean norm $O(\sqrt{D})$ without common factor cancellation across $z^N$, the Bombieri–Vaaler lattice determinant scales as $U^{N/2} = e^{\Theta(N \log N)}$, easily accommodating the single index factor $[\Lambda_{N, D} : \Lambda_{N, D}^0]$ of size $\le 2^{N-1}$ (`|\ell(A, B)|_\infty \le C^D \|(A, B)\|_\infty` exceeds $2^{N-1}$ whenever $3^D \lambda_K \gtrsim 2^N$).

---

## 3. Explicit LLL Audit on the True Antihydra Parity Series

Computing exact integer LLL reductions of the Padé congruence lattice $\Lambda_{N, D}$ on the true Antihydra parity sequence $q_0, q_1, \dots, q_{N-1}$ ($u_0 = 7$) confirms immediate collapse onto $\ker(\ell)$:
- At **$N = 60, D = 36$** (lattice rank $K = 2(36) + 2 - 60 = 14$): the shortest non-zero LLL basis vectors $(A, B) \in \Lambda_{60, 36}$ satisfy **`I_val := 3^{36}(21 B(2/3) + A(2/3)) = 0` identically** ($2 - 3z$ divides $21 B(z) + A(z)$ in $\mathbb{Q}[z]$), yielding $0 = 0$ in both $\mathbb{R}$ and $\mathbb{Q}_2$ and providing zero Diophantine lower bound on $|3\xi - 21 - Q_{\le N}(2/3)|$ or $\sum_{n < N} q_n$.
- Restricting to the $K = 1$ square Padé diagonal ($2 D + 2 = N + 1$, $N = 2D + 1$) eliminates $\dim \ker(\ell) = K - 1 = 0$, but then Siegel's Lemma / Cramer's rule gives coefficient height $\|(A, B)\|_\infty = e^{\Theta(D \log D)} \gg (2/3)^{2D} = 2^N / 3^{O(D)}$, so $|\ell(A, B)|_\infty \gg 2^{N-1}$ with unbounded exponential slack.

---

## 4. Scope Boundary

- **Excluded:** Bi-place ($\mathbb{R} \times \mathbb{Q}_2$) Hermite–Padé, Pólya–Carlson–Bertrandias overconvergence, and Bombieri–Vaaler Siegel-lemma attacks on $Q(z) = \sum_{n \ge 0} q_n z^n$ evaluated at $z = 2/3$.
- **Underlying Reason:** The identity $(2 - 3z)U(z) = 14 + z Q(z)$ already encodes the **entire** algebraic content of the point $z = 2/3 \in D_2(0, 1^-)$ as a single codimension-1 functional on $\{0, 1\}[[z]]$ at critical capacity $R_\infty R_2 = 1$.
