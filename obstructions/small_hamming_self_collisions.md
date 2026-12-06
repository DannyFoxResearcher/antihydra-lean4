# Effective Small-$t$ ($t = 1, 2$) Hamming Self-Collisions: Baker–Matveev and $abc$ Limits

## Provenance & Attribution
- **Prior / Classical Foundations:** Effective linear forms in three logarithms (Baker–Matveev); conditional 3-term $abc$ Conjecture.
- **Formalizations of Known Material:** Exact $t = 0$ factor collision (`Antihydra.Core.orbit_factor_collision_bound` in `antihydra_core.lean`).
- **Original Contributions:** Exact comparison between elementary $0$-distance sub-window splitting ($k \ge ((\log_2 3)^{t+1} - 1) n_2$) and effective Baker–Matveev bounds at the balanced mismatch index $j_1^* = \frac{\ln 2}{\ln 6} k \approx 0.3869\, k$, exact $abc$ dichotomy between $t = 1$ (full $3^{j_1}$ cancellation) and $t = 2$ (un-cancelled $3^{j_2 - j_1}$ radical), and exhaustive `1,999,000`-pair scan on `seqA` ($0 \le n_1 < n_2 < 2,000$).

---

## 1. Blocked Proof Family

While `obstructions/approximate_and_multiterm_collisions.md` shows that ineffective $\{\infty, 2, 3\}$-Subspace bounds lower the asymptotic $t$-Hamming collision threshold to $k \ge (\log_2(3/2) + \eta) n_2$ inside $h_{\text{top}} = 0$, Evertse–Schlickewei's Subspace Theorem is ineffective. This note audits whether **effective** Diophantine tools (Baker–Matveev linear forms in logarithms or the explicit 3-term $abc$ Conjecture) can make small-$t$ ($t = 1, 2$) Hamming self-collision effective below the elementary $0$-distance splitting ceiling.

Recall the reduced $(t + 2)$-term identity for two length-$k$ parity words at $n_1 < n_2$ differing at $0 \le j_1 < \dots < j_t < k$ ($\epsilon_\nu \in \{\pm 1\}$):

$$3^{j_t + 1} U \;-\; 2^{k - j_1} Q \;=\; \sum_{\nu=1}^t \epsilon_\nu\, 3^{j_t - j_\nu} 2^{j_\nu - j_1},$$

where $U = (a_{n_2} - a_{n_1}) / 2^{j_1} < 8 (3/2)^{n_2} 2^{-j_1}$ is odd and $Q = (a_{n_2 + k} - a_{n_1 + k}) / 3^{k - 1 - j_t} < 24 (3/2)^{n_2} 3^{j_t} 2^{-k}$.

---

## 2. Elementary Splitting Ceiling vs. Effective Baker–Matveev ($t = 1, 2$)

### 2.1 Elementary $0$-Distance Splitting Ceiling (Zero Transcendental Machinery)
A length-$k$ window with $t$ mismatches partitions into $t + 1$ exact $0$-mismatch sub-windows $[0, j_1), (j_1, j_2), \dots, (j_t, k)$. Applying `Antihydra.Core.orbit_factor_collision_bound` ($r < \alpha\, n_{\text{start}} + 3$, $\alpha := \log_2(3/2) \approx 0.584963$) to each sub-window inductively gives $n_2 + j_{\nu+1} < (1 + \alpha)(n_2 + j_\nu) + O(1) = (\log_2 3)(n_2 + j_\nu) + O(1)$, unconditionally ruling out **all** $t$-Hamming collisions whenever

$$k \;\ge\; \big((\log_2 3)^{t + 1} - 1\big)\, n_2 + O(1) \qquad \Big(t = 1:\; k \ge 1.51211\, n_2 + O(1);\quad t = 2:\; k \ge 2.98164\, n_2 + O(1)\Big).$$

### 2.2 Exact Baker–Matveev Minimax at $t = 1$ ($3^{j_1 + 1} U - 2^{k - j_1} Q = \pm 1$)
For $t = 1$, $\Lambda := (k - j_1)\ln 2 - (j_1 + 1)\ln 3 + \ln(Q / U)$ satisfies $-\ln|\Lambda| = (j_1 + 1)\ln 3 + \ln U + O(1) = (k - j_1)\ln 2 + \ln Q + O(1)$. Matveev's effective three-logarithm bound gives

$$-\ln|\Lambda| \;\le\; C_M \cdot \max(\ln U,\, \ln Q,\, 1) \cdot \ln(e k).$$

Comparing the two upper height lines $\ln U \le n_2 \ln(3/2) - j_1 \ln 2 + O(1)$ and $\ln Q \le n_2 \ln(3/2) + j_1 \ln 3 - k \ln 2 + O(1)$, their minimax intersection occurs at

$$j_1^* \;=\; \frac{\ln 2}{\ln 6}\, k \;\approx\; 0.386853\, k,$$

where both upper bounds equal

$$\max(\ln U,\, \ln Q) \;\le\; n_2 \ln(3/2) - \frac{(\ln 2)^2}{\ln 6}\, k + O(1) \;=\; \frac{(\ln 2)^2}{\ln 6}\, \Big(\big((\log_2 3)^2 - 1\big)\, n_2 - k\Big) + O(1) \;\approx\; 0.26825\,\big(1.51211\, n_2 - k\big) + O(1).$$

- **Consequence:** Across the entire target interval $k \in (0.5850\, n_2,\; 1.51211\, n_2)$, $\max(\ln U, \ln Q) = \Theta(1.51211\, n_2 - k)$ is linear in $n_2$. Multiplying by Matveev's $\ln(e k)$ factor only shaves an asymptotically vanishing $O(n_2 / \ln n_2)$ term off the elementary splitting bound (`k ≥ 1.51211 n_2 - c n_2 / ln n_2`), **never** lowering the constant $1.51211$ toward $0.5850$.
- At **$t = 2$**, $3^{j_2 + 1} U - 2^{k - j_1} Q = \epsilon_1 3^{j_2 - j_1} + \epsilon_2 2^{j_2 - j_1}$ is a 4-term $S$-unit equation (not a single linear form in logarithms unless $j_2 - j_1 = O(1)$), encountering the identical $\ln k$ loss below $2.98164\, n_2$.

---

## 3. Conditional 3-Term $abc$ Dichotomy ($t = 1$ vs. $t = 2$)

Assuming the explicit 3-term $abc$ Conjecture ($\max(|A|, |B|, |C|) < K_\varepsilon\, \mathrm{rad}(ABC)^{1 + \varepsilon}$):
1. **$t = 1$ ($A = 3^{j_1 + 1} U$, $B = -2^{k - j_1} Q$, $C = -\epsilon_1 = \pm 1$):** Here $\mathrm{rad}(ABC) \le 6 U Q$. Dividing $3^{j_1 + 1} U < K_\varepsilon (6 U Q)^{1 + \varepsilon}$ by $U$ and substituting $Q < 24(3/2)^{n_2} 3^{j_1} 2^{-k}$ cancels $3^{j_1}$ on both sides:

   $$3^{j_1 + 1} \;<\; K_\varepsilon' U^\varepsilon Q^{1 + \varepsilon} \;<\; K_\varepsilon'' (3/2)^{n_2} 3^{j_1} 2^{-k} (U Q)^\varepsilon \;\Longrightarrow\; k \;\le\; \big(\log_2(3/2) + O(\varepsilon)\big)\, n_2 + C_\varepsilon.$$

   Thus explicit 3-term $abc$ makes $t = 1$ effective down to $0.5850\, n_2$ (still restricted to $h_{\text{top}} = 0$).
2. **$t = 2$ ($A = 3^{j_2 + 1} U$, $B = -2^{k - j_1} Q$, $C = -(\epsilon_1 3^{j_2 - j_1} + \epsilon_2 2^{j_2 - j_1})$):** Because $\gcd(2, 3) = 1$, $|C| \asymp 3^{j_2 - j_1}$ is coprime to $6$ and contributes $\mathrm{rad}(C) \asymp 3^{j_2 - j_1}$ in general, leaving $3^{j_2 - j_1}$ **un-cancelled**:

   $$2^k \;<\; K_\varepsilon'' (3/2)^{n_2} \cdot 3^{j_2 - j_1} \cdot (U Q |C|)^\varepsilon \;\Longrightarrow\; k \;\le\; \log_2(3/2)\, n_2 + (\log_2 3)(j_2 - j_1) + O(\varepsilon n_2),$$

   which fails whenever $j_2 - j_1 \ge 0.3691(k - 0.5850\, n_2)$.

---

## 4. Exhaustive `1,999,000`-Pair Empirical Scan (`seqA`, $0 \le n_1 < n_2 < 2{,}000$)

Scanning all $\binom{2000}{2} = 1{,}999{,}000$ index pairs on the true Antihydra orbit shows purely logarithmic $O(\log n_2)$ birthday-paradox matches far below $0.5850\, n_2$:

| Mismatch Count $t$ | Longest Match $(n_1, n_2),\, k$ | Mismatch Positions | Ratio $k / n_2$ at Longest | Max Ratio $k / n_2$ ($n_2 \ge 20$) |
|---:|---|---|---:|---|
| $t = 0$ | $(53,\, 1{,}960),\; k = 22$ | `()` | $0.0112$ | $0.3000$ at $(18, 20),\; k = 6$ |
| $t = 1$ | $(50,\, 1{,}957),\; k = 25$ | `(2,)` | $0.0128$ | $0.4286$ at $(6, 21),\; k = 9,\; j_1 = 5$ |
| $t = 2$ | $(47,\, 1{,}954),\; k = 28$ | `(2, 5)` | $0.0143$ | $0.5000$ at $(5, 20),\; k = 10,\; (0, 6)$ |

---

## 5. Scope Boundary

- **Excluded:** Unconditional effective improvement of small-$t$ Hamming self-collision below $((\log_2 3)^{t+1} - 1) n_2 - O(n_2 / \ln n_2)$ via Baker–Matveev, and conditional 3-term $abc$ improvement for separated $t = 2$ mismatches.
