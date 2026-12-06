# Obstruction to Local `(v₂, v₃)` Linear Valuation Lyapunov Potentials

## Provenance & Attribution
- **Prior / Classical Foundations:** Antihydra arithmetic map `stepA` and compressed Syracuse map `syracuseEven` (BBChallenge / `mxdys`); classical Farkas duality for linear inequality systems over $\mathbb{R}^d$.
- **Formalizations of Known Material:** Exact 2-adic and 3-adic valuation duality on Syracuse run endpoints (`Antihydra.Core.v2_v3_run_duality` and `Antihydra.Core.antihydra_of_syracuse_lyapunov` in `antihydra_core.lean`).
- **Original Contributions:** Exhaustive falsification over $[-3, 3]^5$ (`0 / 16,807` vectors surviving across the first `21` Syracuse jumps, and `0 / 16,807` across `2,023` jumps for $n < 4,000$), algebraic reduction of the 5-feature valuation ansatz to 3 active coordinates via `seqA n % 3 ≠ 2`, and an explicit 4-jump Farkas dual certificate refuting all real weight vectors $(c_1, c_2, c_3, c_4, c_5) \in \mathbb{R}^5$.

---

## 1. Blocked Proof Family

By `Antihydra.Core.antihydra_of_syracuse_lyapunov`, `AntihydraConjecture` would follow from any bounded integer-valued potential $\Phi : \mathbb{N} \to \mathbb{Z}$ satisfying the amortized jump inequality

$$2 - r_j + \Phi(a_{e_{j+1}}) - \Phi(a_{e_j}) \;\ge\; 0 \qquad (r_j := v_2(a_{e_j + 1} - 1))$$

along all even-step Syracuse indices $e_j := \mathrm{evenStepIdx}(j)$ ($e_{j+1} = e_j + 1 + r_j$, $a_{e_j} = \mathrm{seqA}(e_j)$ even). Because periodic potentials $\Phi(a + M) = \Phi(a)$ are unconditionally obstructed by `obstructions/periodic_lyapunov_potentials.lean`, the natural non-periodic local candidate is the 5-parameter linear multi-place valuation family

$$\Phi_{\mathbf{c}}(a) \;:=\; c_1 v_2(a) + c_2 v_3(a) + c_3 v_3(a - 1) + c_4 v_2(a + 1) + c_5 v_3(a + 1), \qquad \mathbf{c} = (c_1, c_2, c_3, c_4, c_5) \in \mathbb{R}^5.$$

---

## 2. Exact Coordinate Collapse and 4-Jump Farkas Impossibility Proof Over $\mathbb{R}^5$

### 2.1 Degeneracy of the $+1$-Shifted Coordinates ($c_4, c_5$) for $j \ge 1$
1. At every Syracuse index $j \ge 0$, $a_{e_j}$ is even, so $a_{e_j} + 1$ is odd and $v_2(a_{e_j} + 1) = 0$ identically ($\Delta v_2(a + 1) = 0$ on every jump).
2. By `Antihydra.Core.seqA_succ_ne_two_mod_three`, every iterate $a_n = \mathrm{seqA}(n)$ with $n \ge 1$ satisfies $a_n \bmod 3 \in \{0, 1\}$, whence $(a_n + 1) \bmod 3 \in \{1, 2\} \ne 0$ and $v_3(a_n + 1) = 0$. Therefore $\Delta v_3(a + 1) = 0$ identically for every Syracuse jump $j \ge 1$.

Restricting to $j \ge 1$ reduces $\Phi_{\mathbf{c}}(a_{e_{j+1}}) - \Phi_{\mathbf{c}}(a_{e_j})$ to the 3-dimensional increment $\Delta \mathbf{f}_j \cdot (c_1, c_2, c_3)$ where $\mathbf{f}(a) := \big(v_2(a),\, v_3(a),\, v_3(a - 1)\big)$ (note also $v_3(a_{e_{j+1}} - 1) = r_j$ whenever $r_j \ge 1$ by `Antihydra.Core.v2_v3_run_duality`, while $v_3(a_{e_{j+1}}) = 0$ whenever $r_j \ge 1$ since $a_{e_j + r_j}$ is odd).

### 2.2 Theorem (Unconditional Farkas Refutation Across All $\mathbf{c} \in \mathbb{R}^5$)
No real vector $\mathbf{c} = (c_1, c_2, c_3, c_4, c_5) \in \mathbb{R}^5$ satisfies $2 - r_j + \Phi_{\mathbf{c}}(a_{e_{j+1}}) - \Phi_{\mathbf{c}}(a_{e_j}) \ge 0$ simultaneously at Syracuse jumps $j \in \{1, 7, 21, 58\}$ ($n \le 123$).

**Proof.** Direct evaluation of `seqA` at the four Syracuse jumps $j \in \{1, 7, 21, 58\}$ yields:

| Jump $j$ | Step Span $e_j \to e_{j+1}$ | Odd Run $r_j$ | Drift $2 - r_j$ | $\mathbf{f}(a_{e_j})$ | $\mathbf{f}(a_{e_{j+1}})$ | Increment $\Delta \mathbf{f}_j = (\Delta v_2(a), \Delta v_3(a), \Delta v_3(a-1))$ | Dual Weight $\lambda_j > 0$ |
|---:|---|---:|---:|---|---|---|---:|
| $1$ | $1 \to 2$ | $0$ | $+2$ | $(2, 1, 0)$ | $(1, 2, 0)$ | $(-1,\; +1,\; 0)$ | $6$ |
| $7$ | $10 \to 14$ | $3$ | $-1$ | $(1, 0, 1)$ | $(3, 0, 3)$ | $(+2,\; 0,\; +2)$ | $5$ |
| $21$ | $46 \to 47$ | $0$ | $+2$ | $(7, 0, 5)$ | $(6, 1, 0)$ | $(-1,\; +1,\; -5)$ | $14$ |
| $58$ | $116 \to 123$ | $6$ | $-4$ | $(1, 2, 0)$ | $(2, 0, 6)$ | $(+1,\; -2,\; +6)$ | $10$ |

Taking the positive linear combination with weights $(\lambda_1, \lambda_7, \lambda_{21}, \lambda_{58}) = (6, 5, 14, 10)$ annihilates all five valuation coordinates identically:

$$6(-1, 1, 0, 0, 0) + 5(2, 0, 2, 0, 0) + 14(-1, 1, -5, 0, 0) + 10(1, -2, 6, 0, 0) \;=\; (0, 0, 0, 0, 0),$$

whereas the weighted drift sum is strictly negative:

$$6(+2) + 5(-1) + 14(+2) + 10(-4) \;=\; 12 - 5 + 28 - 40 \;=\; -5 \;<\; 0.$$

For any $\mathbf{c} \in \mathbb{R}^5$, $\sum_{j \in \{1, 7, 21, 58\}} \lambda_j \big(2 - r_j + \Phi_{\mathbf{c}}(a_{e_{j+1}}) - \Phi_{\mathbf{c}}(a_{e_j})\big) = -5 < 0$, so at least one of the four jumps violates $2 - r_j + \Delta \Phi_{\mathbf{c}} \ge 0$. $\square$

---

## 3. Bounded-Grid Elimination Trajectory and High-Spike Audit ($n < 4,000$)

1. **Bounded-Weight Grid $[-3, 3]^5$ (`16,807` Integer Tuples):**
   Even before step $n = 123$, restricting $c_i \in \{-3, -2, -1, 0, 1, 2, 3\}$ eliminates all `16,807` parameter vectors by jump $j = 20$ ($n = 46$):
   - After $j = 0$ ($0 \to 1$, $r_0 = 0$): `11,368` remain;
   - After $j = 2$ ($2 \to 4$, $r_2 = 1$): `4,221` remain;
   - After $j = 7$ ($10 \to 14$, $r_7 = 3$): `742` remain;
   - After $j = 8$ ($14 \to 15$, $r_8 = 0$, $\Delta \mathbf{f}_8 = (-1, 1, -3)$): `147` remain;
   - After $j = 19$ ($34 \to 40$, $r_{19} = 5$, $\Delta \mathbf{f}_{19} = (0, -2, 5)$): `35` remain;
   - After $j = 20$ ($40 \to 46$, $r_{20} = 5$, $\Delta \mathbf{f}_{20} = (6, 0, 0)$): **`0 / 16,807` remain** (`0` across all `2,023` Syracuse jumps for $n < 4,000$).
2. **Unbounded Logarithmic Spikes Force Infinite Potential Range:**
   Across $n < 4,000$ (`2,023` Syracuse jumps), $r_j$ already reaches $r_{571} = 9$ ($n = 1132 \to 1142$, $\Delta \mathbf{f} = (0, 0, 7)$, $2 - r = -7$) and $r_{1496} = 11$ ($n = 2926 \to 2938$, $\Delta \mathbf{f} = (2, 0, 10)$, $2 - r = -9$). Moreover, `Antihydra.Core.antihydra_of_syracuse_lyapunov` requires $\Phi(a_{e_j}) \in [\mathrm{lo}, \mathrm{hi}]$ to remain uniformly bounded along the orbit, whereas compensating $r_j$ via $c_3 v_3(a - 1) = c_3 r_j$ ($c_3 \ge 1$) fails immediately on the subsequent $r_{j+1} = 0$ even step where $v_3(a - 1)$ resets from $r_j$ to $0$ ($\Delta v_3(a - 1) = -r_j$, e.g., $j = 21$ and $j = 1497$).

---

## 4. Scope Boundary

- **Excluded:** All linear combinations $\Phi_{\mathbf{c}}(a) = c_1 v_2(a) + c_2 v_3(a) + c_3 v_3(a - 1) + c_4 v_2(a + 1) + c_5 v_3(a + 1)$ over $\mathbf{c} \in \mathbb{R}^5$ as one-step Syracuse Lyapunov potentials.
- **Not Excluded:** Non-local potentials that explicitly incorporate the cumulative counter $b_n$, such as the exact carry-valuation potential $\Psi(n) = b_n - v_2(a_n - 1)$ (`Antihydra.Core.carryPotential`), which eliminates odd-run fluctuations identically (`antihydra_iff_carryPotential_nonneg`) at the cost of remaining unbounded rather than uniformly confined to $[\mathrm{lo}, \mathrm{hi}]$.
