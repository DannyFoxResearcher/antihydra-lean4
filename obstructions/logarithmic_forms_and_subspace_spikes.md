# Obstructions to Archimedean / 3-Adic Linear Forms in Logarithms, Subspace & $abc$ on Concentrated Spikes

## Provenance & Attribution
- **Prior / Classical Foundations:** Effective Archimedean linear forms in logarithms (Baker–Matveev); 3-adic linear forms in logarithms (Yu; Stewart 1980); $p$-adic Roth and Subspace theorems (Ridout 1957; Evertse–Schlickewei); Mahler $Z$-numbers (Mahler 1968; Odlyzko–Wilf 1991); conditional $abc$ Conjecture.
- **Formalizations of Known Material:** Unconditional two-spike $\xi$-elimination (`Antihydra.Core.two_spike_xi_elimination`), Mahler-window spike uniqueness (`Antihydra.Core.mahler_window_spike_uniqueness`), and Cantor-gap cylinder uniqueness (`Antihydra.Core.cantor_gap_cylinder_unique`) are mechanized in `antihydra_core.lean`.
- **Original Contributions:** Exact $\ln m$ barrier calculation for both Baker–Matveev and Yu 3-adic Baker at $\alpha = 0.50$, one-for-one $\{\infty, 2, 3\}$-Subspace height cancellation $|B_d|_\infty \asymp 3^d$, single-spike $abc$ radical excess $2^{+0.085 m}$, nested-interval fake-$\xi$ vs. Cantor-gap expulsion audit, and exact global minimum spike-seed computation $u_0^{\min}(m, \lceil 0.50 m \rceil) \asymp 2^{0.50 m}$ up to $m = 40$.

---

## 1. Blocked Proof Family

By `Antihydra.Core.antihydra_iff_even_step_valuation`, halting requires an even step $n$ followed by an odd run of length $r := v_2(\mathrm{seqA}(n + 1) - 1) \ge b_n + 3$. In the concentrated single-spike regime $u_m = \mathrm{seqA}(m) - 1 = 2^r c$ ($c \ge 1$ odd, $r \ge \alpha m$ with $\alpha \in [0.50, \log_2(3/2))$, e.g. $\alpha = 0.50$), `Antihydra.Core.seqA_upper_bound` gives

$$c \;=\; \frac{u_m}{2^r} \;<\; 8 \cdot \left(\frac{3}{2}\right)^m 2^{-r} \;\le\; 8 \cdot 2^{(\log_2(3/2) - \alpha)m} \;\approx\; 8 \cdot 2^{0.08496\, m}, \qquad \ln c \;\asymp\; (\ln(3/2) - \alpha \ln 2)\, m \;\approx\; 0.05889\, m.$$

Meanwhile, eliminating $\xi = K(7)$ between two spikes ($m_2 > m_1 + r_1$, `two_spike_xi_elimination`) gives

$$0 \;<\; \left|\frac{2^K c_2}{3^{\Delta m} c_1} - 1\right| \;<\; \frac{2}{7} \left(\frac{2}{3}\right)^{m_1 + r_1}, \qquad K = (m_2 + r_2) - (m_1 + r_1),\quad \Delta m = m_2 - m_1,$$

and passing backward $d = \lceil \frac{\ln(3/2)}{\ln 3} m \rceil + 2 \approx 0.36907\, m$ steps (`iterPredA_homogeneous_pinning_and_v3_lock`) gives

$$2^{d + r} c \;=\; 3^d z \;+\; B_d(\boldsymbol{\delta}), \qquad B_d(\boldsymbol{\delta}) := \sum_{j=0}^{d-1} \delta_j 3^j 2^{d-1-j} < 3^d, \quad 0 \le z < 2^d - 1.$$

Classical Diophantine strategies attempt to rule out $u_m = 2^r c$ ($r \ge 0.50\, m$) via: (i) Archimedean Baker–Matveev on two spikes, (ii) Yu / Stewart 3-adic linear forms in logarithms on $2^{d+r} c - B_d(\boldsymbol{\delta}) = 3^d z$, (iii) Evertse–Schlickewei $\{\infty, 2, 3\}$-Subspace or Ridout's theorem, or (iv) the $abc$ Conjecture.

---

## 2. Exact Exponent Obstructions Across All Four Diophantine Engines

### 2.1 Archimedean Baker–Matveev Two-Spike $\ln m_2$ Barrier
On $\Lambda := K \ln 2 - \Delta m \ln 3 + \ln(c_2 / c_1)$, we have $-\ln|\Lambda| = (m_1 + r_1)\ln(3/2) + O(1)$, whereas Matveev's bound for 3-logarithm rational linear forms gives

$$-\ln|\Lambda| \;\le\; C_M \cdot \max(\ln c_1, \ln c_2, 1) \cdot \ln(e\, m_2).$$

- **Bounded-$c$ or Near-Maximal Spikes ($r_i \ge (\log_2(3/2) - \frac{c_0}{\ln m_2}) m_i$):** Here $\ln c_2 = O(m_2 / \ln m_2)$, so Matveev's bound yields Tijdeman-type super-exponential lacunarity $m_2 \ge \exp(\delta m_1)$.
- **Fixed $\alpha = 0.50$ ($\ln c_2 \asymp 0.05889\, m_2$):** The right-hand side grows as $\Theta(m_2 \ln m_2) \gg m_1$, failing by $\ln m_2$ to forbid even adjacent spikes $m_2 \asymp m_1$. Moreover, a **single** isolated spike $r > 0.50\, m$ already suffices to halt from $b_m \approx 0.50\, m$, which no two-spike repulsion theorem can exclude on its own. (Assuming the $abc$ Conjecture on $2^K c_2 - 3^{\Delta m} c_1 = E$ removes $\ln m_2$ to give $m_2 / m_1 \ge \frac{\alpha \log_2 3}{\log_2(3/2) - \alpha} - \varepsilon \approx 9.32$ for $\alpha = 0.50$, still permitting an isolated first spike.)

### 2.2 Yu / Stewart 3-Adic Baker $\ln m$ Barrier and Dense Carry Branches
1. **Pinned Single-Term Branch ($2^{r+1} c \equiv 1 \pmod{3^d}$):** Even when forward pinning at $M_0 = \lceil \frac{26}{179} m \rceil \approx 0.1453\, m$ (`mahler_window_spike_uniqueness`) restricts $c$ to a single odd integer in the Mahler window with $\ln c \asymp 0.05889\, m$, Yu's 3-adic linear-forms bound gives

   $$v_3(2^{r+1} c - 1) \;\le\; C_{\text{Yu}} (\ln 2) (\ln c) \ln m \;=\; \Theta(m \ln m) \;\gg\; d \;\approx\; 0.3691\, m$$

   (explicitly at $m = 10^6$: Yu upper bound $\approx 1.607 \times 10^8$ vs. available 3-adic valuation $d = 369{,}102$).
2. **Fixed $c = O(1)$ Across Generic Carry Branches:** Truncating $B_d(\boldsymbol{\delta})$ at the $w$-th carry index $j_w < k \le d$ yields $2^{r + j_w + 1}(c / 3^{j_1}) \equiv \widetilde{S}_w(\boldsymbol{\delta}) \pmod{3^{k - j_1}}$ with $\ln \widetilde{S}_w = (j_w - j_1)\ln 3 + O(1)$, so Yu's bound gives $k - j_1 \le C_{\text{Yu}}' \max(\ln c, j_w)\ln r$. While this eliminates bounded-transition branches ($w \lesssim \frac{\ln d}{\ln\ln r}$), typical branches of $\mathcal{A}_d$ have $j_{w+1} - j_w = O(\log d) \ll j_w \ln r$.

### 2.3 Exact One-for-One Cancellation in $\{\infty, 2, 3\}$-Subspace and Single-Spike $abc$
1. **Subspace Cancellation:** Writing $x_0 - x_1 = 3^d z$ with $x_0 = 2^{d+r} c$ ($\{2\}$-unit times $c$) and $x_1 = B_d(\boldsymbol{\delta})$, the Archimedean size $|B_d(\boldsymbol{\delta})|_\infty \asymp 3^d$ cancels the 3-adic proximity $|x_0 - x_1|_3 \le 3^{-d}$ **one-for-one**, landing exactly on the trivial Dirichlet exponent $H(\mathbf{x})^{-2}$ with zero $\varepsilon$-saving.
2. **Single-Spike $abc$ Radical Excess:** On $A + B = C$ with $A = 3^d z$, $B = B_d(\boldsymbol{\delta})$, and $C = 2^{d+r} c < 8 \cdot 3^d \cdot 2^{(0.5850 - 1)m}$ (at $d \approx 0.3691\, m$, $C = 2^{d+r} c \asymp 2^d \cdot (3/2)^m = (3/2)^m 2^{0.3691 m}$), generic odd parts $B_d(\boldsymbol{\delta})$ are squarefree-rich ($\mathrm{rad}(B_d) \sim 3^{0.82 d .. 0.97 d}$), giving $\mathrm{rad}(ABC) / C \gtrsim 3^d / 2^r \asymp 2^{(0.5850 - 0.5000)m} = 2^{+0.0850 m} \gg 1$.
3. **Ridout Dichotomy vs. Fake-$\xi$ Nested Intervals & Cantor-Gap Resolution:**
   - If $\xi = K(7)$ were algebraic, Ridout's Theorem (1957) applied to $|\xi - \frac{2^{m+r} c}{3^m}|_\infty |2^{m+r} c|_2 |3^m|_3 < 3^{-(2m + r)}$ would immediately imply $v_2(u_m) = o(m)$.
   - Without enforcing the Cantor gap, Cantor nested intervals construct $2^{\aleph_0}$ transcendental reals $\xi_{\text{fake}} \in (7.86416, 7.86420)$ matching Antihydra up to any $M_0$ while hitting infinitely many spikes $0 < \xi_{\text{fake}} - \frac{2^{m_i + r_i} c_i}{3^{m_i}} < (2/3)^{m_i + r_i}$ ($r_i = \lfloor 0.55\, m_i \rfloor$), refuting any digit-blind Roth/Subspace proof.
   - Enforcing the global Cantor gap (`Antihydra.Core.cantor_gap_cylinder_unique`) expels every $\xi_{\text{fake}} \ne K(7)$ from $[7, 8)$ (`j_expel = 10, 16, 22, 25` for $M_0 = 10, 14, 18, 24$), reducing the problem to integer $Z$-number seeds $u_0 \in \mathbb{N}^+$.

---

## 3. Exact Minimal Cantor-Gap Spike Seeds $u_0^{\min}(m, \lceil 0.50\, m \rceil)$ ($m = 8..40$)

Computing the exact global minimum $u_0^{\min}(m, r) := \min\{u_0 \ge 1 : 2^r \mid u_m(u_0)\}$ ($r = \lceil 0.50\, m \rceil$) via monotone backward `predA` scanning ($m \le 34$) and 2-adic Meet-in-the-Middle ($m = 36, 38, 40$) demonstrates that genuine Cantor-gap spike orbits exist in $\mathbb{N}^+$ with universal extreme-value scaling $u_0^{\min}(m, \alpha) \asymp 2^{\alpha m}$ ($u_0^{\min} / 2^r \sim \mathrm{Exp}(1)$):

| Step $m$ | Spike $r = \lceil 0.50 m \rceil$ | Exact Global Minimum $u_0^{\min}(m, r)$ | Ratio $u_0^{\min} / 2^r$ | $\log_2 u_0^{\min}(m, r)$ | Exponent $\frac{\log_2 u_0^{\min}}{m}$ |
|---:|---:|---:|---:|---:|---:|
| $8$ | $4$ | $23$ | $1.438$ | $4.524$ | $0.5654$ |
| $12$ | $6$ | $20$ | $0.313$ | $4.322$ | $0.3602$ |
| $16$ | $8$ | $283$ | $1.105$ | $8.145$ | $0.5090$ |
| $20$ | $10$ | $1{,}093$ | $1.067$ | $10.094$ | $0.5047$ |
| $24$ | $12$ | $10{,}792$ | $2.635$ | $13.398$ | $0.5582$ |
| $28$ | $14$ | $38{,}901$ | $2.374$ | $15.248$ | $0.5446$ |
| $32$ | $16$ | $535{,}061$ | $8.164$ | $19.029$ | $0.5947$ |
| $36$ | $18$ | $670{,}347$ | $2.557$ | $19.354$ | $0.5376$ |
| $38$ | $19$ | $297{,}932$ | $0.568$ | $18.185$ | $0.4785$ |
| $40$ | $20$ | $132{,}414$ | $0.126$ | $17.015$ | $0.4254$ |

By finite pigeonhole over $u_0 \in \{1, \dots, 7\}$, proving even the un-rated lower bound $\liminf_{m \to \infty} u_0^{\min}(m, 0.50) \ge 8$ is logically equivalent to proving that each fixed seed $u_0 \in \{1, \dots, 7\}$ hits only finitely many $0.50\, m$ spikes.

---

## 4. Scope Boundary

- **Excluded:** Unconditional Baker–Matveev, Yu 3-adic Baker, Evertse–Schlickewei $\{\infty, 2, 3\}$-Subspace, and 3-term $abc$ proofs in the critical band $\alpha \in [0.50, \log_2(3/2))$.
- **Surviving Regimes:** Unconditional exclusion for $\alpha \ge \log_2(3/2) \approx 0.5850$ (`Antihydra.Core.v2_seqA_pred_cf306_bound`), Tijdeman super-exponential lacunarity for near-maximal spikes $r \ge (\log_2(3/2) - c_0 / \ln m)m$, and conditional 2-spike $abc$ lacunarity $m_2 \ge 9.32\, m_1$ at $\alpha = 0.50$.
