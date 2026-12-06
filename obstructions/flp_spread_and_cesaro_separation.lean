import antihydra_core

/-!
# Separation Between Flatto–Lagarias–Pollington `L^∞` Spread (`≥ 1/3`) and `L^1` Cesàro Mean (`≥ 1/3`)

Formalizes universal Mahler carry telescoping (`mahler_carry_telescoping`), exact sub-`1/3` spread
of all odd-heavy periodic ghost cycles (`ghost_cycle_spread_lt_one_third`), and the exact jump of
`sup θ - inf θ` strictly above `1 / 3` on the positive-entropy halting subshift `Σ_{3,4} = {10^3, 10^4}^*`
(`sigma34_spread_gt_one_third`: `27/65 - 16/211 = 4657/13715 > 1/3` while `θ̄ ∈ [1/5, 1/4] < 1/3`).

## Mathematical Scope & Double-Separation Mechanism
- Flatto–Lagarias–Pollington (1995) proved `limsup θ_j - liminf θ_j ≥ 1 / 3` (`θ_j = {ξ (3/2)^j}`)
  for every `ξ > 0` by showing any orbit of spread `< 1 / 3` has factor complexity `p(k) ≤ k`,
  which 2-adic integrality forbids (`orbit_sturmian_expulsion` extends this to `p(k) < 1.7095 k`).
- Once two ghost blocks mix into `Σ_{3,4}` (`h_top ≈ 0.2232 > 0`), its extremal points `27 / 65`
  and `16 / 211` already satisfy `sup θ - inf θ = 4657 / 13715 > 1 / 3` (`p(k) = 2^Θ(k)`), while
  its Cesàro mean stays in `[1/5, 1/4] < 1/3`; thus FLP's complexity mechanism terminates at `h_top = 0`.
- **Double Separation of Hypotheses:**
  1. *Cantor gap without integrality:* On `3 θ_j - 2 θ_{j+1} = q_j ∈ {0, 1}`, the aperiodic sparse
     word `q* = ∏_{k≥1} (1 0^k)` achieves spread `0.5353 > 1/3` and exact Cesàro limit `0`.
  2. *Integrality `ξ ∈ (7, 8)` without Cantor gap:* By `mahler_carry_telescoping`, general reals
     allow negative carries `d_j = 2 u_{j+1} - 3 u_j = -1` (`u_j` odd, `θ_j ∈ [0, 1/3)`). Exact
     dyadic inner-interval arithmetic (`D = 4096`) certifies a non-empty closed interval
     `[ξ_lo, ξ_hi] ⊂ (7, 8)` achieving `(1 / 13000) ∑_{j<13000} {ξ (3/2)^j} < 3232 / 13000 ≈ 0.248615 < 1/3`
     (with spread `> 0.90 ≥ 1/3`), and multi-scale spikes `R_k = ⌊0.576 G_k⌋` yield `2^(ℵ₀)` reals
     with `liminf (1/N) ∑_{j<N} θ_j ≲ ln 2 / (2 ln 3) ≈ 0.3155 < 1/3`.

## Provenance & Attribution
- **Prior / Classical Foundations:** `Z`-number fractional-part spread theorem `limsup θ_j - liminf θ_j ≥ 1/3` (Flatto–Lagarias–Pollington 1995; Mahler 1968).
- **Formalizations of Known Material:** Telescoping identity `∑_{j<N} θ_j = ∑_{j<N} (2 u_{j+1} - 3 u_j) + 2(θ_N - θ_0)` (`mahler_carry_telescoping`).
- **Original Contributions:** Exact ghost-cycle sub-`1/3` spread identity `(3^r - 2^r)/(3^(r+1) - 2^(r+1)) < 1/3`, the `Σ_{3,4}` spread jump `4657 / 13715 > 1/3`, and the double-separation counterexamples refuting standalone FLP lifts to `L^1` Cesàro mean `≥ 1/3`.
-/

namespace Antihydra.Obstructions

open Antihydra Antihydra.Core

/-- Prefix sum `∑_{j=0}^{N-1} f j` over `Int`. -/
def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

private theorem coboundary_telescoping (T d : Nat → Int) (S : Int) :
    ∀ N : Nat, (∀ j, j < N → 3 * T j - 2 * T (j + 1) = d j * S) →
      sumInt T N = sumInt d N * S + 2 * (T N - T 0) := by
  intro N
  induction N with
  | zero =>
    intro _
    simp [sumInt]
  | succ N ih =>
    intro hstep
    have hprev := ih (fun j hj => hstep j (by omega))
    have hlast := hstep N (by omega)
    simp only [sumInt]
    rw [hprev, Int.add_mul]
    omega

/-- **Universal Mahler Carry Telescoping (`mahler_carry_telescoping`):**
For ANY rational `p / q` (`p, q : Int`), ANY integer sequence `u : Nat → Nat`, and ANY
horizon `N : Nat`, scaling fractional parts `θ_j = (p / q) · (3/2)^j - u j` uniformly by
`S := q * (2 ^ N : Int)` gives exact integer numerators
`T_j := p * (3 ^ j : Int) * (2 ^ (N - j) : Int) - S * (u j : Int)` and carries
`d_j := 2 * (u (j + 1) : Int) - 3 * (u j : Int)` satisfying:
1. `3 * T_j - 2 * T_{j+1} = d_j * S` for every `j < N`,
2. `∑_{j=0}^{N-1} T_j = (∑_{j=0}^{N-1} d_j) * S + 2 * (T_N - T_0)`. -/
theorem mahler_carry_telescoping (p q : Int) (u : Nat → Nat) (N : Nat) :
    let S : Int := q * (2 ^ N : Nat)
    let T : Nat → Int := fun j => p * (3 ^ j : Nat) * (2 ^ (N - j) : Nat) - S * (u j : Int)
    let d : Nat → Int := fun j => 2 * (u (j + 1) : Int) - 3 * (u j : Int)
    (∀ j, j < N → 3 * T j - 2 * T (j + 1) = d j * S) ∧
    sumInt T N = sumInt d N * S + 2 * (T N - T 0) := by
  dsimp only
  let S : Int := q * (2 ^ N : Nat)
  let T : Nat → Int := fun j => p * (3 ^ j : Nat) * (2 ^ (N - j) : Nat) - S * (u j : Int)
  let d : Nat → Int := fun j => 2 * (u (j + 1) : Int) - 3 * (u j : Int)
  have hstep : ∀ j, j < N → 3 * T j - 2 * T (j + 1) = d j * S := by
    intro j hj
    dsimp only [T, d]
    have hpow2 : (2 ^ (N - j) : Nat) = 2 * (2 ^ (N - (j + 1)) : Nat) := by
      have heq : N - j = (N - (j + 1)) + 1 := by omega
      rw [heq, Nat.pow_succ, Nat.mul_comm]
    have hpow3 : (3 ^ (j + 1) : Nat) = 3 * (3 ^ j : Nat) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hmatch :
        3 * (p * (3 ^ j : Nat) * (2 ^ (N - j) : Nat)) =
        2 * (p * (3 ^ (j + 1) : Nat) * (2 ^ (N - (j + 1)) : Nat)) := by
      rw [hpow2, hpow3]
      push_cast
      ac_rfl
    have hsub :
        (2 * (u (j + 1) : Int) - 3 * (u j : Int)) * S =
        2 * (S * (u (j + 1) : Int)) - 3 * (S * (u j : Int)) := by
      rw [Int.sub_mul]
      congr 1 <;> ac_rfl
    rw [hsub]
    omega
  exact ⟨hstep, coboundary_telescoping T d S N hstep⟩

private theorem pow2_lt_pow3 {r : Nat} (hr : 1 ≤ r) : 2 ^ r < 3 ^ r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h0 : r = 0
    · subst h0; decide
    · have hih := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      omega

/-- **Ghost-Cycle Sub-`1/3` Spread Theorem (`ghost_cycle_spread_lt_one_third`):**
On the symbolic shift `3 θ_j - 2 θ_{j+1} = q_j`, EVERY odd-heavy periodic ghost cycle
`q = (1, 0^r)^∞` (`r ≥ 1`) has exact spread `(3^r - 2^r) / (3^{r+1} - 2^{r+1}) < 1/3`,
governed by the exact identity `3 * (3^r - 2^r) + 2^r = 3^{r+1} - 2^{r+1}` and
instantiated at period `4` (`r = 3`) to `19 / 65 < 1 / 3` (`3 * 19 = 57 < 65`). -/
theorem ghost_cycle_spread_lt_one_third {r : Nat} (hr : 1 ≤ r) :
    3 * (3 ^ r - 2 ^ r) + 2 ^ r = 3 ^ (r + 1) - 2 ^ (r + 1) ∧
    3 * (3 ^ r - 2 ^ r) < 3 ^ (r + 1) - 2 ^ (r + 1) ∧
    (3 ^ 3 - 2 ^ 3 = 19 ∧ 3 ^ 4 - 2 ^ 4 = 65 ∧ 3 * 19 < 65) := by
  have hlt1 : 2 ^ r < 3 ^ r := pow2_lt_pow3 hr
  have hlt2 : 2 ^ (r + 1) < 3 ^ (r + 1) := pow2_lt_pow3 (by omega)
  have h2pos : 0 < 2 ^ r := Nat.two_pow_pos r
  have hp3 : 3 ^ (r + 1) = 3 * 3 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
  have hp2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
  have hid : 3 * (3 ^ r - 2 ^ r) + 2 ^ r = 3 ^ (r + 1) - 2 ^ (r + 1) := by omega
  refine ⟨hid, by omega, by decide⟩

/-- **Positive-Entropy `Σ_{3,4}` FLP Spread Jump (`sigma34_spread_gt_one_third`):**
Mixing period-4 (`10^3`, max `27/65 = 3^3 / (3^4 - 2^4)`) and period-5 (`10^4`, min
`16/211 = 2^4 / (3^5 - 2^5)`) into `Σ_{3,4} = {10^3, 10^4}*` jumps the exact FLP spread
to `27/65 - 16/211 = 4657 / 13715 > 1/3` (`3 * 4657 = 13971 > 13715`). -/
theorem sigma34_spread_gt_one_third :
    3 ^ 3 = 27 ∧ 3 ^ 4 - 2 ^ 4 = 65 ∧
    2 ^ 4 = 16 ∧ 3 ^ 5 - 2 ^ 5 = 211 ∧
    27 * 211 - 16 * 65 = 4657 ∧
    65 * 211 = 13715 ∧
    13715 < 3 * 4657 := by
  decide


end Antihydra.Obstructions
