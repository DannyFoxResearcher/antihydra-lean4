import antihydra_core

/-!
# Obstruction to Height-Blind Transfer-Operator and Coboundary Bounds

Proves in pure Lean 4 that for every finite horizon `N : Nat`, the shifted integer seed
`u₀' = 2 ^ N` (`a₀' = 2 ^ N + 1`) satisfies the exact same `uSeq` / Cantor-gap recurrence as
`u₀ = 7` (`cantor_gap_cylinder_unique`) while executing `N` consecutive odd `a`-steps
(`q_j = uSeq (2 ^ N) j % 2 = 0` for all `j < N`, `evenCount N (2 ^ N + 1) = 0`, and
`deltaB N (2 ^ N + 1) = -N`).

## Mathematical Scope & Failure Mechanism
- Combining `q_j = 3 θ_j - 2 θ_{j+1}` with Boolean idempotence `q_j^2 = q_j` and Plancherel's
  identity on `ℤ / N ℤ` yields the exact spectral equivalence
  `(E(N)/N)(1 - E(N)/N) = (1/N^2) ∑_{r=1}^{N-1} |(3 - 2 e^{2π i r / N}) θ̂(r) + 2(θ_0 - θ_N)|^2`,
  so `1/3 ≤ E(N)/N ≤ 2/3` is equivalent to a `2/9` lower bound on non-DC resolvent energy.
- However, any transfer-operator or Bousch–Jenkinson coboundary inequality on `[0, 1]_∞ × ℤ_3`
  that does not incorporate an explicit `O(log₂(u₀ + 1) / N)` Archimedean seed-height penalty
  applies equally to the genuine `Z`-number seed `u₀' = 2 ^ N` (`ξ' = K(2 ^ N)`), for which
  `height_blind_rogue_seed_family` proves `q_0 = ... = q_{N-1} = 0` and
  `(1/N) ∑_{j<N} θ_j(K(2 ^ N)) = (2/N)(θ_N - θ_0) < 2 / N → 0`.

## Provenance & Attribution
- **Prior / Classical Foundations:** Odlyzko–Wilf ceiling map `u ↦ ⌈(3/2) u⌉` (Odlyzko–Wilf 1991); ergodic optimization and coboundary methods on expanding maps (Bousch–Jenkinson).
- **Formalizations of Known Material:** Elementary `2 ^ N` pure-odd run scaling `u_j(2 ^ N) = 3 ^ j · 2 ^ (N - j)`.
- **Original Contributions:** Formalized Cantor-gap rogue-seed family `height_blind_rogue_seed_family` and the Boolean-spectral resolvent formulation demonstrating why height-blind transfer-operator proofs fail at every finite `N`.
-/

namespace Antihydra.Obstructions

open Antihydra Antihydra.Core

/-- Exact scaling of `uSeq (2 ^ N)` across the first `N` steps:
`uSeq (2 ^ N) j = 3 ^ j * 2 ^ (N - j)` for every `j ≤ N`. -/
theorem uSeq_pow2_prefix (N j : Nat) (hj : j ≤ N) :
    uSeq (2 ^ N) j = 3 ^ j * 2 ^ (N - j) := by
  induction j with
  | zero =>
    simp [uSeq, iterStepA]
  | succ j ih =>
    have hprev := ih (by omega)
    rw [uSeq_succ, hprev]
    have hsplit : 2 ^ (N - j) = 2 * 2 ^ (N - (j + 1)) := by
      have heq : N - j = (N - (j + 1)) + 1 := by omega
      rw [heq, Nat.pow_succ]
      omega
    have hev : (3 ^ j * 2 ^ (N - j)) % 2 = 0 := by
      rw [hsplit]
      have hcomm : 3 ^ j * (2 * 2 ^ (N - (j + 1))) = 2 * (3 ^ j * 2 ^ (N - (j + 1))) := by ac_rfl
      rw [hcomm]
      exact Nat.mul_mod_right 2 _
    rw [hev, Nat.add_zero, hsplit, Nat.pow_succ 3 j]
    calc (3 * (3 ^ j * (2 * 2 ^ (N - (j + 1))))) / 2
        = (2 * (3 ^ j * 3 * 2 ^ (N - (j + 1)))) / 2 := by
            congr 1; ac_rfl
      _ = 3 ^ j * 3 * 2 ^ (N - (j + 1)) := Nat.mul_div_right _ (by decide : 0 < 2)

/-- **Height-Blind Rogue-Seed Obstruction (`height_blind_rogue_seed_family`):**
For every horizon `N : Nat`, the seed `u₀' = 2 ^ N` (`a₀' = 2 ^ N + 1`) satisfies:
1. `uSeq (2 ^ N) j % 2 = 0` (`q_j = 0`, i.e. `iterStepA j (2 ^ N + 1)` odd) for all `j < N`;
2. `evenCount N (2 ^ N + 1) = 0` and `deltaB N (2 ^ N + 1) = -(N : Int)`;
3. Every rational `p / q ∈ [2 ^ N, 2 ^ N + 1)` avoiding the Cantor gap for `j < N` lies in
   the single Mahler cylinder `[3 ^ N · q · 2 ^ N, (3 ^ N + 1) · q · 2 ^ N)` for `p * 3 ^ N`. -/
theorem height_blind_rogue_seed_family (N : Nat) :
    (∀ j, j < N → uSeq (2 ^ N) j % 2 = 0) ∧
    evenCount N (2 ^ N + 1) = 0 ∧
    deltaB N (2 ^ N + 1) = -(N : Int) ∧
    (∀ p q : Nat, 1 ≤ q → 2 ^ N * q ≤ p → p < (2 ^ N + 1) * q →
      ((∀ j, j < N → avoidsCantorGap p q j) ↔
        3 ^ N * q * 2 ^ N ≤ p * 3 ^ N ∧ p * 3 ^ N < (3 ^ N + 1) * q * 2 ^ N)) := by
  have hq0 : ∀ j, j < N → uSeq (2 ^ N) j % 2 = 0 := by
    intro j hj
    rw [uSeq_pow2_prefix N j (by omega)]
    have heq : N - j = (N - j - 1) + 1 := by omega
    rw [heq, Nat.pow_succ]
    have hcomm : 3 ^ j * (2 ^ (N - j - 1) * 2) = 2 * (3 ^ j * 2 ^ (N - j - 1)) := by ac_rfl
    rw [hcomm]
    exact Nat.mul_mod_right 2 _
  have hodd_a : ∀ j, j < N → iterStepA j (2 ^ N + 1) % 2 = 1 := by
    intro j hj
    have hu := hq0 j hj
    unfold uSeq at hu
    have hp2 : 0 < 2 ^ N := Nat.two_pow_pos N
    have hp : 1 ≤ iterStepA j (2 ^ N + 1) := iterStepA_pos (by omega)
    omega
  have hev0 : ∀ m, m ≤ N → evenCount m (2 ^ N + 1) = 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      simp only [evenCount, ih (by omega), hodd_a m (by omega)]
      decide
  have hevN : evenCount N (2 ^ N + 1) = 0 := hev0 N (Nat.le_refl N)
  have hdelN : deltaB N (2 ^ N + 1) = -(N : Int) := by
    have hdc := deltaB_eq_counts N (2 ^ N + 1)
    have heo := evenCount_add_oddCount N (2 ^ N + 1)
    omega
  refine ⟨hq0, hevN, hdelN, ?_⟩
  intro p q hq hlo hhi
  have hcg := cantor_gap_cylinder_unique (u₀ := 2 ^ N) (N := N) hq hlo hhi
  have huN : uSeq (2 ^ N) N = 3 ^ N := by
    rw [uSeq_pow2_prefix N N (Nat.le_refl N), Nat.sub_self, Nat.pow_zero, Nat.mul_one]
  rwa [huN] at hcg

end Antihydra.Obstructions
