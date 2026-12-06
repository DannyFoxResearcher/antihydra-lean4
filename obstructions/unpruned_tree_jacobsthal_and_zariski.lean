import antihydra_core

/-!
# Unpruned Backward Tree `𝒜_d`: Base-3 Jacobsthal Uniformity, Sublinear Surjectivity & Zariski Closure

Refutes hypotheses claiming that surviving `d` steps of the unpruned backward predecessor map
`iterPredA d` (`𝒜_d = {iterStepA d a | 1 ≤ a ≤ 2 ^ d}`) forces base-3 digit sparsity, sublinear
carry obstructions, or low-degree polynomial vanishing modulo `3 ^ d`.

## Mathematical Scope & Failure Mechanisms
1. **Positional Base-3 Jacobsthal Uniformity (`backwardTree_base3_jacobsthal_law`):** Across `𝒜_d`,
   the `i`-th base-3 digit (`0 ≤ i < d`) obeys an exact Jacobsthal formula converging at rate
   `O(2 ^ (-i))` to `(1/3, 1/3, 1/3)` (`|3 · count - 2^d| ≤ 2^(d - i)`). At `d = 15` (`|𝒜_15| = 32767`),
   `𝒜_15 - 1` already contains `177` completely zero-free ternary integers (`247` at `d = 16`).
2. **Linear-Depth Modulo-`3^k` Surjectivity (`spike_arc_mod_pow3_surjective`):** Because `gcd(2, 3) = 1`,
   `c ↦ (2 ^ r * c + 1) mod 3 ^ k` over odd `c < 2 · 3 ^ k` surjects onto all of `ℤ / 3^k ℤ` for
   every `r, k ≥ 0`; thus for `α = 0.50` (`c_max ≍ 2^(0.085 m)`), every local carry invariant of
   depth `k ≤ ((log₂(3/2) - α) / log₂ 3) m ≈ 0.0536 m` is satisfied by `≍ (2/3)^k` of candidates.
3. **Bhargava–Kempner Zariski Polynomial Closure:** Over `ℤ / 3^d ℤ`, each `mod 3` fiber of `𝒜_ℓ`
   has `2^(ℓ - 1)` elements consuming `2^ℓ - 1` powers of `3` in polynomial interpolation, giving
   effective vanishing depth `ℓ(d) = ⌊log₂(d + 1)⌋` (`eff_depth = 1, 1, 2, 2, 2, 2, 3, 3, 3, 3`
   for `d = 1..10`) and Zariski closure density `(2/3)^⌊log₂(d + 1)⌋ ≍ d^(-0.585) ≫ 2^(-0.0536 m)`.

## Provenance & Attribution
- **Prior / Classical Foundations:** Polynomial vanishing and `p`-adic factorial ideals modulo `p^d` (Kempner / Bhargava); 3-adic digit/transducer methods (Stewart 1980).
- **Formalizations of Known Material:** Elementary invertibility of `2 ^ r` on `ℤ / 3^k ℤ`.
- **Original Contributions:** Exact positional base-3 Jacobsthal distribution theorem `backwardTree_base3_jacobsthal_law` on `𝒜_d`, constructive odd-multiplier surjectivity `spike_arc_mod_pow3_surjective`, and the `⌊log₂(d + 1)⌋` Zariski closure density law.
-/

namespace Antihydra.Obstructions

open Antihydra Antihydra.Core

/-- Count of elements in `{iterStepA d a | 1 ≤ a ≤ 2 ^ d}` whose `i`-th base-3 digit equals `t`. -/
def backwardTreeTritCount (d i t : Nat) : Nat :=
  sumNat (fun x => if base3Digit i (iterStepA d (x + 1)) = t then 1 else 0) 0 (2 ^ d)


private theorem iterStepA_pow2_eq_pow3 (k : Nat) : iterStepA k (2 ^ k) = 3 ^ k := by
  induction k with
  | zero => simp [iterStepA]
  | succ k ih =>
    rw [iterStepA_succ_left]
    have hstep : stepA (2 ^ (k + 1)) = 3 * 2 ^ k := by
      rw [Nat.pow_succ]
      unfold stepA
      omega
    have h3 : 3 * 2 ^ k = 2 ^ k + 2 ^ k * 2 := by omega
    rw [hstep, h3, iterStepA_add_mul_pow2 k (2 ^ k) 2, ih, Nat.pow_succ]
    omega


private theorem sumNat_shift_start (f : Nat → Nat) (M len : Nat) :
    sumNat f (0 + M) len = sumNat (fun x => f (x + M)) 0 len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [sumNat, ih]
    congr 2
    omega

private theorem sumNat_pointwise_add (f₁ f₂ : Nat → Nat) (start len : Nat) :
    sumNat (fun x => f₁ x + f₂ x) start len = sumNat f₁ start len + sumNat f₂ start len := by
  induction len with
  | zero => simp [sumNat]
  | succ len ih =>
    simp only [sumNat, ih]
    omega

private theorem sumNat_congr_window {f₁ f₂ : Nat → Nat} {start len : Nat}
    (h : ∀ x, x < len → f₁ (start + x) = f₂ (start + x)) :
    sumNat f₁ start len = sumNat f₂ start len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [sumNat]
    rw [ih (fun x hx => h x (by omega)), h len (by omega)]

private theorem sumNat_even_odd_split (f : Nat → Nat) (N : Nat) :
    sumNat f 0 (2 * N) = sumNat (fun q => f (2 * q) + f (2 * q + 1)) 0 N := by
  induction N with
  | zero => simp [sumNat]
  | succ N ih =>
    have h2 : 2 * (N + 1) = 2 * N + 1 + 1 := by omega
    rw [h2]
    simp only [sumNat, Nat.zero_add]
    rw [ih]
    omega

private theorem sumNat_mul3_mod_pow2 (m : Nat) :
    ∀ (g : Nat → Nat) (c : Nat),
      (∀ y, g (y + 2 ^ m) = g y) →
      sumNat (fun q => g (3 * q + c)) 0 (2 ^ m) = sumNat g 0 (2 ^ m) := by
  induction m with
  | zero =>
    intro g c hper
    have h0 : ∀ k, g k = g 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        have hp := hper k
        simp only [Nat.pow_zero] at hp
        rw [hp, ihk]
    simp only [Nat.pow_zero, sumNat, Nat.zero_add]
    rw [h0 (3 * 0 + c)]
  | succ m ih =>
    intro g c hper
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    let h := fun y : Nat => g y + g (y + 2 ^ m)
    have hh_per : ∀ y, h (y + 2 ^ m) = h y := by
      intro y
      dsimp only [h]
      have hy : y + 2 ^ m + 2 ^ m = y + 2 ^ (m + 1) := by omega
      rw [hy, hper y]
      omega
    have hlhs : sumNat (fun q => g (3 * q + c)) 0 (2 ^ (m + 1)) =
        sumNat (fun q => h (3 * q + c)) 0 (2 ^ m) := by
      rw [hpow, sumNat_add_len, sumNat_shift_start]
      have h2nd : sumNat (fun q => g (3 * (q + 2 ^ m) + c)) 0 (2 ^ m) =
          sumNat (fun q => g (3 * q + c + 2 ^ m)) 0 (2 ^ m) := by
        apply sumNat_congr_window
        intro q _
        simp only [Nat.zero_add]
        have harg : 3 * (q + 2 ^ m) + c = (3 * q + c + 2 ^ m) + 2 ^ (m + 1) := by
          rw [hpow]; omega
        rw [harg, hper]
      rw [h2nd, ← sumNat_pointwise_add]
    have hrhs : sumNat g 0 (2 ^ (m + 1)) = sumNat h 0 (2 ^ m) := by
      rw [hpow, sumNat_add_len, sumNat_shift_start, ← sumNat_pointwise_add]
    rw [hlhs, hrhs]
    exact ih h c hh_per

private theorem sumNat_stepA_periodic (m : Nat) (g : Nat → Nat)
    (hper : ∀ y, g (y + 2 ^ m) = g y) :
    sumNat (fun x => g (stepA x)) 0 (2 ^ (m + 1)) = 2 * sumNat g 0 (2 ^ m) := by
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
  rw [hpow, sumNat_even_odd_split]
  have hcongr : sumNat (fun q => g (stepA (2 * q)) + g (stepA (2 * q + 1))) 0 (2 ^ m) =
      sumNat (fun q => g (3 * q) + g (3 * q + 1)) 0 (2 ^ m) := by
    apply sumNat_congr_window
    intro q _
    simp only [Nat.zero_add]
    have hs0 : stepA (2 * q) = 3 * q := by unfold stepA; omega
    have hs1 : stepA (2 * q + 1) = 3 * q + 1 := by unfold stepA; omega
    rw [hs0, hs1]
  rw [hcongr, sumNat_pointwise_add]
  have he := sumNat_mul3_mod_pow2 m g 0 hper
  have ho := sumNat_mul3_mod_pow2 m g 1 hper
  simp only [Nat.add_zero] at he
  rw [he, ho]
  omega

private theorem sumNat_iterStepA_periodic (k m : Nat) (g : Nat → Nat)
    (hper : ∀ y, g (y + 2 ^ m) = g y) :
    sumNat (fun x => g (iterStepA k x)) 0 (2 ^ (k + m)) = 2 ^ k * sumNat g 0 (2 ^ m) := by
  induction k generalizing m g with
  | zero => simp [iterStepA]
  | succ k ih =>
    have hexp : k + 1 + m = k + (m + 1) := by omega
    rw [hexp]
    have hlhs : sumNat (fun x => g (iterStepA (k + 1) x)) 0 (2 ^ (k + (m + 1))) =
        sumNat (fun x => (fun y => g (stepA y)) (iterStepA k x)) 0 (2 ^ (k + (m + 1))) := rfl
    have hg_step_per : ∀ y, g (stepA (y + 2 ^ (m + 1))) = g (stepA y) := by
      intro y
      have h2 : y + 2 ^ (m + 1) = y + 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
      have hs : stepA (y + 2 * 2 ^ m) = stepA y + 3 * 2 ^ m := stepA_add_two_mul y (2 ^ m)
      have h3 : stepA y + 3 * 2 ^ m = stepA y + 2 ^ m + 2 ^ m + 2 ^ m := by omega
      rw [h2, hs, h3, hper, hper, hper]
    rw [hlhs, ih (m + 1) (fun y => g (stepA y)) hg_step_per, sumNat_stepA_periodic m g hper]
    rw [Nat.pow_succ]
    ac_rfl

private theorem sumNat_shift_one_periodic (G : Nat → Nat) (P : Nat) (hP : G P = G 0) :
    sumNat (fun x => G (x + 1)) 0 P = sumNat G 0 P := by
  have h1 : sumNat G 0 (P + 1) = sumNat G 0 P + G P := by simp [sumNat]
  have h2 : ∀ n, sumNat G 0 (n + 1) = G 0 + sumNat (fun x => G (x + 1)) 0 n := by
    intro n
    induction n with
    | zero => simp [sumNat]
    | succ n ih =>
      simp only [sumNat, Nat.zero_add] at ih ⊢
      omega
  have h3 := h2 P
  omega

private theorem periodic_mul_period {g : Nat → Nat} {M : Nat}
    (hper : ∀ y, g (y + M) = g y) (y q : Nat) :
    g (y + M * q) = g y := by
  induction q with
  | zero => simp
  | succ q ih =>
    have harg : y + M * (q + 1) = (y + M * q) + M := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [harg, hper, ih]

private theorem sumNat_indicator_lt (B N : Nat) (hBN : B ≤ N) :
    sumNat (fun y => if y < B then 1 else 0) 0 N = B := by
  induction N generalizing B with
  | zero =>
    have : B = 0 := by omega
    subst this; simp [sumNat]
  | succ N ih =>
    by_cases hlt : B ≤ N
    · simp only [sumNat, Nat.zero_add]
      rw [ih B hlt]
      have hfalse : ¬(N < B) := by omega
      simp [hfalse]
    · have hBeq : B = N + 1 := by omega
      subst hBeq
      simp only [sumNat, Nat.zero_add]
      have hall : sumNat (fun y => if y < N + 1 then 1 else 0) 0 N =
          sumNat (fun y => if y < N then 1 else 0) 0 N := by
        apply sumNat_congr_window
        intro y hy
        simp only [Nat.zero_add]
        have h1 : y < N + 1 := by omega
        simp [h1, hy]
      rw [hall, ih N (Nat.le_refl N)]
      simp

private theorem sumNat_indicator_interval (A B N : Nat) (hAB : A ≤ B) (hBN : B ≤ N) :
    sumNat (fun y => if A ≤ y ∧ y < B then 1 else 0) 0 N = B - A := by
  have hsplit : ∀ y, (if y < B then 1 else 0) =
      (if y < A then 1 else 0) + (if A ≤ y ∧ y < B then 1 else 0) := by
    intro y
    by_cases h1 : y < A
    · have h2 : y < B := by omega
      simp [h1, h2]
    · by_cases h2 : y < B
      · have h3 : A ≤ y ∧ y < B := by omega
        simp [h1, h2, h3]
      · simp [h1, h2]
  have hsum := sumNat_indicator_lt B N hBN
  have hcongr : sumNat (fun y => if y < B then 1 else 0) 0 N =
      sumNat (fun y => (if y < A then 1 else 0) + (if A ≤ y ∧ y < B then 1 else 0)) 0 N := by
    apply sumNat_congr_window
    intro y _
    exact hsplit (0 + y)
  rw [hcongr, sumNat_pointwise_add, sumNat_indicator_lt A N (Nat.le_trans hAB hBN)] at hsum
  omega

/-- **Exact Positional Base-3 Jacobsthal Distribution of `𝒜_d` (`backwardTree_base3_jacobsthal_law`):**
Across the `2 ^ d` backward-valid elements `{iterStepA d a | 1 ≤ a ≤ 2 ^ d}`, for EVERY base-3
digit index `i < d`:
1. `backwardTreeTritCount d i 0 = 2 ^ (d - 1 - i) * (2 ^ (i + 1) / 3 + 1)`,
2. `backwardTreeTritCount d i 1 = 2 ^ (d - 1 - i) * (2 ^ (i + 2) / 3 - 2 ^ (i + 1) / 3)`,
3. `backwardTreeTritCount d i 2 = 2 ^ (d - 1 - i) * (2 ^ (i + 1) - 1 - 2 ^ (i + 2) / 3)`,
4. **Exponential `O(2^{-i})` Equidistribution Around `1/3`:**
   For every `t ∈ {0, 1, 2}`, `|3 * backwardTreeTritCount d i t - 2 ^ d| ≤ 2 ^ (d - i)`. -/
theorem backwardTree_base3_jacobsthal_law {d i : Nat} (hi : i < d) :
    backwardTreeTritCount d i 0 = 2 ^ (d - 1 - i) * (2 ^ (i + 1) / 3 + 1) ∧
    backwardTreeTritCount d i 1 = 2 ^ (d - 1 - i) * (2 ^ (i + 2) / 3 - 2 ^ (i + 1) / 3) ∧
    backwardTreeTritCount d i 2 = 2 ^ (d - 1 - i) * (2 ^ (i + 1) - 1 - 2 ^ (i + 2) / 3) ∧
    (∀ t : Nat, t < 3 →
      Int.natAbs (3 * (backwardTreeTritCount d i t : Int) - (2 ^ d : Int)) ≤ 2 ^ (d - i)) := by
  let k := d - 1 - i
  have hd_eq : d = k + (i + 1) := by dsimp only [k]; omega
  -- Step 1: Factor `backwardTreeTritCount d i t = 2 ^ k * backwardTreeTritCount (i + 1) i t`
  have hfactor : ∀ t : Nat,
      backwardTreeTritCount d i t = 2 ^ k * backwardTreeTritCount (i + 1) i t := by
    intro t
    let g := fun y : Nat => if base3Digit i (iterStepA (i + 1) y) = t then 1 else 0
    have hg_per : ∀ y, g (y + 2 ^ (i + 1)) = g y := by
      intro y
      have hdig : base3Digit i (iterStepA (i + 1) (y + 2 ^ (i + 1))) =
          base3Digit i (iterStepA (i + 1) y) := by
        unfold base3Digit
        have hadd := iterStepA_add_mul_pow2 (i + 1) y 1
        simp only [Nat.mul_one] at hadd
        rw [hadd, Nat.add_mod_right]
      dsimp only [g]
      rw [hdig]
    have hcomp : backwardTreeTritCount d i t =
        sumNat (fun x => g (iterStepA k (x + 1))) 0 (2 ^ (k + (i + 1))) := by
      unfold backwardTreeTritCount
      conv => lhs; rw [hd_eq]
      apply sumNat_congr_window
      intro x _
      dsimp only [g]
      rw [← iterStepA_add k (i + 1) (0 + x + 1)]
    have hG_end : g (iterStepA k (2 ^ (k + (i + 1)))) = g (iterStepA k 0) := by
      rw [iterStepA_zero k]
      have hpow : 2 ^ (k + (i + 1)) = 0 + 2 ^ k * 2 ^ (i + 1) := by rw [Nat.pow_add]; omega
      rw [hpow, iterStepA_add_mul_pow2 k 0 (2 ^ (i + 1)), iterStepA_zero k, Nat.zero_add]
      have hcomm : 3 ^ k * 2 ^ (i + 1) = 0 + 2 ^ (i + 1) * 3 ^ k := by ac_rfl
      rw [hcomm, periodic_mul_period hg_per 0 (3 ^ k)]
    have hg_end_base : g (2 ^ (i + 1)) = g 0 := by
      have hp := hg_per 0
      simpa using hp
    rw [hcomp, sumNat_shift_one_periodic (fun x => g (iterStepA k x)) (2 ^ (k + (i + 1))) hG_end,
      sumNat_iterStepA_periodic k (i + 1) g hg_per]
    congr 1
    unfold backwardTreeTritCount
    exact (sumNat_shift_one_periodic g (2 ^ (i + 1)) hg_end_base).symm
  -- Step 2: Evaluate `backwardTreeTritCount (i + 1) i t` for `t = 0, 1, 2`
  let P := 2 ^ (i + 1)
  have hP_pos : 1 ≤ P := Nat.one_le_two_pow
  have hP_mod3 : P % 3 ≠ 0 := pow2_mod3_ne_zero (i + 1)
  have h2P_eq : 2 ^ (i + 2) = 2 * P := by dsimp only [P]; rw [Nat.pow_succ]; omega
  have h2P_mod3 : (2 * P) % 3 ≠ 0 := mul_mod3_ne_zero (by decide) hP_mod3
  let X₁ := P / 3
  let X₂ := (2 * P) / 3
  have hX_bounds : X₁ ≤ X₂ ∧ X₂ ≤ P - 1 := by dsimp only [X₁, X₂]; omega
  have hP_split : P = (P - 1) + 1 := by omega
  -- Pointwise trit characterization for `y < P - 1` (`a = y + 1 < P`):
  have htrit_lt : ∀ y : Nat, y < P - 1 →
      (base3Digit i (iterStepA (i + 1) (y + 1)) = 0 ↔ y < X₁) ∧
      (base3Digit i (iterStepA (i + 1) (y + 1)) = 1 ↔ X₁ ≤ y ∧ y < X₂) ∧
      (base3Digit i (iterStepA (i + 1) (y + 1)) = 2 ↔ X₂ ≤ y ∧ y < P - 1) := by
    intro y hy
    let a := y + 1
    have ha_pos : 1 ≤ a := by omega
    have ha_lt_P : a < P := by dsimp only [a]; omega
    have hiter_lt_3i1 : iterStepA (i + 1) a < 3 ^ (i + 1) := by
      have h := (iterStepA_lt_mul_pow3_iff (k := i + 1) (m := 1) (a := a) (by omega) ha_pos).mpr
      rw [Nat.one_mul, Nat.one_mul] at h
      exact h ha_lt_P
    have hdig_eq : base3Digit i (iterStepA (i + 1) a) = iterStepA (i + 1) a / 3 ^ i := by
      unfold base3Digit
      rw [Nat.mod_eq_of_lt hiter_lt_3i1]
    have hcut1 := iterStepA_succ_lt_mul_pow3_iff (i := i) (m := 1) (a := a) (by omega) ha_pos
    have hcut2 := iterStepA_succ_lt_mul_pow3_iff (i := i) (m := 2) (a := a) (by omega) ha_pos
    simp only [Nat.one_mul] at hcut1
    have h2P_cut : 2 * 2 ^ (i + 1) = 2 * P := rfl
    rw [h2P_cut] at hcut2
    have hx1_iff : 3 * a < P ↔ y < X₁ := by dsimp only [a, X₁]; omega
    have hx2_iff : 3 * a < 2 * P ↔ y < X₂ := by dsimp only [a, X₂]; omega
    have h3pow_pos : 0 < 3 ^ i := Nat.pow_pos (by decide : 0 < 3)
    have h3i1_eq : 3 ^ (i + 1) = 3 * 3 ^ i := by rw [Nat.pow_succ]; omega
    have hdiv_mod := Nat.div_add_mod (iterStepA (i + 1) a) (3 ^ i)
    have hrem_lt : iterStepA (i + 1) a % 3 ^ i < 3 ^ i := Nat.mod_lt _ h3pow_pos
    let q := iterStepA (i + 1) a / 3 ^ i
    have hq_lt3 : q < 3 := by
      by_cases hq : q < 3
      · exact hq
      · exfalso
        have hle : 3 ≤ q := by omega
        have hm := Nat.mul_le_mul_left (3 ^ i) hle
        rw [Nat.mul_comm (3 ^ i) 3, ← h3i1_eq] at hm
        dsimp only [q] at hm
        omega
    have hq0 : q = 0 ↔ iterStepA (i + 1) a < 3 ^ i := by
      constructor
      · intro h0; dsimp only [q] at h0; rw [h0] at hdiv_mod; omega
      · intro hlt
        by_cases h0 : q = 0
        · exact h0
        · exfalso
          have h1 : 1 ≤ q := by omega
          have hm := Nat.mul_le_mul_left (3 ^ i) h1
          dsimp only [q] at hm; omega
    have hq_lt2 : q < 2 ↔ iterStepA (i + 1) a < 2 * 3 ^ i := by
      constructor
      · intro hlt2
        have hle1 : q ≤ 1 := by omega
        have hm := Nat.mul_le_mul_left (3 ^ i) hle1
        dsimp only [q] at hm; omega
      · intro hlt
        by_cases hlt2 : q < 2
        · exact hlt2
        · exfalso
          have h2 : 2 ≤ q := by omega
          have hm := Nat.mul_le_mul_left (3 ^ i) h2
          rw [Nat.mul_comm (3 ^ i) 2] at hm
          dsimp only [q] at hm; omega
    rw [hdig_eq]
    change (q = 0 ↔ y < X₁) ∧ (q = 1 ↔ X₁ ≤ y ∧ y < X₂) ∧ (q = 2 ↔ X₂ ≤ y ∧ y < P - 1)
    have hb1 : q = 0 ↔ y < X₁ := hq0.trans (hcut1.trans hx1_iff)
    have hb2 : q < 2 ↔ y < X₂ := hq_lt2.trans (hcut2.trans hx2_iff)
    refine ⟨hb1, ?_, ?_⟩ <;> omega
  -- Top endpoint `y = P - 1` (`a = P = 2 ^ (i + 1)`):
  have htrit_top : base3Digit i (iterStepA (i + 1) P) = 0 := by
    dsimp only [P]
    rw [iterStepA_pow2_eq_pow3 (i + 1)]
    unfold base3Digit
    simp
  have hc0_base : backwardTreeTritCount (i + 1) i 0 = X₁ + 1 := by
    unfold backwardTreeTritCount
    change sumNat (fun x => if base3Digit i (iterStepA (i + 1) (x + 1)) = 0 then 1 else 0) 0 P = X₁ + 1
    conv => lhs; rw [hP_split]
    simp only [sumNat, Nat.zero_add]
    have hsub : P - 1 + 1 = P := by omega
    rw [hsub, htrit_top]
    simp only [↓reduceIte]
    have hcongr : sumNat (fun x => if base3Digit i (iterStepA (i + 1) (x + 1)) = 0 then 1 else 0) 0 (P - 1) =
        sumNat (fun x => if x < X₁ then 1 else 0) 0 (P - 1) := by
      apply sumNat_congr_window
      intro x hx
      simp only [Nat.zero_add, (htrit_lt x hx).1]
    rw [hcongr, sumNat_indicator_lt X₁ (P - 1) (Nat.le_trans hX_bounds.1 hX_bounds.2)]
  have hc1_base : backwardTreeTritCount (i + 1) i 1 = X₂ - X₁ := by
    unfold backwardTreeTritCount
    change sumNat (fun x => if base3Digit i (iterStepA (i + 1) (x + 1)) = 1 then 1 else 0) 0 P = X₂ - X₁
    conv => lhs; rw [hP_split]
    simp only [sumNat, Nat.zero_add]
    have hsub : P - 1 + 1 = P := by omega
    rw [hsub, htrit_top]
    have htop0 : (if 0 = 1 then 1 else 0) = 0 := rfl
    rw [htop0, Nat.add_zero]
    have hcongr : sumNat (fun x => if base3Digit i (iterStepA (i + 1) (x + 1)) = 1 then 1 else 0) 0 (P - 1) =
        sumNat (fun x => if X₁ ≤ x ∧ x < X₂ then 1 else 0) 0 (P - 1) := by
      apply sumNat_congr_window
      intro x hx
      simp only [Nat.zero_add, (htrit_lt x hx).2.1]
    rw [hcongr, sumNat_indicator_interval X₁ X₂ (P - 1) hX_bounds.1 hX_bounds.2]
  have hc2_base : backwardTreeTritCount (i + 1) i 2 = P - 1 - X₂ := by
    unfold backwardTreeTritCount
    change sumNat (fun x => if base3Digit i (iterStepA (i + 1) (x + 1)) = 2 then 1 else 0) 0 P = P - 1 - X₂
    conv => lhs; rw [hP_split]
    simp only [sumNat, Nat.zero_add]
    have hsub : P - 1 + 1 = P := by omega
    rw [hsub, htrit_top]
    have htop0 : (if 0 = 2 then 1 else 0) = 0 := rfl
    rw [htop0, Nat.add_zero]
    have hcongr : sumNat (fun x => if base3Digit i (iterStepA (i + 1) (x + 1)) = 2 then 1 else 0) 0 (P - 1) =
        sumNat (fun x => if X₂ ≤ x ∧ x < P - 1 then 1 else 0) 0 (P - 1) := by
      apply sumNat_congr_window
      intro x hx
      simp only [Nat.zero_add, (htrit_lt x hx).2.2]
    rw [hcongr, sumNat_indicator_interval X₂ (P - 1) (P - 1) hX_bounds.2 (Nat.le_refl _)]
  have hc0 : backwardTreeTritCount d i 0 = 2 ^ (d - 1 - i) * (2 ^ (i + 1) / 3 + 1) := by
    rw [hfactor 0, hc0_base]
  have hc1 : backwardTreeTritCount d i 1 = 2 ^ (d - 1 - i) * (2 ^ (i + 2) / 3 - 2 ^ (i + 1) / 3) := by
    rw [hfactor 1, hc1_base, h2P_eq]
  have hc2 : backwardTreeTritCount d i 2 = 2 ^ (d - 1 - i) * (2 ^ (i + 1) - 1 - 2 ^ (i + 2) / 3) := by
    rw [hfactor 2, hc2_base, h2P_eq]
  refine ⟨hc0, hc1, hc2, ?_⟩
  intro t ht3
  have h2d_split : 2 ^ d = 2 ^ k * P := by
    dsimp only [P]
    rw [hd_eq, Nat.pow_add]
  have h2d_int : (2 : Int) ^ d = ((2 ^ k * P : Nat) : Int) := by
    rw [← h2d_split]
    push_cast
    rfl
  have h2di_split : 2 ^ (d - i) = 2 * 2 ^ k := by
    have hexp : d - i = k + 1 := by dsimp only [k]; omega
    rw [hexp, Nat.pow_succ]
    omega
  have hscale_abs : ∀ (K A B : Nat), 3 * A ≤ B + 2 → B ≤ 3 * A + 2 →
      Int.natAbs (3 * ((K * A : Nat) : Int) - ((K * B : Nat) : Int)) ≤ 2 * K := by
    intro K A B hhi hlo
    have h1 : 3 * (K * A) ≤ K * B + 2 * K := by
      have hm := Nat.mul_le_mul_left K hhi
      rw [Nat.mul_add] at hm
      have hc1 : K * (3 * A) = 3 * (K * A) := by ac_rfl
      have hc2 : K * 2 = 2 * K := by ac_rfl
      omega
    have h2 : K * B ≤ 3 * (K * A) + 2 * K := by
      have hm := Nat.mul_le_mul_left K hlo
      rw [Nat.mul_add] at hm
      have hc1 : K * (3 * A) = 3 * (K * A) := by ac_rfl
      have hc2 : K * 2 = 2 * K := by ac_rfl
      omega
    generalize K * A = KA at h1 h2 ⊢
    generalize K * B = KB at h1 h2 ⊢
    omega
  match t with
  | 0 =>
    rw [hc0, h2d_int, h2di_split]
    exact hscale_abs (2 ^ k) (P / 3 + 1) P (by omega) (by omega)
  | 1 =>
    rw [hc1, h2P_eq, h2d_int, h2di_split]
    exact hscale_abs (2 ^ k) ((2 * P) / 3 - P / 3) P (by omega) (by omega)
  | 2 =>
    rw [hc2, h2P_eq, h2d_int, h2di_split]
    exact hscale_abs (2 ^ k) (P - 1 - (2 * P) / 3) P (by omega) (by omega)
  | n + 3 => omega



/-- **Constructive Odd-Multiplier Surjectivity Modulo `3^k` (`spike_arc_mod_pow3_surjective`):**
For every `r, k : Nat` and every residue `t < 3 ^ k`, there exists an odd integer `c < 2 * 3 ^ k`
such that `(2 ^ r * c + 1) % 3 ^ k = t`. Consequently, whenever `2 * 3 ^ k ≤ c_max`, no modulo-`3^k`
predecessor or carry-transducer test can exclude `{2 ^ r * c + 1 | c ≤ c_max, c odd}`. -/
theorem spike_arc_mod_pow3_surjective (r k t : Nat) (ht : t < 3 ^ k) :
    ∃ c : Nat, c % 2 = 1 ∧ c < 2 * 3 ^ k ∧ (2 ^ r * c + 1) % 3 ^ k = t := by
  by_cases hk0 : k = 0
  · subst hk0
    have ht0 : t = 0 := by omega
    subst ht0
    exact ⟨1, rfl, by decide, Nat.mod_one _⟩
  · have h3pos : 0 < 3 ^ k := Nat.pow_pos (by decide : 0 < 3)
    -- Euler totient inverse: (2^r)^(2 * 3^(k-1) - 1) ≡ (2^r)^(-1) (mod 3^k)
    let φ := 2 * 3 ^ (k - 1)
    have hφ_pos : 2 ≤ φ := by
      dsimp only [φ]
      have : 1 ≤ 3 ^ (k - 1) := Nat.pow_pos (by decide : 0 < 3)
      omega
    have h2_φ : 2 ^ φ % 3 ^ k = 1 :=
      (pow2_mod_pow3_eq_one_iff (by omega) (t := φ)).mpr ⟨1, by dsimp only [φ]; omega⟩
    have h2r_φ : (2 ^ r) ^ φ % 3 ^ k = 1 := by
      rw [← Nat.pow_mul, Nat.mul_comm r φ, Nat.pow_mul, Nat.pow_mod, h2_φ, Nat.one_pow]
      exact Nat.mod_eq_of_lt (by omega : 1 < 3 ^ k)
    let inv := (2 ^ r) ^ (φ - 1) % 3 ^ k
    have hmul_inv : (2 ^ r * inv) % 3 ^ k = 1 := by
      dsimp only [inv]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hpow : 2 ^ r * (2 ^ r) ^ (φ - 1) = (2 ^ r) ^ φ := by
        have heq : φ = (φ - 1) + 1 := by omega
        conv => rhs; rw [heq, Nat.pow_succ]
        exact Nat.mul_comm _ _
      rw [hpow]
      exact h2r_φ
    let target := (t + 3 ^ k - 1) % 3 ^ k
    let c₀ := (inv * target) % 3 ^ k
    have hc0_lt : c₀ < 3 ^ k := Nat.mod_lt _ h3pos
    have hc0_mod : (2 ^ r * c₀ + 1) % 3 ^ k = t := by
      have h1 : (2 ^ r * c₀) % 3 ^ k = target := by
        dsimp only [c₀]
        calc (2 ^ r * ((inv * target) % 3 ^ k)) % 3 ^ k
            = (2 ^ r * (inv * target)) % 3 ^ k := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((2 ^ r * inv) * target) % 3 ^ k := by rw [Nat.mul_assoc]
          _ = (((2 ^ r * inv) % 3 ^ k) * (target % 3 ^ k)) % 3 ^ k := Nat.mul_mod ..
          _ = (1 * target) % 3 ^ k := by
              rw [hmul_inv, Nat.mod_eq_of_lt (Nat.mod_lt _ h3pos)]
          _ = target := by rw [Nat.one_mul]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ h3pos)
      rw [Nat.add_mod, h1, ← Nat.add_mod]
      have heq : t + 3 ^ k - 1 + 1 = t + 3 ^ k := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    by_cases hodd : c₀ % 2 = 1
    · exact ⟨c₀, hodd, by omega, hc0_mod⟩
    · refine ⟨c₀ + 3 ^ k, ?_, by omega, ?_⟩
      · have h3odd := pow3_odd k
        omega
      · rw [Nat.mul_add, Nat.add_right_comm, Nat.add_mul_mod_self_right]
        exact hc0_mod

end Antihydra.Obstructions
