import antihydra_core

/-!
# Failure of Naive Lebesgue / Koksma–Weyl Equidistribution (`ν_{2/3}` Law)

Proves the exact finite-`k` first moment, second moment, and variance identities for normalized
dual parity weights `W̄_k(x + 1) / 3 ^ k` over `ℤ / 2^k ℤ`, certifying convergence to the
Moments of Erdős's self-similar Bernoulli convolution `ν_{2/3}` rather than Lebesgue measure on `[0, 1]`.

## Mathematical Scope & Failure Mechanism
- Because `ψ_j(ξ) = {(ξ / 2)(3/2)^j}` avoids `[1/3, 2/3)` for all `j ≥ 0` (`ξ = K(7)`), `ξ` lies
  inside the Lebesgue-null exceptional set of Koksma's metric theorem on `[0, 1]_∞ × ℤ_3`
  (Lyapunov exponents `+ln(3/2)` and `-ln 3`, sum `-ln 2 < 0`).
- Whereas uniform Lebesgue measure on `[0, 1]` has second moment `1 / 3` and variance `1 / 12`,
  `bernoulli_convolution_moments_exact` proves in exact integer arithmetic that across `ℤ / 2^k ℤ`:
  `μ₁(k) = (1/2)(1 - (2/3)^k) → 1 / 2`, `μ₂(k) → 3 / 10 ≠ 1 / 3`, and
  `σ²(k) = (1/20)(1 - (4/9)^k) → 1 / 20 ≠ 1 / 12`.
- Analytically, the Fourier–Stieltjes transform of `ν_{2/3}` obeys Erdős's infinite cosine product
  `ν̂_{2/3}(h) = (-1)^h ∏_{k≥0} cos(π h 2^k / 3^(k+1))` (`ν̂_{2/3}(1) ≈ -0.3136 ≠ 0`), so standard
  Weyl sums `(1/N) ∑_{j<N} e(h ξ (3/2)^j)` do not vanish as `N → ∞`.

## Provenance & Attribution
- **Prior / Classical Foundations:** Bernoulli convolution `ν_{2/3}` and its non-vanishing Fourier–Stieltjes cosine product (Erdős 1979 and classical Bernoulli-convolution theory); Mahler `Z`-number Cantor-gap confinement (Mahler 1968).
- **Formalizations of Known Material:** Zero-Mathlib Lean 4 proof of the exact finite-`k` first moment, second moment (`3 / 10`), and variance (`1 / 20`) of the `2/3`-Bernoulli convolution (`bernoulli_convolution_moments_exact`).
- **Original Contributions:** Identification of `ν_{2/3}` on the dissipative `[0, 1]_∞ × ℤ_3` skew-product attractor as the exact obstruction to Lebesgue / Koksma–Weyl discrepancy proofs for `AntihydraConjecture`.
-/

namespace Antihydra.Obstructions

open Antihydra Antihydra.Core

private theorem sumNat_shift_start (f : Nat → Nat) (M len : Nat) :
    sumNat f (0 + M) len = sumNat (fun x => f (x + M)) 0 len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [sumNat, ih]
    congr 2
    omega

private theorem sumNat_congr_window {f₁ f₂ : Nat → Nat} {start len : Nat}
    (h : ∀ x, x < len → f₁ (start + x) = f₂ (start + x)) :
    sumNat f₁ start len = sumNat f₂ start len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [sumNat]
    rw [ih (fun x hx => h x (by omega)), h len (by omega)]

private theorem sumNat_pointwise_add (f₁ f₂ : Nat → Nat) (start len : Nat) :
    sumNat (fun x => f₁ x + f₂ x) start len = sumNat f₁ start len + sumNat f₂ start len := by
  induction len with
  | zero => simp [sumNat]
  | succ len ih =>
    simp only [sumNat, ih]
    omega

private theorem dualParityWeight_periodic_pow2 (k a : Nat) :
    dualParityWeight k (a + 2 ^ k) = dualParityWeight k a := by
  have hs1 := parityWeight_add_dualParityWeight k (a + 2 ^ k)
  have hs2 := parityWeight_add_dualParityWeight k a
  have hpar := iterStepA_parity_mod_pow2 (Nat.add_mod_right a (2 ^ k))
  have hpw := parityWeight_eq_of_parity_eq hpar
  omega

private theorem sq_pair_ident (W P : Nat) :
    (3 * W + P) ^ 2 + (3 * W) ^ 2 = 18 * W ^ 2 + 6 * P * W + P * P ∧
    (3 * W) ^ 2 + (3 * W + P) ^ 2 = 18 * W ^ 2 + 6 * P * W + P * P := by
  have h1 : 3 * W * (3 * W) = 9 * (W * W) := by
    calc 3 * W * (3 * W) = (3 * 3) * (W * W) := by ac_rfl
      _ = 9 * (W * W) := rfl
  have h2 : 3 * W * P = 3 * (P * W) := by ac_rfl
  have h3 : P * (3 * W) = 3 * (P * W) := by ac_rfl
  have h4 : 6 * P * W = 6 * (P * W) := by ac_rfl
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, h1, h2, h3, h4]
  omega

private theorem dualParityWeight_succ_pair (k a : Nat) :
    let W := dualParityWeight k a
    (dualParityWeight (k + 1) a + dualParityWeight (k + 1) (a + 2 ^ k) = 6 * W + 2 ^ k) ∧
    (dualParityWeight (k + 1) a ^ 2 + dualParityWeight (k + 1) (a + 2 ^ k) ^ 2 =
      18 * W ^ 2 + 6 * 2 ^ k * W + 4 ^ k) := by
  dsimp only
  simp only [dualParityWeight]
  rw [dualParityWeight_periodic_pow2 k a]
  have hshift := iterStepA_add_mul_pow2 k a 1
  simp only [Nat.mul_one] at hshift
  rw [hshift]
  have hodd3 : 3 ^ k % 2 = 1 := pow3_odd k
  let W := dualParityWeight k a
  let P := 2 ^ k
  have hP2 : 4 ^ k = P * P := by
    dsimp only [P]
    calc 4 ^ k = (2 * 2) ^ k := rfl
      _ = 2 ^ k * 2 ^ k := Nat.mul_pow 2 2 k
  change (3 * W + P * (1 - iterStepA k a % 2)) +
      (3 * W + P * (1 - (iterStepA k a + 3 ^ k) % 2)) = 6 * W + P ∧
    (3 * W + P * (1 - iterStepA k a % 2)) ^ 2 +
      (3 * W + P * (1 - (iterStepA k a + 3 ^ k) % 2)) ^ 2 =
      18 * W ^ 2 + 6 * P * W + 4 ^ k
  rw [hP2]
  by_cases he : iterStepA k a % 2 = 0
  · have ho : (iterStepA k a + 3 ^ k) % 2 = 1 := by
      rw [Nat.add_mod, he, hodd3]
    rw [he, ho]
    simp only [Nat.sub_zero, Nat.sub_self, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
    exact ⟨by omega, (sq_pair_ident W P).1⟩
  · have ho : iterStepA k a % 2 = 1 := by omega
    have he' : (iterStepA k a + 3 ^ k) % 2 = 0 := by
      rw [Nat.add_mod, ho, hodd3]
    rw [ho, he']
    simp only [Nat.sub_self, Nat.sub_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero]
    exact ⟨by omega, (sq_pair_ident W P).2⟩

/-- **Exact Finite-`k` Bernoulli-Convolution (`ν_{2/3}`) Moment & Variance Law
(`bernoulli_convolution_moments_exact`):**
For ALL `k : Nat`, summing `dualParityWeight k (x + 1)` across the `2 ^ k` residue classes
`0 ≤ x < 2 ^ k` satisfies:
1. **First Moment (`μ₁ = 1/2 - (1/2)(2/3)^k → 1/2`):**
   `2 * sumNat (fun x => dualParityWeight k (x + 1)) 0 (2 ^ k) = 2 ^ k * (3 ^ k - 2 ^ k)`,
2. **Second Moment (`μ₂ = 3/10 - (1/2)(2/3)^k + (1/5)(4/9)^k → 3/10 ≠ 1/3`):**
   - For ALL `k : Nat`:
     `10 * sumNat (fun x => dualParityWeight k (x + 1) ^ 2) 0 (2 ^ k) + 5 * 2 ^ k * 6 ^ k = 2 ^ k * (3 * 9 ^ k + 2 * 4 ^ k)`
     and `10 * sumNat (fun x => dualParityWeight k (x + 1) ^ 2) 0 (2 ^ k) = 2 ^ k * (3 * 9 ^ k + 2 * 4 ^ k - 5 * 6 ^ k)`,
   - For ALL `2 ≤ k` (`5 * 6 ^ k ≤ 3 * 9 ^ k`, avoiding `Nat` subtraction truncation at `k = 0, 1`):
     `10 * sumNat (fun x => dualParityWeight k (x + 1) ^ 2) 0 (2 ^ k) = 2 ^ k * (3 * 9 ^ k - 5 * 6 ^ k + 2 * 4 ^ k)`,
   formally certifying `σ²_k = (1/20)(1 - (4/9)^k) → 1/20 ≠ 1/12` and refuting the uniform Lebesgue
   Koksma–Weyl equidistribution heuristic. -/
theorem bernoulli_convolution_moments_exact (k : Nat) :
    2 * sumNat (fun x => dualParityWeight k (x + 1)) 0 (2 ^ k) =
      2 ^ k * (3 ^ k - 2 ^ k) ∧
    10 * sumNat (fun x => dualParityWeight k (x + 1) ^ 2) 0 (2 ^ k) + 5 * 2 ^ k * 6 ^ k =
      2 ^ k * (3 * 9 ^ k + 2 * 4 ^ k) ∧
    10 * sumNat (fun x => dualParityWeight k (x + 1) ^ 2) 0 (2 ^ k) =
      2 ^ k * (3 * 9 ^ k + 2 * 4 ^ k - 5 * 6 ^ k) ∧
    (2 ≤ k →
      10 * sumNat (fun x => dualParityWeight k (x + 1) ^ 2) 0 (2 ^ k) =
        2 ^ k * (3 * 9 ^ k - 5 * 6 ^ k + 2 * 4 ^ k)) := by
  have hsum_scale : ∀ (c : Nat) (f : Nat → Nat) (N : Nat),
      sumNat (fun x => c * f x) 0 N = c * sumNat f 0 N := by
    intro c f N
    induction N with
    | zero => simp [sumNat]
    | succ N ihN => simp only [sumNat, ihN, Nat.mul_add]
  have hsum_const : ∀ (c N : Nat), sumNat (fun _ => c) 0 N = N * c := by
    intro c N
    induction N with
    | zero => simp [sumNat]
    | succ N ihN => simp only [sumNat, ihN]; rw [Nat.add_mul, Nat.one_mul]
  -- Core subtraction-free polynomial induction:
  have hcore : ∀ n : Nat,
      2 * sumNat (fun x => dualParityWeight n (x + 1)) 0 (2 ^ n) + 4 ^ n = 6 ^ n ∧
      10 * sumNat (fun x => dualParityWeight n (x + 1) ^ 2) 0 (2 ^ n) + 5 * 12 ^ n =
        3 * 18 ^ n + 2 * 8 ^ n := by
    intro n
    induction n with
    | zero => simp [sumNat, dualParityWeight]
    | succ n ihn =>
      rcases ihn with ⟨ih1, ih2⟩
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      have hs1_pair : sumNat (fun x => dualParityWeight (n + 1) (x + 1)) 0 (2 ^ (n + 1)) =
          sumNat (fun x => 6 * dualParityWeight n (x + 1) + 2 ^ n) 0 (2 ^ n) := by
        rw [hpow, sumNat_add_len, sumNat_shift_start]
        have h2nd : sumNat (fun x => dualParityWeight (n + 1) (x + 2 ^ n + 1)) 0 (2 ^ n) =
            sumNat (fun x => dualParityWeight (n + 1) (x + 1 + 2 ^ n)) 0 (2 ^ n) := by
          apply sumNat_congr_window
          intro x _; congr 1; omega
        rw [h2nd, ← sumNat_pointwise_add]
        apply sumNat_congr_window
        intro x _
        exact (dualParityWeight_succ_pair n (0 + x + 1)).1
      have hs2_pair : sumNat (fun x => dualParityWeight (n + 1) (x + 1) ^ 2) 0 (2 ^ (n + 1)) =
          sumNat (fun x => 18 * dualParityWeight n (x + 1) ^ 2 +
            6 * 2 ^ n * dualParityWeight n (x + 1) + 4 ^ n) 0 (2 ^ n) := by
        rw [hpow, sumNat_add_len, sumNat_shift_start]
        have h2nd : sumNat (fun x => dualParityWeight (n + 1) (x + 2 ^ n + 1) ^ 2) 0 (2 ^ n) =
            sumNat (fun x => dualParityWeight (n + 1) (x + 1 + 2 ^ n) ^ 2) 0 (2 ^ n) := by
          apply sumNat_congr_window
          intro x _; congr 2; omega
        rw [h2nd, ← sumNat_pointwise_add]
        apply sumNat_congr_window
        intro x _
        exact (dualParityWeight_succ_pair n (0 + x + 1)).2
      have h24_eq : 2 ^ n * 2 ^ n = 4 ^ n := (Nat.mul_pow 2 2 n).symm
      have h24_8 : 2 ^ n * 4 ^ n = 8 ^ n := (Nat.mul_pow 2 4 n).symm
      have h26_12 : 2 ^ n * 6 ^ n = 12 ^ n := (Nat.mul_pow 2 6 n).symm
      constructor
      · rw [hs1_pair, sumNat_pointwise_add, hsum_scale, hsum_const, h24_eq]
        rw [Nat.pow_succ 4 n, Nat.pow_succ 6 n]
        omega
      · rw [hs2_pair, sumNat_pointwise_add, sumNat_pointwise_add,
          hsum_scale, hsum_scale, hsum_const, h24_8]
        rw [Nat.pow_succ 12 n, Nat.pow_succ 18 n, Nat.pow_succ 8 n]
        have hmul_ih1 : 2 ^ n * (2 * sumNat (fun x => dualParityWeight n (x + 1)) 0 (2 ^ n)) +
            8 ^ n = 12 ^ n := by
          have hm := congrArg (fun t => 2 ^ n * t) ih1
          rw [Nat.mul_add, h24_8, h26_12] at hm
          exact hm
        have h30 : 10 * (6 * 2 ^ n * sumNat (fun x => dualParityWeight n (x + 1)) 0 (2 ^ n)) =
            30 * (2 ^ n * (2 * sumNat (fun x => dualParityWeight n (x + 1)) 0 (2 ^ n))) := by
          let S := sumNat (fun x => dualParityWeight n (x + 1)) 0 (2 ^ n)
          calc 10 * (6 * 2 ^ n * S) = (10 * 6) * (2 ^ n * S) := by ac_rfl
            _ = (30 * 2) * (2 ^ n * S) := rfl
            _ = 30 * (2 ^ n * (2 * S)) := by ac_rfl
        rw [Nat.mul_add, Nat.mul_add, h30]
        omega
  rcases hcore k with ⟨hc1, hc2⟩
  have h4k : 4 ^ k = 2 ^ k * 2 ^ k := Nat.mul_pow 2 2 k
  have h6k : 6 ^ k = 2 ^ k * 3 ^ k := Nat.mul_pow 2 3 k
  have h8k : 8 ^ k = 2 ^ k * 4 ^ k := Nat.mul_pow 2 4 k
  have h12k : 12 ^ k = 2 ^ k * 6 ^ k := Nat.mul_pow 2 6 k
  have h18k : 18 ^ k = 2 ^ k * 9 ^ k := Nat.mul_pow 2 9 k
  have hm1 : 2 * sumNat (fun x => dualParityWeight k (x + 1)) 0 (2 ^ k) =
      2 ^ k * (3 ^ k - 2 ^ k) := by
    rw [h4k, h6k] at hc1
    rw [Nat.mul_sub_left_distrib]
    omega
  have hm2_add : 10 * sumNat (fun x => dualParityWeight k (x + 1) ^ 2) 0 (2 ^ k) +
      5 * 2 ^ k * 6 ^ k = 2 ^ k * (3 * 9 ^ k + 2 * 4 ^ k) := by
    rw [h12k, h18k, h8k] at hc2
    calc 10 * sumNat (fun x => dualParityWeight k (x + 1) ^ 2) 0 (2 ^ k) + 5 * 2 ^ k * 6 ^ k
        = 10 * sumNat (fun x => dualParityWeight k (x + 1) ^ 2) 0 (2 ^ k) + 5 * (2 ^ k * 6 ^ k) := by
            congr 1; ac_rfl
      _ = 3 * (2 ^ k * 9 ^ k) + 2 * (2 ^ k * 4 ^ k) := hc2
      _ = 2 ^ k * (3 * 9 ^ k) + 2 ^ k * (2 * 4 ^ k) := by congr 1 <;> ac_rfl
      _ = 2 ^ k * (3 * 9 ^ k + 2 * 4 ^ k) := (Nat.mul_add ..).symm
  have hm2_sub : 10 * sumNat (fun x => dualParityWeight k (x + 1) ^ 2) 0 (2 ^ k) =
      2 ^ k * (3 * 9 ^ k + 2 * 4 ^ k - 5 * 6 ^ k) := by
    rw [Nat.mul_sub_left_distrib]
    have h5 : 2 ^ k * (5 * 6 ^ k) = 5 * 2 ^ k * 6 ^ k := by ac_rfl
    rw [h5]
    omega
  refine ⟨hm1, hm2_add, hm2_sub, ?_⟩
  intro hk2
  have h56_le_39 : 5 * 6 ^ k ≤ 3 * 9 ^ k := by
    have hge : ∀ m : Nat, 5 * 6 ^ (m + 2) ≤ 3 * 9 ^ (m + 2) := by
      intro m
      induction m with
      | zero => decide
      | succ m ihm =>
        rw [Nat.pow_succ 6 (m + 2), Nat.pow_succ 9 (m + 2)]
        omega
    have hk_eq : k = (k - 2) + 2 := by omega
    rw [hk_eq]
    exact hge (k - 2)
  rw [hm2_sub]
  congr 1
  omega


end Antihydra.Obstructions
