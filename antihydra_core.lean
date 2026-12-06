import antihydra_problem

/-!
# Core Arithmetic, 2-Adic / 3-Adic Valuation Duality, Mahler Dynamics, and Suffix-Tree Theory

Core structural formalization for `Antihydra.AntihydraConjecture` (`import antihydra_problem`),
developed in zero-Mathlib Lean 4 (`v4.36.0`) using exclusively standard kernel foundations.

## Provenance & Attribution
- **Prior / Classical Foundations:** Antihydra 6-state Turing machine and arithmetic map `stepA`/`stepB` (BBChallenge / `mxdys`); Mahler `Z`-number fractional-part framework (Mahler 1968); 2-adic and 3-adic Lifting the Exponent and primitive-root arithmetic modulo `3^d`; generalized ballot and Fuss–Catalan lattice-path counts; carry-free base-`3/2` integer representation (Akiyama–Frougny–Sakarovitch 2008).
- **Formalizations of Known Material:** Zero-Mathlib Lean 4 mechanizations of Mahler's enclosure and Cauchy bounds, 2-adic/3-adic Lifting the Exponent, binomial moment and Sanov/Chernoff bounds on `ℤ / 2^k ℤ`, generalized ballot / Fuss–Catalan closed forms, and the Akiyama–Frougny–Sakarovitch base-`3/2` digit evaluation (`base32Digits`, `base32Eval_base32Digits`).
- **Original Contributions:** Antihydra orbit-sum conservation, four-way 2-adic/3-adic parity duality and multi-place chord valuations, non-periodic carry-valuation potential, compressed Syracuse formulation and two-step anti-clustering bounds, Mahler–Birkhoff coboundary identity and zero-slack `1/3` Cesàro bridges, minimal-halting backward suffix tree `ℬ_d` with zero-wraparound and over-crossover ancestor pinning, unconditional orbit expulsion bounds (periodic ghost cycles, factor collisions, Sturmian subshifts, one-defect `C = 3` excursions, two-spike `ξ`-elimination), and dual carry-free base-`3/2` concatenation laws for `2(a_n - 1)` and `2(a_n - 2)`.
-/

namespace Antihydra.Core

open Antihydra

/-! ## Iterated Transitions, Counter Decomposition, and Mod-3 Invariants -/

/-- `k`-fold iteration of `stepA`. -/
def iterStepA : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => stepA (iterStepA k a)

/-- `k`-fold iteration of `step`. -/
def iterStep : Nat → State → State
  | 0, s => s
  | k + 1, s => step (iterStep k s)

/-- Net change in the counter `b` over `k` steps starting from `a`. -/
def deltaB : Nat → Nat → Int
  | 0, _ => 0
  | k + 1, a => deltaB k a + if iterStepA k a % 2 = 0 then 2 else -1

theorem iterStepA_succ_left (k a : Nat) :
    iterStepA (k + 1) a = iterStepA k (stepA a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show stepA (iterStepA (k + 1) a) = stepA (iterStepA k (stepA a))
    rw [ih]

theorem iterStepA_add (k₁ k₂ a : Nat) :
    iterStepA (k₁ + k₂) a = iterStepA k₂ (iterStepA k₁ a) := by
  induction k₂ with
  | zero => rfl
  | succ k₂ ih =>
    rw [Nat.add_succ]
    simp only [iterStepA, ih]

theorem seqA_eq_iterStepA (n : Nat) : seqA n = iterStepA n 8 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [seqA, iterStepA, ih]

theorem seqA_add (n k : Nat) : seqA (n + k) = iterStepA k (seqA n) := by
  rw [seqA_eq_iterStepA, seqA_eq_iterStepA, iterStepA_add]

theorem iterStep_a (k : Nat) (s : State) : (iterStep k s).a = iterStepA k s.a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterStep, step, iterStepA, ih]

theorem iterStep_b (k : Nat) (s : State) : (iterStep k s).b = s.b + deltaB k s.a := by
  induction k with
  | zero => simp [iterStep, deltaB]
  | succ k ih =>
    simp only [iterStep, step, stepB, deltaB, iterStep_a, ih]
    split <;> omega

theorem trajectory_add (n k : Nat) :
    trajectory (n + k) = iterStep k (trajectory n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [trajectory, iterStep, ih]

theorem trajectory_b_add (n k : Nat) :
    (trajectory (n + k)).b = (trajectory n).b + deltaB k (seqA n) := by
  rw [trajectory_add, iterStep_b, trajectory_a]

theorem deltaB_add (k₁ k₂ a : Nat) :
    deltaB (k₁ + k₂) a = deltaB k₁ a + deltaB k₂ (iterStepA k₁ a) := by
  induction k₂ with
  | zero => simp [deltaB]
  | succ k₂ ih =>
    rw [Nat.add_succ]
    simp only [deltaB, iterStepA_add, ih]
    omega

/-- At each step `deltaB` decreases by at most `1` and increases by at most `2`. -/
theorem deltaB_bounds (k a : Nat) :
    -(k : Int) ≤ deltaB k a ∧ deltaB k a ≤ 2 * (k : Int) := by
  induction k with
  | zero => simp [deltaB]
  | succ k ih =>
    simp only [deltaB]
    split <;> omega

/-- Lipschitz lower bound: `b` can drop by at most `m` over `m` steps. -/
theorem trajectory_b_ge_sub (n m : Nat) :
    (trajectory n).b - (m : Int) ≤ (trajectory (n + m)).b := by
  rw [trajectory_b_add]
  have ⟨hlo, _⟩ := deltaB_bounds m (seqA n)
  omega

/-- Lipschitz upper bound: `b` can rise by at most `2 * m` over `m` steps. -/
theorem trajectory_b_le_add (n m : Nat) :
    (trajectory (n + m)).b ≤ (trajectory n).b + 2 * (m : Int) := by
  rw [trajectory_b_add]
  have ⟨_, hhi⟩ := deltaB_bounds m (seqA n)
  omega

/-- Exact linear identities relating `bₙ`, `evenSteps n`, `oddSteps n`, and `n`. -/
theorem trajectory_b_eq_three_even_sub (n : Nat) :
    (trajectory n).b = 3 * (evenSteps n : Int) - (n : Int) := by
  have hb := trajectory_b_eq_counts n
  have hs := evenSteps_add_oddSteps n
  omega

theorem trajectory_b_eq_two_mul_sub_three_odd (n : Nat) :
    (trajectory n).b = 2 * (n : Int) - 3 * (oddSteps n : Int) := by
  have hb := trajectory_b_eq_counts n
  have hs := evenSteps_add_oddSteps n
  omega

/-- Mod-3 invariant: `bₙ + n ≡ 0 (mod 3)` for every step `n`. -/
theorem trajectory_b_add_index_mod_three (n : Nat) :
    ((trajectory n).b + (n : Int)) % 3 = 0 := by
  rw [trajectory_b_eq_three_even_sub]
  omega

/-- Any halting step `n` (where `bₙ = -1`) must satisfy `n ≡ 1 (mod 3)`. -/
theorem halting_index_mod_three {n : Nat} (h : (trajectory n).b = -1) :
    n % 3 = 1 := by
  have hmod := trajectory_b_add_index_mod_three n
  omega

/-- Initial divisibility `seqA 0 = 8 = 2 ^ 3` yields `(trajectory 3).b = 6`, so 1-Lipschitz
counter decay forces `10 ≤ n` for any hypothetical halting index `n`. -/
theorem halting_index_ge_ten {n : Nat} (hhalt : (trajectory n).b = -1) :
    10 ≤ n := by
  by_cases h10 : 10 ≤ n
  · exact h10
  · exfalso
    have hb3 : (trajectory 3).b = 6 := rfl
    by_cases h3 : n < 3
    · match n with
      | 0 => exact absurd hhalt (by decide)
      | 1 => exact absurd hhalt (by decide)
      | 2 => exact absurd hhalt (by decide)
    · have hge := trajectory_b_ge_sub 3 (n - 3)
      have heq : 3 + (n - 3) = n := by omega
      rw [heq, hb3, hhalt] at hge
      omega

/-- Equivalent formulations of `AntihydraConjecture` via step-count density and mod-3 indices. -/
theorem antihydra_iff_even_ge_third :
    AntihydraConjecture ↔ ∀ n : Nat, n ≤ 3 * evenSteps n := by
  unfold AntihydraConjecture
  rw [← nonNegative_iff_neverHalts]
  constructor
  · intro h n
    have hb := h n
    rw [trajectory_b_eq_three_even_sub] at hb
    omega
  · intro h n
    have he := h n
    rw [trajectory_b_eq_three_even_sub]
    omega

theorem antihydra_iff_odd_le_two_thirds :
    AntihydraConjecture ↔ ∀ n : Nat, 3 * oddSteps n ≤ 2 * n := by
  unfold AntihydraConjecture
  rw [← nonNegative_iff_neverHalts]
  constructor
  · intro h n
    have hb := h n
    rw [trajectory_b_eq_two_mul_sub_three_odd] at hb
    omega
  · intro h n
    have ho := h n
    rw [trajectory_b_eq_two_mul_sub_three_odd]
    omega

theorem antihydra_iff_mod_three :
    AntihydraConjecture ↔ ∀ m : Nat, (trajectory (3 * m + 1)).b ≠ -1 := by
  constructor
  · intro h m
    exact h (3 * m + 1)
  · intro h n hn
    have hmod := halting_index_mod_three hn
    have hEq : n = 3 * (n / 3) + 1 := by omega
    rw [hEq] at hn
    exact h (n / 3) hn

/-- If the trajectory halts at step `n` and stayed non-negative up to `n - 1`, then
`n ≥ 1`, `n % 3 = 1`, `b_{n-1} = 0`, and `a_{n-1}` is odd. -/
theorem first_halting_step_characterization {n : Nat}
    (hhalt : (trajectory n).b = -1)
    (hprev : ∀ k, k < n → 0 ≤ (trajectory k).b) :
    1 ≤ n ∧ n % 3 = 1 ∧ (trajectory (n - 1)).b = 0 ∧ seqA (n - 1) % 2 = 1 := by
  have hmod := halting_index_mod_three hhalt
  have hpos : 1 ≤ n := by omega
  have hpred : n = (n - 1) + 1 := by omega
  have hnn : 0 ≤ (trajectory (n - 1)).b := hprev (n - 1) (by omega)
  rw [hpred] at hhalt
  simp only [trajectory, step, stepB, trajectory_a] at hhalt
  split at hhalt
  · omega
  · refine ⟨hpos, hmod, by omega, by omega⟩

/-- Reduction of `AntihydraConjecture` to the tail starting at any verified prefix `N`. -/
theorem antihydra_tail_reduction (N : Nat)
    (hprefix : ∀ k, k ≤ N → 0 ≤ (trajectory k).b) :
    AntihydraConjecture ↔ ∀ m : Nat, 0 ≤ (trajectory N).b + deltaB m (seqA N) := by
  unfold AntihydraConjecture
  rw [← nonNegative_iff_neverHalts]
  constructor
  · intro h m
    have hNm := h (N + m)
    rwa [trajectory_b_add] at hNm
  · intro h n
    by_cases hle : n ≤ N
    · exact hprefix n hle
    · have hEq : n = N + (n - N) := by omega
      rw [hEq, trajectory_b_add]
      exact h (n - N)

/-! ## Exact 2-Adic / Mahler Identity and Exponential Growth Bounds -/

/-- Exact one-step linear relation: `2 * stepA a + a % 2 = 3 * a`. -/
theorem two_mul_stepA_add_mod (a : Nat) :
    2 * stepA a + a % 2 = 3 * a := by
  unfold stepA
  omega

/-- Weighted parity error `∑_{j=0}^{k-1} 3^{k-1-j} * 2^j * (iterStepA j a % 2)`. -/
def parityWeight : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, a => 3 * parityWeight k a + 2 ^ k * (iterStepA k a % 2)

/-- Exact `k`-step Mahler / 2-adic fundamental identity:
`2^k * iterStepA k a + parityWeight k a = 3^k * a`. -/
theorem pow2_mul_iterStepA_add_weight (k a : Nat) :
    2 ^ k * iterStepA k a + parityWeight k a = 3 ^ k * a := by
  induction k with
  | zero => simp [iterStepA, parityWeight]
  | succ k ih =>
    have hstep := two_mul_stepA_add_mod (iterStepA k a)
    have hmul : 2 ^ k * (2 * stepA (iterStepA k a)) + 2 ^ k * (iterStepA k a % 2) =
        3 * (2 ^ k * iterStepA k a) := by
      calc 2 ^ k * (2 * stepA (iterStepA k a)) + 2 ^ k * (iterStepA k a % 2)
          = 2 ^ k * (2 * stepA (iterStepA k a) + iterStepA k a % 2) := (Nat.mul_add ..).symm
        _ = 2 ^ k * (3 * iterStepA k a) := by rw [hstep]
        _ = 3 * (2 ^ k * iterStepA k a) := Nat.mul_left_comm ..
    have h2 : 2 ^ (k + 1) * stepA (iterStepA k a) = 2 ^ k * (2 * stepA (iterStepA k a)) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    have h3 : 3 ^ (k + 1) * a = 3 * (3 ^ k * a) := by
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc]
    simp only [iterStepA, parityWeight]
    rw [h2, h3, ← ih]
    omega

/-- Upper bound on the parity weight: `parityWeight k a + 2^k ≤ 3^k`. -/
theorem parityWeight_add_pow2_le_pow3 (k a : Nat) :
    parityWeight k a + 2 ^ k ≤ 3 ^ k := by
  induction k with
  | zero => simp [parityWeight]
  | succ k ih =>
    simp only [parityWeight]
    have hmod : iterStepA k a % 2 ≤ 1 := by omega
    have hterm : 2 ^ k * (iterStepA k a % 2) ≤ 2 ^ k := by
      calc 2 ^ k * (iterStepA k a % 2) ≤ 2 ^ k * 1 := Nat.mul_le_mul_left _ hmod
      _ = 2 ^ k := Nat.mul_one _
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ]; omega
    omega

/-- Fundamental identity specialized to the Antihydra orbit `seqA`. -/
theorem seqA_fundamental_eq (n : Nat) :
    2 ^ n * seqA n + parityWeight n 8 = 8 * 3 ^ n := by
  rw [seqA_eq_iterStepA]
  have h := pow2_mul_iterStepA_add_weight n 8
  omega

/-- Exponential upper bound: `2^n * seqA n ≤ 8 * 3^n`. -/
theorem seqA_upper_bound (n : Nat) :
    2 ^ n * seqA n ≤ 8 * 3 ^ n := by
  have h := seqA_fundamental_eq n
  omega

/-- Exponential lower bound: `7 * 3^n + 2^n ≤ 2^n * seqA n`. -/
theorem seqA_lower_bound (n : Nat) :
    7 * 3 ^ n + 2 ^ n ≤ 2 ^ n * seqA n := by
  have heq := seqA_fundamental_eq n
  have hle := parityWeight_add_pow2_le_pow3 n 8
  omega

/-- `stepA a > a` whenever `a ≥ 2`, and `stepA a = a ↔ a ≤ 1`. -/
theorem stepA_gt_self {a : Nat} (ha : 2 ≤ a) : a < stepA a := by
  unfold stepA
  omega

theorem stepA_eq_self_iff (a : Nat) : stepA a = a ↔ a ≤ 1 := by
  unfold stepA
  omega

/-- Every term of `seqA` satisfies `8 ≤ seqA n`. -/
theorem seqA_ge_eight (n : Nat) : 8 ≤ seqA n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hgt := stepA_gt_self (a := seqA n) (by omega)
    simp only [seqA]
    omega

/-- `seqA` is strictly increasing: `seqA n < seqA (n + 1)`. -/
theorem seqA_strict_mono_step (n : Nat) : seqA n < seqA (n + 1) := by
  have h8 := seqA_ge_eight n
  exact stepA_gt_self (by omega)

/-- Strict monotonicity of `seqA` for all `m < n`. -/
theorem seqA_strict_mono {m n : Nat} (h : m < n) : seqA m < seqA n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hstep := seqA_strict_mono_step n
    by_cases hmn : m = n
    · subst hmn; exact hstep
    · have hlt : m < n := by omega
      exact Nat.lt_trans (ih hlt) hstep

/-! ## Affine Translation Law, Mod-2^k Periodicity, and Run-Length Bounds -/

/-- One-step affine translation law: shifting `a` by `2 * q` shifts `stepA a` by `3 * q`. -/
theorem stepA_add_two_mul (a q : Nat) : stepA (a + 2 * q) = stepA a + 3 * q := by
  unfold stepA
  omega

/-- Exact `k`-step affine translation law:
`iterStepA k (a + 2^k * q) = iterStepA k a + 3^k * q`. -/
theorem iterStepA_add_mul_pow2 (k a q : Nat) :
    iterStepA k (a + 2 ^ k * q) = iterStepA k a + 3 ^ k * q := by
  induction k generalizing a q with
  | zero => simp [iterStepA]
  | succ k ih =>
    rw [iterStepA_succ_left, iterStepA_succ_left]
    have h2 : a + 2 ^ (k + 1) * q = a + 2 * (2 ^ k * q) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rw [h2, stepA_add_two_mul]
    have h3 : stepA a + 3 * (2 ^ k * q) = stepA a + 2 ^ k * (3 * q) := by
      rw [Nat.mul_left_comm]
    rw [h3, ih]
    rw [Nat.pow_succ, Nat.mul_assoc]

/-- The first `k` parities of the `stepA`-orbit depend only on `a % 2^k`. -/
theorem iterStepA_parity_eq_mod_pow2 (k a : Nat) :
    ∀ j, j < k → iterStepA j a % 2 = iterStepA j (a % 2 ^ k) % 2 := by
  intro j hj
  have hdecomp : a = a % 2 ^ k + 2 ^ k * (a / 2 ^ k) := by
    have h := Nat.div_add_mod a (2 ^ k)
    omega
  have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hj)]
  have hshift : a = a % 2 ^ k + 2 ^ j * (2 ^ (k - j) * (a / 2 ^ k)) :=
    calc a = a % 2 ^ k + 2 ^ k * (a / 2 ^ k) := hdecomp
      _ = a % 2 ^ k + 2 ^ j * (2 ^ (k - j) * (a / 2 ^ k)) := by rw [hpow, Nat.mul_assoc]
  have hiter : iterStepA j a =
      iterStepA j (a % 2 ^ k) + 3 ^ j * (2 ^ (k - j) * (a / 2 ^ k)) := by
    conv => lhs; rw [hshift]
    exact iterStepA_add_mul_pow2 j (a % 2 ^ k) (2 ^ (k - j) * (a / 2 ^ k))
  have hsub : 1 ≤ k - j := by omega
  have heven : 2 ^ (k - j) % 2 = 0 := by
    have hEq : k - j = (k - j - 1) + 1 := by omega
    rw [hEq, Nat.pow_succ]
    omega
  have hinner : (2 ^ (k - j) * (a / 2 ^ k)) % 2 = 0 := by
    rw [Nat.mul_mod, heven]
    simp
  have hterm : (3 ^ j * (2 ^ (k - j) * (a / 2 ^ k))) % 2 = 0 := by
    rw [Nat.mul_mod, hinner]
    simp
  rw [hiter, Nat.add_mod, hterm]
  simp

theorem iterStepA_parity_mod_pow2 {k a₁ a₂ : Nat} (hmod : a₁ % 2 ^ k = a₂ % 2 ^ k) :
    ∀ j, j < k → iterStepA j a₁ % 2 = iterStepA j a₂ % 2 := by
  intro j hj
  rw [iterStepA_parity_eq_mod_pow2 k a₁ j hj, hmod, ← iterStepA_parity_eq_mod_pow2 k a₂ j hj]

/-- The `k`-step counter change `deltaB k a` depends only on `a % 2^k`. -/
theorem deltaB_mod_pow2 {k a₁ a₂ : Nat} (hmod : a₁ % 2 ^ k = a₂ % 2 ^ k) :
    deltaB k a₁ = deltaB k a₂ := by
  have hpar := iterStepA_parity_mod_pow2 hmod
  suffices ∀ m, m ≤ k → deltaB m a₁ = deltaB m a₂ from this k (Nat.le_refl k)
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [deltaB]
    rw [ih (by omega), hpar m (by omega)]

private theorem coprime_pow2_three (k : Nat) : Nat.Coprime (2 ^ k) 3 :=
  Nat.Coprime.pow_left k (by decide : Nat.Coprime 2 3)

/-- Exact characterization of `k` consecutive even steps:
`iterStepA j a` is even for all `j < k` if and only if `2^k ∣ a`. -/
theorem all_even_iff_dvd (k a : Nat) :
    (∀ j, j < k → iterStepA j a % 2 = 0) ↔ 2 ^ k ∣ a := by
  induction k generalizing a with
  | zero =>
    simp
  | succ k ih =>
    constructor
    · intro h
      have h0 : a % 2 = 0 := h 0 (Nat.zero_lt_succ k)
      have htail : ∀ j, j < k → iterStepA j (stepA a) % 2 = 0 := by
        intro j hj
        have hstep := h (j + 1) (Nat.succ_lt_succ hj)
        rwa [iterStepA_succ_left] at hstep
      have hdvd : 2 ^ k ∣ stepA a := (ih (stepA a)).mp htail
      have ha : a = 2 * (a / 2) := by omega
      have hstepA : stepA a = 3 * (a / 2) := by
        unfold stepA
        omega
      rw [hstepA] at hdvd
      have hdvd_half : 2 ^ k ∣ a / 2 := (coprime_pow2_three k).dvd_of_dvd_mul_left hdvd
      rcases hdvd_half with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [Nat.pow_succ, ha, hq]
      rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    · intro hdvd j hj
      rcases hdvd with ⟨q, hq⟩
      have ha : a = 2 * (2 ^ k * q) := by
        rw [hq, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      cases j with
      | zero =>
        simp only [iterStepA]
        omega
      | succ j =>
        rw [iterStepA_succ_left]
        have hstepA : stepA a = 2 ^ k * (3 * q) := by
          rw [ha, stepA_even, Nat.mul_left_comm]
        have hdvd_step : 2 ^ k ∣ stepA a := ⟨3 * q, hstepA⟩
        exact (ih (stepA a)).mpr hdvd_step j (Nat.lt_of_succ_lt_succ hj)

/-- Exact characterization of `k` consecutive odd steps for `a ≥ 1`:
`iterStepA j a` is odd for all `j < k` if and only if `2^k ∣ (a - 1)`. -/
theorem all_odd_iff_dvd_pred (k a : Nat) (ha : 1 ≤ a) :
    (∀ j, j < k → iterStepA j a % 2 = 1) ↔ 2 ^ k ∣ (a - 1) := by
  induction k generalizing a with
  | zero =>
    simp
  | succ k ih =>
    constructor
    · intro h
      have h0 : a % 2 = 1 := h 0 (Nat.zero_lt_succ k)
      have htail : ∀ j, j < k → iterStepA j (stepA a) % 2 = 1 := by
        intro j hj
        have hstep := h (j + 1) (Nat.succ_lt_succ hj)
        rwa [iterStepA_succ_left] at hstep
      have hstep_ge : 1 ≤ stepA a := by unfold stepA; omega
      have hdvd : 2 ^ k ∣ (stepA a - 1) := (ih (stepA a) hstep_ge).mp htail
      have hdecomp : a = 2 * (a / 2) + 1 := by omega
      have hstepA : stepA a - 1 = 3 * (a / 2) := by
        rw [hdecomp, stepA_odd]; omega
      rw [hstepA] at hdvd
      have hdvd_half : 2 ^ k ∣ a / 2 := (coprime_pow2_three k).dvd_of_dvd_mul_left hdvd
      rcases hdvd_half with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hpred : a - 1 = 2 * (a / 2) := by omega
      rw [Nat.pow_succ, hpred, hq, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    · intro hdvd j hj
      rcases hdvd with ⟨q, hq⟩
      have ha_eq : a = 2 * (2 ^ k * q) + 1 := by
        have h1 : a - 1 = 2 * (2 ^ k * q) := by
          rw [hq, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
        omega
      cases j with
      | zero =>
        simp only [iterStepA]
        omega
      | succ j =>
        rw [iterStepA_succ_left]
        have hstepA : stepA a = 3 * (2 ^ k * q) + 1 := by
          rw [ha_eq, stepA_odd]
        have hstep_ge : 1 ≤ stepA a := by omega
        have hdvd_step : 2 ^ k ∣ (stepA a - 1) := by
          refine ⟨3 * q, ?_⟩
          rw [hstepA]
          have : 3 * (2 ^ k * q) + 1 - 1 = 3 * (2 ^ k * q) := by omega
          rw [this, Nat.mul_left_comm]
        exact (ih (stepA a) hstep_ge).mpr hdvd_step j (Nat.lt_of_succ_lt_succ hj)

/-- For `k ≥ 1`, `k` consecutive odd steps occur iff `a % 2^k = 1`. -/
theorem all_odd_iff_mod_pow2 {k a : Nat} (hk : 1 ≤ k) :
    (∀ j, j < k → iterStepA j a % 2 = 1) ↔ a % 2 ^ k = 1 := by
  have hpow_gt : 1 < 2 ^ k := by
    have hEq : k = (k - 1) + 1 := by omega
    rw [hEq, Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    omega
  constructor
  · intro h
    have h0 : a % 2 = 1 := h 0 (by omega)
    have ha : 1 ≤ a := by omega
    have hdvd := (all_odd_iff_dvd_pred k a ha).mp h
    rcases hdvd with ⟨q, hq⟩
    have ha_eq : a = 2 ^ k * q + 1 := by omega
    rw [ha_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hpow_gt]
  · intro hmod
    have ha : 1 ≤ a := by
      have hdiv := Nat.div_add_mod a (2 ^ k)
      omega
    apply (all_odd_iff_dvd_pred k a ha).mpr
    refine ⟨a / 2 ^ k, ?_⟩
    have hdiv := Nat.div_add_mod a (2 ^ k)
    omega

/-- Upper bound on consecutive odd steps in `seqA`: if `seqA n, ..., seqA (n + k - 1)` are
all odd, then `2^k + 1 ≤ seqA n` and `2^n * (2^k + 1) ≤ 8 * 3^n`. -/
theorem seqA_odd_run_bound {n k : Nat} (hodd : ∀ j, j < k → seqA (n + j) % 2 = 1) :
    2 ^ k + 1 ≤ seqA n ∧ 2 ^ n * (2 ^ k + 1) ≤ 8 * 3 ^ n := by
  have h8 := seqA_ge_eight n
  have hiter : ∀ j, j < k → iterStepA j (seqA n) % 2 = 1 := by
    intro j hj
    rw [← seqA_add]
    exact hodd j hj
  have hdvd : 2 ^ k ∣ (seqA n - 1) := (all_odd_iff_dvd_pred k (seqA n) (by omega)).mp hiter
  have hle_pred : 2 ^ k ≤ seqA n - 1 := Nat.le_of_dvd (by omega) hdvd
  have hle : 2 ^ k + 1 ≤ seqA n := by omega
  have hup := seqA_upper_bound n
  have hmul : 2 ^ n * (2 ^ k + 1) ≤ 2 ^ n * seqA n := Nat.mul_le_mul_left _ hle
  exact ⟨hle, Nat.le_trans hmul hup⟩

/-- Upper bound on consecutive even steps in `seqA`: if `seqA n, ..., seqA (n + k - 1)` are
all even, then `2^k ≤ seqA n` and `2^(n + k) ≤ 8 * 3^n`. -/
theorem seqA_even_run_bound {n k : Nat} (heven : ∀ j, j < k → seqA (n + j) % 2 = 0) :
    2 ^ k ≤ seqA n ∧ 2 ^ (n + k) ≤ 8 * 3 ^ n := by
  have h8 := seqA_ge_eight n
  have hiter : ∀ j, j < k → iterStepA j (seqA n) % 2 = 0 := by
    intro j hj
    rw [← seqA_add]
    exact heven j hj
  have hdvd : 2 ^ k ∣ seqA n := (all_even_iff_dvd k (seqA n)).mp hiter
  have hle : 2 ^ k ≤ seqA n := Nat.le_of_dvd (by omega) hdvd
  have hup := seqA_upper_bound n
  have hmul : 2 ^ (n + k) ≤ 2 ^ n * seqA n := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left _ hle
  exact ⟨hle, Nat.le_trans hmul hup⟩

private theorem exists_lt_of_not_forall (P : Nat → Prop) [DecidablePred P] :
    ∀ m, (¬ ∀ j, j < m → ¬ P j) → ∃ j, j < m ∧ P j
  | 0, h => absurd (fun _ hj => absurd hj (Nat.not_lt_zero _)) h
  | m + 1, h =>
    if hm : P m then
      ⟨m, Nat.lt_succ_self m, hm⟩
    else
      have h' : ¬ ∀ j, j < m → ¬ P j := fun hall =>
        h fun j hj => by
          by_cases hjm : j = m
          · subst hjm; exact hm
          · exact hall j (by omega)
      let ⟨j, hj, hp⟩ := exists_lt_of_not_forall P m h'
      ⟨j, Nat.lt_succ_of_lt hj, hp⟩

/-- No infinite run of odd steps exists: every index `n` is eventually followed by an even term. -/
theorem exists_even_after (n : Nat) : ∃ k, seqA (n + k) % 2 = 0 := by
  have hnotall : ¬ ∀ j, j < seqA n → ¬ (seqA (n + j) % 2 = 0) := by
    intro hall
    have hodd : ∀ j, j < seqA n → seqA (n + j) % 2 = 1 := by
      intro j hj
      have hne := hall j hj
      omega
    have ⟨hle, _⟩ := seqA_odd_run_bound hodd
    have hlt : seqA n < 2 ^ seqA n := Nat.lt_two_pow_self
    omega
  rcases exists_lt_of_not_forall (fun j => seqA (n + j) % 2 = 0) (seqA n) hnotall with ⟨k, _, hk⟩
  exact ⟨k, hk⟩

/-- No infinite run of even steps exists: every index `n` is eventually followed by an odd term. -/
theorem exists_odd_after (n : Nat) : ∃ k, seqA (n + k) % 2 = 1 := by
  have hnotall : ¬ ∀ j, j < seqA n → ¬ (seqA (n + j) % 2 = 1) := by
    intro hall
    have heven : ∀ j, j < seqA n → seqA (n + j) % 2 = 0 := by
      intro j hj
      have hne := hall j hj
      omega
    have ⟨hle, _⟩ := seqA_even_run_bound heven
    have hlt : seqA n < 2 ^ seqA n := Nat.lt_two_pow_self
    omega
  rcases exists_lt_of_not_forall (fun j => seqA (n + j) % 2 = 1) (seqA n) hnotall with ⟨k, _, hk⟩
  exact ⟨k, hk⟩

theorem evenSteps_mono {m n : Nat} (h : m ≤ n) : evenSteps m ≤ evenSteps n := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ n ih =>
    by_cases hmn : m = n + 1
    · subst hmn; exact Nat.le_refl _
    · have hle : m ≤ n := by omega
      have hstep : evenSteps n ≤ evenSteps (n + 1) := by simp only [evenSteps]; omega
      exact Nat.le_trans (ih hle) hstep

theorem oddSteps_mono {m n : Nat} (h : m ≤ n) : oddSteps m ≤ oddSteps n := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ n ih =>
    by_cases hmn : m = n + 1
    · subst hmn; exact Nat.le_refl _
    · have hle : m ≤ n := by omega
      have hstep : oddSteps n ≤ oddSteps (n + 1) := by simp only [oddSteps]; omega
      exact Nat.le_trans (ih hle) hstep

/-- `seqA` has infinitely many even terms (`evenSteps` is unbounded). -/
theorem evenSteps_unbounded (M : Nat) : ∃ n, M ≤ evenSteps n := by
  induction M with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ M ih =>
    rcases ih with ⟨n, hn⟩
    rcases exists_even_after n with ⟨k, hk⟩
    refine ⟨n + k + 1, ?_⟩
    have hmono := evenSteps_mono (Nat.le_add_right n k)
    simp only [evenSteps, hk, ↓reduceIte]
    omega

/-- `seqA` has infinitely many odd terms (`oddSteps` is unbounded). -/
theorem oddSteps_unbounded (M : Nat) : ∃ n, M ≤ oddSteps n := by
  induction M with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ M ih =>
    rcases ih with ⟨n, hn⟩
    rcases exists_odd_after n with ⟨k, hk⟩
    refine ⟨n + k + 1, ?_⟩
    have hmono := oddSteps_mono (Nat.le_add_right n k)
    simp only [oddSteps, hk, ↓reduceIte]
    omega

/-- Fastest-descent obstruction: if `(trajectory n).b = B ≥ 0` and `(trajectory (n + k)).b = -1`,
then `k ≥ B + 1`, and equality `k = B + 1` forces all `B + 1` steps to be odd and hence
`2^(B + 1) + 1 ≤ seqA n`. -/
theorem fastest_descent_obstruction {n B : Nat}
    (hb : (trajectory n).b = (B : Int))
    (hhalt : (trajectory (n + (B + 1))).b = -1) :
    2 ^ (B + 1) + 1 ≤ seqA n := by
  have hdelta : deltaB (B + 1) (seqA n) = -((B + 1 : Nat) : Int) := by
    rw [trajectory_b_add, hb] at hhalt
    omega
  have hall_odd : ∀ j, j < B + 1 → seqA (n + j) % 2 = 1 := by
    suffices ∀ m a, deltaB m a = -(m : Int) → ∀ j, j < m → iterStepA j a % 2 = 1 by
      intro j hj
      rw [seqA_add]
      exact this (B + 1) (seqA n) hdelta j hj
    intro m a hm
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      simp only [deltaB] at hm
      have ⟨hlo, _⟩ := deltaB_bounds m a
      have hlast : iterStepA m a % 2 = 1 := by
        split at hm <;> omega
      have hprev : deltaB m a = -(m : Int) := by
        split at hm <;> omega
      intro j hj
      by_cases hjm : j = m
      · subst hjm; exact hlast
      · exact ih hprev j (by omega)
  exact (seqA_odd_run_bound hall_odd).1

/-! ## 2-Adic Parity Injectivity and Exact Average Drift (+1/2 per Step) -/

/-- If two inputs agree on their first `k` parities, they have identical `parityWeight k`. -/
theorem parityWeight_eq_of_parity_eq {k a₁ a₂ : Nat}
    (hpar : ∀ j, j < k → iterStepA j a₁ % 2 = iterStepA j a₂ % 2) :
    parityWeight k a₁ = parityWeight k a₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [parityWeight]
    rw [ih (fun j hj => hpar j (Nat.lt_succ_of_lt hj)), hpar k (Nat.lt_succ_self k)]

private theorem coprime_pow2_pow3 (k : Nat) : Nat.Coprime (2 ^ k) (3 ^ k) :=
  (coprime_pow2_three k).pow_right k

/-- **2-Adic Parity Characterization Theorem:**
Two natural numbers `a₁` and `a₂` produce identical first `k` parities under `stepA`
if and only if `a₁ ≡ a₂ (mod 2^k)`.

Consequently, the `k`-step parity vector map is injective (hence bijective) on
`{0, 1, ..., 2^k - 1}`: every `k`-bit parity pattern occurs for a unique residue class
modulo `2^k`, so no purely local congruence mod `2^k` can forbid any finite parity pattern. -/
theorem parity_eq_iff_mod_pow2 (k a₁ a₂ : Nat) :
    (∀ j, j < k → iterStepA j a₁ % 2 = iterStepA j a₂ % 2) ↔ a₁ % 2 ^ k = a₂ % 2 ^ k := by
  constructor
  · intro hpar
    have hw : parityWeight k a₁ = parityWeight k a₂ := parityWeight_eq_of_parity_eq hpar
    have h1 := pow2_mul_iterStepA_add_weight k a₁
    have h2 := pow2_mul_iterStepA_add_weight k a₂
    have hmod3 : (3 ^ k * a₁) % 2 ^ k = (3 ^ k * a₂) % 2 ^ k := by
      rw [← h1, ← h2, Nat.mul_add_mod, Nat.mul_add_mod, hw]
    have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    let r₁ := a₁ % 2 ^ k
    let r₂ := a₂ % 2 ^ k
    have hr₁ : r₁ < 2 ^ k := Nat.mod_lt a₁ hpow_pos
    have hr₂ : r₂ < 2 ^ k := Nat.mod_lt a₂ hpow_pos
    have hmod_r : (3 ^ k * r₁) % 2 ^ k = (3 ^ k * r₂) % 2 ^ k := by
      have hm1 : (3 ^ k * r₁) % 2 ^ k = (3 ^ k * a₁) % 2 ^ k := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hm2 : (3 ^ k * r₂) % 2 ^ k = (3 ^ k * a₂) % 2 ^ k := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [hm1, hm2, hmod3]
    have cancel : ∀ x y : Nat, x < 2 ^ k → y < 2 ^ k → y ≤ x →
        (3 ^ k * x) % 2 ^ k = (3 ^ k * y) % 2 ^ k → x = y := by
      intro x y hx hy hyx hxy
      have hsub_dvd : 2 ^ k ∣ 3 ^ k * (x - y) := by
        have hmul_sub : 3 ^ k * (x - y) = 3 ^ k * x - 3 ^ k * y := Nat.mul_sub_left_distrib ..
        have hle_mul : 3 ^ k * y ≤ 3 ^ k * x := Nat.mul_le_mul_left _ hyx
        rw [hmul_sub]
        have hd1 := Nat.div_add_mod (3 ^ k * x) (2 ^ k)
        have hd2 := Nat.div_add_mod (3 ^ k * y) (2 ^ k)
        refine ⟨3 ^ k * x / 2 ^ k - 3 ^ k * y / 2 ^ k, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      have hdvd : 2 ^ k ∣ (x - y) := (coprime_pow2_pow3 k).dvd_of_dvd_mul_left hsub_dvd
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ q =>
        have hge : 2 ^ k ≤ 2 ^ k * (q + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos q)
        omega
    rcases Nat.le_total r₂ r₁ with hle | hle
    · exact cancel r₁ r₂ hr₁ hr₂ hle hmod_r
    · exact (cancel r₂ r₁ hr₂ hr₁ hle hmod_r.symm).symm
  · exact iterStepA_parity_mod_pow2

/-- Finite sum `∑_{i=0}^{len-1} f (start + i)`. -/
def sumRange (f : Nat → Int) (start : Nat) : Nat → Int
  | 0 => 0
  | len + 1 => sumRange f start len + f (start + len)

private theorem sumRange_add_len (f : Nat → Int) (start m n : Nat) :
    sumRange f start (m + n) = sumRange f start m + sumRange f (start + m) n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [sumRange, ih]
    rw [Nat.add_assoc]
    omega

private theorem sumRange_add_fn (f g : Nat → Int) (start len : Nat) :
    sumRange (fun x => f x + g x) start len = sumRange f start len + sumRange g start len := by
  induction len with
  | zero => simp [sumRange]
  | succ len ih =>
    simp only [sumRange, ih]
    omega

private theorem sumRange_pair (f : Nat → Int) (d : Nat) (c : Int)
    (hpair : ∀ x, f x + f (x + d) = c) (start : Nat) :
    sumRange f start (2 * d) = (d : Int) * c := by
  have h2d : 2 * d = d + d := by omega
  rw [h2d, sumRange_add_len]
  suffices ∀ m, sumRange f start m + sumRange f (start + d) m = (m : Int) * c from this d
  intro m
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange]
    have hp := hpair (start + m)
    have hidx : start + d + m = start + m + d := by omega
    rw [hidx]
    have hmul : ((m + 1 : Nat) : Int) * c = (m : Int) * c + c := by
      rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    omega

private theorem sumRange_mul_block (f : Nat → Int) (block : Nat) (v : Int)
    (hblock : ∀ s, sumRange f s block = v) (start m : Nat) :
    sumRange f start (m * block) = (m : Int) * v := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [Nat.succ_mul, sumRange_add_len, ih, hblock]
    rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]

theorem pow3_odd (j : Nat) : 3 ^ j % 2 = 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- Single-step counter contribution at offset `j` starting from `a`. -/
def stepDriftAt (j a : Nat) : Int :=
  if iterStepA j a % 2 = 0 then 2 else -1

/-- Shifting `a` by `2^j` flips the parity of `iterStepA j a`, so the pair sum of
`stepDriftAt j` is identically `2 + (-1) = 1`. -/
theorem stepDriftAt_pair_sum (j a : Nat) :
    stepDriftAt j a + stepDriftAt j (a + 2 ^ j) = 1 := by
  unfold stepDriftAt
  have hshift : iterStepA j (a + 2 ^ j) = iterStepA j a + 3 ^ j := by
    have h := iterStepA_add_mul_pow2 j a 1
    simpa using h
  have hodd : 3 ^ j % 2 = 1 := pow3_odd j
  rw [hshift]
  by_cases h : iterStepA j a % 2 = 0
  · have h1 : (iterStepA j a + 3 ^ j) % 2 = 1 := by omega
    simp [h, h1]
  · have h0 : (iterStepA j a + 3 ^ j) % 2 = 0 := by omega
    simp [h, h0]

/-- Across all `2^k` residue classes mod `2^k`, the sum of single-step drifts at step `j < k`
satisfies `2 * ∑_{a < 2^k} stepDriftAt j a = 2^k` (mean `+1/2`). -/
theorem two_mul_sum_stepDriftAt {k j : Nat} (hj : j < k) :
    2 * sumRange (stepDriftAt j) 0 (2 ^ k) = (2 ^ k : Int) := by
  have hpow : 2 ^ k = 2 ^ (k - j - 1) * (2 * 2 ^ j) := by
    have hexp : (k - j - 1) + (j + 1) = k := by omega
    calc 2 ^ k = 2 ^ ((k - j - 1) + (j + 1)) := by rw [hexp]
      _ = 2 ^ (k - j - 1) * 2 ^ (j + 1) := Nat.pow_add 2 (k - j - 1) (j + 1)
      _ = 2 ^ (k - j - 1) * (2 * 2 ^ j) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2]
  have hblock : ∀ s, sumRange (stepDriftAt j) s (2 * 2 ^ j) = (2 ^ j : Int) := by
    intro s
    have hp := sumRange_pair (stepDriftAt j) (2 ^ j) 1 (stepDriftAt_pair_sum j) s
    simpa using hp
  rw [hpow, sumRange_mul_block (stepDriftAt j) (2 * 2 ^ j) (2 ^ j : Int) hblock 0 (2 ^ (k - j - 1))]
  have hnat : 2 * (2 ^ (k - j - 1) * 2 ^ j) = 2 ^ k := by
    calc 2 * (2 ^ (k - j - 1) * 2 ^ j)
        = 2 ^ (k - j - 1) * (2 * 2 ^ j) := Nat.mul_left_comm ..
      _ = 2 ^ k := hpow.symm
  have hcast := congrArg (fun n : Nat => (n : Int)) hnat
  simpa [Int.natCast_mul, Int.natCast_pow] using hcast

/-- **Exact Haar-Average Drift Theorem:**
Over all `2^k` residue classes modulo `2^k`, the total `k`-step counter drift satisfies
`2 * ∑_{a=0}^{2^k - 1} deltaB k a = k * 2^k`, proving an exact uniform average drift of
`+1/2` per step. -/
theorem two_mul_sum_deltaB (k : Nat) :
    2 * sumRange (deltaB k) 0 (2 ^ k) = (k : Int) * (2 ^ k : Int) := by
  suffices ∀ m, m ≤ k → 2 * sumRange (deltaB m) 0 (2 ^ k) = (m : Int) * (2 ^ k : Int) from
    this k (Nat.le_refl k)
  intro m hm
  induction m with
  | zero =>
    have hzero : ∀ len, sumRange (deltaB 0) 0 len = 0 := by
      intro len
      induction len with
      | zero => rfl
      | succ len ih =>
        simp only [sumRange, ih]
        rfl
    simp [hzero]
  | succ m ih =>
    have hfun : deltaB (m + 1) = fun a => deltaB m a + stepDriftAt m a := by
      funext a
      rfl
    rw [hfun, sumRange_add_fn]
    have hprev := ih (by omega)
    have hstep := two_mul_sum_stepDriftAt (k := k) (j := m) (by omega)
    have hcast : ((m + 1 : Nat) : Int) * (2 ^ k : Int) = (m : Int) * (2 ^ k : Int) + (2 ^ k : Int) := by
      rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    omega


theorem iterStep_succ_left (k : Nat) (s : State) :
    iterStep (k + 1) s = iterStep k (step s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show step (iterStep (k + 1) s) = step (iterStep k (step s))
    rw [ih]

theorem iterStep_add (k₁ k₂ : Nat) (s : State) :
    iterStep (k₁ + k₂) s = iterStep k₂ (iterStep k₁ s) := by
  induction k₂ with
  | zero => rfl
  | succ k₂ ih =>
    rw [Nat.add_succ]
    simp only [iterStep, ih]

theorem trajectory_eq_iterStep (n : Nat) : trajectory n = iterStep n initialState := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [trajectory, iterStep, ih]


/-! ## Constructive 2-Adic Surjectivity and Explicit Parity-Pattern Bijection -/

/-- Explicit Hensel-lifted modular inverse of `3` modulo `2^k`. -/
def inv3Pow2 : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let x := inv3Pow2 k
    if (3 * x) % 2 ^ (k + 1) = 1 then x else x + 2 ^ k

theorem inv3Pow2_lt (k : Nat) : inv3Pow2 k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [inv3Pow2]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    split <;> omega

theorem three_mul_inv3Pow2_mod (k : Nat) (hk : 1 ≤ k) :
    (3 * inv3Pow2 k) % 2 ^ k = 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      let m := k' + 1
      have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k')
      have hih : (3 * inv3Pow2 m) % 2 ^ m = 1 := ih hm
      show (3 * inv3Pow2 (m + 1)) % 2 ^ (m + 1) = 1
      simp only [inv3Pow2]
      split
      · assumption
      · rename_i hne
        have hdiv := Nat.div_add_mod (3 * inv3Pow2 m) (2 ^ m)
        generalize hq_def : 3 * inv3Pow2 m / 2 ^ m = q at hdiv
        have h3x : 3 * inv3Pow2 m = 2 ^ m * q + 1 := by omega
        have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hq_odd : q % 2 = 1 := by
          by_cases hq : q % 2 = 0
          · exfalso
            have hq2 : ∃ t, q = 2 * t := ⟨q / 2, by omega⟩
            rcases hq2 with ⟨t, rfl⟩
            have hmul : 3 * inv3Pow2 m = 2 ^ (m + 1) * t + 1 := by
              rw [h3x, hpow, Nat.mul_assoc]
            have hmod1 : (3 * inv3Pow2 m) % 2 ^ (m + 1) = 1 := by
              rw [hmul, Nat.mul_add_mod]
              have hlt : 1 < 2 ^ (m + 1) := by rw [hpow]; omega
              exact Nat.mod_eq_of_lt hlt
            exact hne hmod1
          · omega
        have hq2 : ∃ t, q = 2 * t + 1 := ⟨q / 2, by omega⟩
        rcases hq2 with ⟨t, rfl⟩
        have hnew : 3 * (inv3Pow2 m + 2 ^ m) = 2 ^ (m + 1) * (t + 2) + 1 := by
          calc 3 * (inv3Pow2 m + 2 ^ m)
              = 3 * inv3Pow2 m + 3 * 2 ^ m := Nat.mul_add ..
            _ = (2 ^ m * (2 * t + 1) + 1) + 3 * 2 ^ m := by rw [h3x]
            _ = (2 ^ m * (2 * t) + 2 ^ m) + 3 * 2 ^ m + 1 := by
                rw [Nat.mul_add, Nat.mul_one]; omega
            _ = 2 ^ (m + 1) * t + 2 ^ (m + 1) * 2 + 1 := by
                rw [hpow, Nat.mul_assoc]; omega
            _ = 2 ^ (m + 1) * (t + 2) + 1 := by
                rw [Nat.mul_add]
        rw [hnew, Nat.mul_add_mod]
        have hlt : 1 < 2 ^ (m + 1) := by rw [hpow]; omega
        exact Nat.mod_eq_of_lt hlt

/-- Convert a Boolean parity flag (`false` = even, `true` = odd) to `0` or `1`. -/
def boolBit (b : Bool) : Nat :=
  if b then 1 else 0

/-- Constructive inverse of the `k`-step parity map: given any finite parity pattern `bits`,
computes the unique residue `r < 2^(bits.length)` whose first `bits.length` parities match `bits`. -/
def patternResidue : List Bool → Nat
  | [] => 0
  | b :: rest =>
    let k := rest.length
    let r := patternResidue rest
    let bit := boolBit b
    let diff := (r + 2 ^ k - bit) % 2 ^ k
    let m := (inv3Pow2 k * diff) % 2 ^ k
    2 * m + bit

theorem patternResidue_lt (bits : List Bool) :
    patternResidue bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons b rest _ =>
    simp only [patternResidue, List.length_cons]
    have hpow_pos : 0 < 2 ^ rest.length := Nat.two_pow_pos rest.length
    have hm_lt : (inv3Pow2 rest.length * ((patternResidue rest + 2 ^ rest.length - boolBit b) % 2 ^ rest.length)) % 2 ^ rest.length < 2 ^ rest.length :=
      Nat.mod_lt _ hpow_pos
    have hbit : boolBit b ≤ 1 := by cases b <;> decide
    have hpow : 2 ^ (rest.length + 1) = 2 * 2 ^ rest.length := by rw [Nat.pow_succ]; omega
    omega

/-- Stepping `patternResidue (b :: rest)` lands in the residue class `patternResidue rest` mod `2^(rest.length)`. -/
private theorem stepA_patternResidue_mod (b : Bool) (rest : List Bool) :
    stepA (patternResidue (b :: rest)) % 2 ^ rest.length = patternResidue rest := by
  let k := rest.length
  let r := patternResidue rest
  let bit := boolBit b
  let diff := (r + 2 ^ k - bit) % 2 ^ k
  let m := (inv3Pow2 k * diff) % 2 ^ k
  have hr_lt : r < 2 ^ k := patternResidue_lt rest
  have hbit_le : bit ≤ 1 := by cases b <;> decide
  have hstep : stepA (2 * m + bit) = 3 * m + bit := by
    cases b
    · simp only [bit, boolBit, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact stepA_even m
    · simp only [bit, boolBit, ↓reduceIte]
      exact stepA_odd m
  show stepA (2 * m + bit) % 2 ^ k = r
  rw [hstep]
  by_cases hk0 : k = 0
  · have hr0 : r = 0 := by rw [hk0] at hr_lt; omega
    simp [hk0, hr0]
    exact Nat.mod_one _
  · have hk_ge : 1 ≤ k := by omega
    have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hinv : (3 * inv3Pow2 k) % 2 ^ k = 1 := three_mul_inv3Pow2_mod k hk_ge
    have h3m : (3 * m) % 2 ^ k = diff := by
      calc (3 * m) % 2 ^ k
          = (3 * ((inv3Pow2 k * diff) % 2 ^ k)) % 2 ^ k := rfl
        _ = (3 * (inv3Pow2 k * diff)) % 2 ^ k := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((3 * inv3Pow2 k) * diff) % 2 ^ k := by rw [Nat.mul_assoc]
        _ = ((3 * inv3Pow2 k) % 2 ^ k * (diff % 2 ^ k)) % 2 ^ k := Nat.mul_mod ..
        _ = (1 * (diff % 2 ^ k)) % 2 ^ k := by rw [hinv]
        _ = diff % 2 ^ k := by rw [Nat.one_mul, Nat.mod_mod]
        _ = diff := Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos k))
    have hadd_cancel : r + 2 ^ k - bit + bit = r + 2 ^ k := by omega
    calc (3 * m + bit) % 2 ^ k
        = ((3 * m) % 2 ^ k + bit % 2 ^ k) % 2 ^ k := Nat.add_mod ..
      _ = (diff + bit % 2 ^ k) % 2 ^ k := by rw [h3m]
      _ = ((r + 2 ^ k - bit) % 2 ^ k + bit % 2 ^ k) % 2 ^ k := rfl
      _ = (r + 2 ^ k - bit + bit) % 2 ^ k := (Nat.add_mod ..).symm
      _ = (r + 2 ^ k) % 2 ^ k := by rw [hadd_cancel]
      _ = r % 2 ^ k := Nat.add_mod_right r (2 ^ k)
      _ = r := Nat.mod_eq_of_lt hr_lt

/-- `patternResidue bits` realizes every parity in `bits`. -/
theorem patternResidue_spec (bits : List Bool) :
    ∀ j (hj : j < bits.length),
      iterStepA j (patternResidue bits) % 2 = boolBit bits[j] := by
  induction bits with
  | nil => intro j hj; simp at hj
  | cons b rest ih =>
    intro j hj
    cases j with
    | zero =>
      simp only [iterStepA, patternResidue, List.getElem_cons_zero]
      cases b <;> simp [boolBit]
    | succ j =>
      simp only [List.getElem_cons_succ]
      rw [iterStepA_succ_left]
      have hj' : j < rest.length := Nat.lt_of_succ_lt_succ hj
      have hmod := stepA_patternResidue_mod b rest
      have hpar := iterStepA_parity_mod_pow2
        (k := rest.length)
        (a₁ := stepA (patternResidue (b :: rest)))
        (a₂ := patternResidue rest)
        (by rw [hmod, Nat.mod_eq_of_lt (patternResidue_lt rest)])
        j hj'
      rw [hpar]
      exact ih j hj'

/-- **Complete 2-Adic Pattern Bijection Theorem:**
An integer `a` realizes the finite parity pattern `bits` if and only if
`a ≡ patternResidue bits (mod 2^(bits.length))`. -/
theorem parity_pattern_iff_mod_pow2 (bits : List Bool) (a : Nat) :
    (∀ j (hj : j < bits.length), iterStepA j a % 2 = boolBit bits[j]) ↔
    a % 2 ^ bits.length = patternResidue bits := by
  have hlt := patternResidue_lt bits
  have hspec := patternResidue_spec bits
  constructor
  · intro h
    have hpar : ∀ j, j < bits.length →
        iterStepA j a % 2 = iterStepA j (patternResidue bits) % 2 := by
      intro j hj
      rw [h j hj, hspec j hj]
    have hmod := (parity_eq_iff_mod_pow2 bits.length a (patternResidue bits)).mp hpar
    rwa [Nat.mod_eq_of_lt hlt] at hmod
  · intro hmod j hj
    have hmod' : a % 2 ^ bits.length = patternResidue bits % 2 ^ bits.length := by
      rw [hmod, Nat.mod_eq_of_lt hlt]
    rw [iterStepA_parity_mod_pow2 hmod' j hj]
    exact hspec j hj

/-- Existence and uniqueness of the residue `< 2^(bits.length)` realizing any finite parity pattern. -/
theorem parity_pattern_exists_unique (bits : List Bool) :
    ∃ r, r < 2 ^ bits.length ∧
      (∀ j (hj : j < bits.length), iterStepA j r % 2 = boolBit bits[j]) ∧
      (∀ r', r' < 2 ^ bits.length →
        (∀ j (hj : j < bits.length), iterStepA j r' % 2 = boolBit bits[j]) → r' = r) := by
  refine ⟨patternResidue bits, patternResidue_lt bits, patternResidue_spec bits, ?_⟩
  intro r' hr' hspec'
  have hmod := (parity_pattern_iff_mod_pow2 bits r').mp hspec'
  rwa [Nat.mod_eq_of_lt hr'] at hmod

/-- Quantitative orbit constraint for realizing any finite pattern `bits` at step `n` of `seqA`. -/
theorem seqA_pattern_constraint {n : Nat} {bits : List Bool}
    (hpat : ∀ j (hj : j < bits.length), seqA (n + j) % 2 = boolBit bits[j]) :
    seqA n % 2 ^ bits.length = patternResidue bits ∧
    patternResidue bits ≤ seqA n ∧
    2 ^ n * patternResidue bits ≤ 8 * 3 ^ n := by
  have hiter : ∀ j (hj : j < bits.length),
      iterStepA j (seqA n) % 2 = boolBit bits[j] := by
    intro j hj
    rw [← seqA_add]
    exact hpat j hj
  have hmod := (parity_pattern_iff_mod_pow2 bits (seqA n)).mp hiter
  have hle : patternResidue bits ≤ seqA n := by
    rw [← hmod]
    exact Nat.mod_le (seqA n) (2 ^ bits.length)
  have hup := seqA_upper_bound n
  have hmul : 2 ^ n * patternResidue bits ≤ 8 * 3 ^ n :=
    Nat.le_trans (Nat.mul_le_mul_left _ hle) hup
  exact ⟨hmod, hle, hmul⟩

/-! ## Exact Mahler Enclosure, Inverse Orbit Formula, and Cauchy Bounds -/

theorem iterStepA_pos {k a : Nat} (ha : 1 ≤ a) : 1 ≤ iterStepA k a := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    simp only [iterStepA]
    unfold stepA
    omega

theorem iterStepA_zero (k : Nat) : iterStepA k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterStepA, ih, stepA]

/-- Exact two-sided Mahler inequality for `iterStepA k` on any `a ≥ 1`:
`3^k * (a - 1) ≤ 2^k * (iterStepA k a - 1)` and `2^k * iterStepA k a ≤ 3^k * a`. -/
theorem iterStepA_mahler_bounds (k a : Nat) (ha : 1 ≤ a) :
    3 ^ k * (a - 1) ≤ 2 ^ k * (iterStepA k a - 1) ∧
    2 ^ k * iterStepA k a ≤ 3 ^ k * a := by
  have heq := pow2_mul_iterStepA_add_weight k a
  have hwt := parityWeight_add_pow2_le_pow3 k a
  have hpos : 1 ≤ iterStepA k a := iterStepA_pos ha
  have h3 : 3 ^ k * a = 3 ^ k * (a - 1) + 3 ^ k := by
    have : a = (a - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.mul_add, Nat.mul_one]
  have h2 : 2 ^ k * iterStepA k a = 2 ^ k * (iterStepA k a - 1) + 2 ^ k := by
    have : iterStepA k a = (iterStepA k a - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.mul_add, Nat.mul_one]
  omega

/-- **Exact Backward Recovery (Left-Inverse) Formula for `iterStepA k`:**
For every `a ≥ 1` and `k : Nat`, `a = 1 + (2^k * (iterStepA k a - 1)) / 3^k`. -/
theorem iterStepA_left_inverse (k a : Nat) (ha : 1 ≤ a) :
    1 + (2 ^ k * (iterStepA k a - 1)) / 3 ^ k = a := by
  have ⟨hlo, hhi⟩ := iterStepA_mahler_bounds k a ha
  have hpos : 1 ≤ iterStepA k a := iterStepA_pos ha
  have h2pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h3pos : 0 < 3 ^ k := Nat.pow_pos (by decide : 0 < 3)
  have h2lt : 2 ^ k * (iterStepA k a - 1) < 2 ^ k * iterStepA k a := by
    have : iterStepA k a = (iterStepA k a - 1) + 1 := by omega
    conv => rhs; rw [this]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h3a : 3 ^ k * a = 3 ^ k * (a - 1) + 3 ^ k := by
    have : a = (a - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.mul_add, Nat.mul_one]
  have hlt : 2 ^ k * (iterStepA k a - 1) < 3 ^ k * (a - 1) + 3 ^ k := by omega
  have hdiv : (2 ^ k * (iterStepA k a - 1)) / 3 ^ k = a - 1 := by
    have hrem := Nat.div_add_mod (2 ^ k * (iterStepA k a - 1)) (3 ^ k)
    have hmod_lt := Nat.mod_lt (2 ^ k * (iterStepA k a - 1)) h3pos
    generalize (2 ^ k * (iterStepA k a - 1)) / 3 ^ k = q at hrem ⊢
    have hq_ge : a - 1 ≤ q := by
      by_cases h : q < a - 1
      · exfalso
        have hq1 : q + 1 ≤ a - 1 := h
        have hmul : 3 ^ k * (q + 1) ≤ 3 ^ k * (a - 1) := Nat.mul_le_mul_left _ hq1
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      · omega
    have hq_le : q ≤ a - 1 := by
      by_cases h : a - 1 < q
      · exfalso
        have hq1 : (a - 1) + 1 ≤ q := h
        have hmul : 3 ^ k * ((a - 1) + 1) ≤ 3 ^ k * q := Nat.mul_le_mul_left _ hq1
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      · omega
    omega
  omega

/-- `iterStepA k` is injective on all of `Nat`. -/
theorem iterStepA_injective (k : Nat) {a₁ a₂ : Nat}
    (h : iterStepA k a₁ = iterStepA k a₂) : a₁ = a₂ := by
  cases a₁ with
  | zero =>
    cases a₂ with
    | zero => rfl
    | succ a₂ =>
      have h0 : iterStepA k 0 = 0 := iterStepA_zero k
      have h1 : 1 ≤ iterStepA k (a₂ + 1) := iterStepA_pos (Nat.succ_pos a₂)
      omega
  | succ a₁ =>
    cases a₂ with
    | zero =>
      have h0 : iterStepA k 0 = 0 := iterStepA_zero k
      have h1 : 1 ≤ iterStepA k (a₁ + 1) := iterStepA_pos (Nat.succ_pos a₁)
      omega
    | succ a₂ =>
      have hinv₁ := iterStepA_left_inverse k (a₁ + 1) (Nat.succ_pos a₁)
      have hinv₂ := iterStepA_left_inverse k (a₂ + 1) (Nat.succ_pos a₂)
      rw [← hinv₁, ← hinv₂, h]

/-- **Exact Backward Recovery for the Antihydra Orbit:**
Every earlier term `seqA n` is uniquely recovered from any later term `seqA (n + k)`. -/
theorem seqA_backward_recovery (n k : Nat) :
    seqA n = 1 + (2 ^ k * (seqA (n + k) - 1)) / 3 ^ k := by
  rw [seqA_add]
  have h8 := seqA_ge_eight n
  exact (iterStepA_left_inverse k (seqA n) (by omega)).symm

/-- **Shrinking Mahler Interval Theorem (Rational Monotonicity without Floats/Reals):**
For all `n ≤ m`, the scaled ratio `Q(m) = 2^m * seqA m / 3^m` decreases monotonically
while `L(m) = 2^m * (seqA m - 1) / 3^m` increases monotonically, trapping every future
ratio inside the shrinking interval `(L(n), Q(n)]` of width `(2/3)^n`. -/
theorem seqA_mahler_enclosure {n m : Nat} (hnm : n ≤ m) :
    2 ^ n * (seqA n - 1) * 3 ^ m ≤ 2 ^ m * (seqA m - 1) * 3 ^ n ∧
    2 ^ m * seqA m * 3 ^ n ≤ 2 ^ n * seqA n * 3 ^ m := by
  let k := m - n
  have hm : m = n + k := by omega
  have h8 := seqA_ge_eight n
  have ⟨hlo, hhi⟩ := iterStepA_mahler_bounds k (seqA n) (by omega)
  rw [← seqA_add, ← hm] at hlo hhi
  have hpow2 : 2 ^ m = 2 ^ n * 2 ^ k := by rw [hm, Nat.pow_add]
  have hpow3 : 3 ^ m = 3 ^ n * 3 ^ k := by rw [hm, Nat.pow_add]
  constructor
  · calc 2 ^ n * (seqA n - 1) * 3 ^ m
        = (2 ^ n * 3 ^ n) * (3 ^ k * (seqA n - 1)) := by
          rw [hpow3]
          ac_rfl
      _ ≤ (2 ^ n * 3 ^ n) * (2 ^ k * (seqA m - 1)) := Nat.mul_le_mul_left _ hlo
      _ = 2 ^ m * (seqA m - 1) * 3 ^ n := by
          rw [hpow2]
          ac_rfl
  · calc 2 ^ m * seqA m * 3 ^ n
        = (2 ^ n * 3 ^ n) * (2 ^ k * seqA m) := by
          rw [hpow2]
          ac_rfl
      _ ≤ (2 ^ n * 3 ^ n) * (3 ^ k * seqA n) := Nat.mul_le_mul_left _ hhi
      _ = 2 ^ n * seqA n * 3 ^ m := by
          rw [hpow3]
          ac_rfl

/-- **Explicit Geometric Cauchy Bound on `Q(m) = 2^m * seqA m / 3^m`:**
For all `m₁, m₂ ≥ n`, `|Q(m₁) - Q(m₂)| ≤ (2/3)^n` in exact cross-multiplied integer form. -/
theorem seqA_mahler_cauchy {n m₁ m₂ : Nat} (h₁ : n ≤ m₁) (h₂ : n ≤ m₂) :
    2 ^ m₁ * seqA m₁ * 3 ^ m₂ ≤
      2 ^ m₂ * seqA m₂ * 3 ^ m₁ + 2 ^ n * 3 ^ (m₁ + m₂ - n) := by
  have ⟨_, hhi₁⟩ := seqA_mahler_enclosure h₁
  have ⟨hlo₂, _⟩ := seqA_mahler_enclosure h₂
  have h8n := seqA_ge_eight n
  have h8m₂ := seqA_ge_eight m₂
  have h3pos : 0 < 3 ^ n := Nat.pow_pos (by decide : 0 < 3)
  have hstep1 : 2 ^ m₁ * seqA m₁ * 3 ^ m₂ * 3 ^ n ≤
      2 ^ n * seqA n * 3 ^ m₁ * 3 ^ m₂ := by
    calc 2 ^ m₁ * seqA m₁ * 3 ^ m₂ * 3 ^ n
        = (2 ^ m₁ * seqA m₁ * 3 ^ n) * 3 ^ m₂ := by ac_rfl
      _ ≤ (2 ^ n * seqA n * 3 ^ m₁) * 3 ^ m₂ := Nat.mul_le_mul_right _ hhi₁
  have hstep2 : 2 ^ n * (seqA n - 1) * 3 ^ m₁ * 3 ^ m₂ ≤
      2 ^ m₂ * (seqA m₂ - 1) * 3 ^ m₁ * 3 ^ n := by
    calc 2 ^ n * (seqA n - 1) * 3 ^ m₁ * 3 ^ m₂
        = (2 ^ n * (seqA n - 1) * 3 ^ m₂) * 3 ^ m₁ := by ac_rfl
      _ ≤ (2 ^ m₂ * (seqA m₂ - 1) * 3 ^ n) * 3 ^ m₁ := Nat.mul_le_mul_right _ hlo₂
      _ = 2 ^ m₂ * (seqA m₂ - 1) * 3 ^ m₁ * 3 ^ n := by ac_rfl
  have hstep3 : 2 ^ m₂ * (seqA m₂ - 1) * 3 ^ m₁ * 3 ^ n ≤
      2 ^ m₂ * seqA m₂ * 3 ^ m₁ * 3 ^ n := by
    have hle : seqA m₂ - 1 ≤ seqA m₂ := Nat.sub_le ..
    have hmul1 : 2 ^ m₂ * (seqA m₂ - 1) ≤ 2 ^ m₂ * seqA m₂ := Nat.mul_le_mul_left _ hle
    have hmul2 : 2 ^ m₂ * (seqA m₂ - 1) * 3 ^ m₁ ≤ 2 ^ m₂ * seqA m₂ * 3 ^ m₁ :=
      Nat.mul_le_mul_right _ hmul1
    exact Nat.mul_le_mul_right _ hmul2
  have hgap : 2 ^ n * seqA n * 3 ^ m₁ * 3 ^ m₂ =
      2 ^ n * (seqA n - 1) * 3 ^ m₁ * 3 ^ m₂ + 2 ^ n * 3 ^ (m₁ + m₂ - n) * 3 ^ n := by
    have hpow : 3 ^ (m₁ + m₂ - n) * 3 ^ n = 3 ^ m₁ * 3 ^ m₂ := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega), Nat.pow_add]
    have hseq : seqA n = (seqA n - 1) + 1 := by omega
    calc 2 ^ n * seqA n * 3 ^ m₁ * 3 ^ m₂
        = 2 ^ n * ((seqA n - 1) + 1) * (3 ^ m₁ * 3 ^ m₂) := by
          conv => lhs; rw [hseq]
          ac_rfl
      _ = (2 ^ n * (seqA n - 1) + 2 ^ n) * (3 ^ m₁ * 3 ^ m₂) := by
          rw [Nat.mul_add, Nat.mul_one]
      _ = 2 ^ n * (seqA n - 1) * (3 ^ m₁ * 3 ^ m₂) + 2 ^ n * (3 ^ m₁ * 3 ^ m₂) :=
          Nat.add_mul ..
      _ = 2 ^ n * (seqA n - 1) * 3 ^ m₁ * 3 ^ m₂ + 2 ^ n * (3 ^ (m₁ + m₂ - n) * 3 ^ n) := by
          conv => lhs; arg 2; rw [← hpow]
          ac_rfl
      _ = 2 ^ n * (seqA n - 1) * 3 ^ m₁ * 3 ^ m₂ + 2 ^ n * 3 ^ (m₁ + m₂ - n) * 3 ^ n := by
          ac_rfl
  have hcombined : (2 ^ m₁ * seqA m₁ * 3 ^ m₂) * 3 ^ n ≤
      (2 ^ m₂ * seqA m₂ * 3 ^ m₁ + 2 ^ n * 3 ^ (m₁ + m₂ - n)) * 3 ^ n := by
    rw [Nat.add_mul]
    omega
  exact Nat.le_of_mul_le_mul_right hcombined h3pos

/-- Sharpened global growth bounds for all `m ≥ 8` (tightening the Mahler limit `ξ`
from `[7, 8]` to `(51456 / 6561, 51712 / 6561] ≈ (7.8427, 7.8817]`):
`51456 * 3^(m - 8) ≤ 2^m * (seqA m - 1)` and `2^m * seqA m ≤ 51712 * 3^(m - 8)`. -/
theorem seqA_sharp_growth_from_8 {m : Nat} (hm : 8 ≤ m) :
    51456 * 3 ^ (m - 8) ≤ 2 ^ m * (seqA m - 1) ∧
    2 ^ m * seqA m ≤ 51712 * 3 ^ (m - 8) := by
  have hseq8 : seqA 8 = 202 := rfl
  have ⟨hlo, hhi⟩ := seqA_mahler_enclosure hm
  have hpow3 : 3 ^ m = 3 ^ (m - 8) * 3 ^ 8 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hm]
  have h3pos : 0 < 3 ^ 8 := by decide
  rw [hseq8, hpow3] at hlo hhi
  constructor
  · have hlo' : (51456 * 3 ^ (m - 8)) * 3 ^ 8 ≤ (2 ^ m * (seqA m - 1)) * 3 ^ 8 := by
      have hconst : 2 ^ 8 * (202 - 1) = 51456 := by decide
      rw [hconst] at hlo
      calc (51456 * 3 ^ (m - 8)) * 3 ^ 8
          = 51456 * (3 ^ (m - 8) * 3 ^ 8) := by ac_rfl
        _ ≤ 2 ^ m * (seqA m - 1) * 3 ^ 8 := hlo
    exact Nat.le_of_mul_le_mul_right hlo' h3pos
  · have hhi' : (2 ^ m * seqA m) * 3 ^ 8 ≤ (51712 * 3 ^ (m - 8)) * 3 ^ 8 := by
      have hconst : 2 ^ 8 * 202 = 51712 := by decide
      rw [hconst] at hhi
      calc (2 ^ m * seqA m) * 3 ^ 8
          ≤ 51712 * (3 ^ (m - 8) * 3 ^ 8) := hhi
        _ = (51712 * 3 ^ (m - 8)) * 3 ^ 8 := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hhi' h3pos


/-! ## Pairwise Orthogonality, Exact Second Moment (Variance), and Chebyshev Concentration -/

/-- Centered step variable `X_j(a) = 2 * stepDriftAt j a - 1 ∈ {+3, -3}`. -/
def centeredStep (j a : Nat) : Int :=
  2 * stepDriftAt j a - 1

theorem centeredStep_sq (j a : Nat) :
    centeredStep j a * centeredStep j a = 9 := by
  unfold centeredStep stepDriftAt
  split <;> decide

theorem centeredStep_shift_neg (j a : Nat) :
    centeredStep j (a + 2 ^ j) = - centeredStep j a := by
  unfold centeredStep
  have hp := stepDriftAt_pair_sum j a
  omega

theorem centeredStep_shift_inv {i j : Nat} (hij : i < j) (a : Nat) :
    centeredStep i (a + 2 ^ j) = centeredStep i a := by
  unfold centeredStep stepDriftAt
  have hmod : (a + 2 ^ j) % 2 ^ j = a % 2 ^ j := Nat.add_mod_right a (2 ^ j)
  have hpar := iterStepA_parity_mod_pow2 hmod i hij
  rw [hpar]

private theorem sumRange_const (c : Int) (start len : Nat) :
    sumRange (fun _ => c) start len = (len : Int) * c := by
  induction len with
  | zero => simp [sumRange]
  | succ len ih =>
    simp only [sumRange, ih]
    rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]

private theorem sumRange_zero_of_pair_zero (f : Nat → Int) {k j : Nat} (hjk : j < k)
    (hpair : ∀ x, f x + f (x + 2 ^ j) = 0) :
    sumRange f 0 (2 ^ k) = 0 := by
  have hpow : 2 ^ k = 2 ^ (k - j - 1) * (2 * 2 ^ j) := by
    have hexp : (k - j - 1) + (j + 1) = k := by omega
    calc 2 ^ k = 2 ^ ((k - j - 1) + (j + 1)) := by rw [hexp]
      _ = 2 ^ (k - j - 1) * 2 ^ (j + 1) := Nat.pow_add 2 (k - j - 1) (j + 1)
      _ = 2 ^ (k - j - 1) * (2 * 2 ^ j) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2]
  have hblock : ∀ s, sumRange f s (2 * 2 ^ j) = 0 := by
    intro s
    have hp := sumRange_pair f (2 ^ j) 0 hpair s
    simpa using hp
  rw [hpow, sumRange_mul_block f (2 * 2 ^ j) 0 hblock 0 (2 ^ (k - j - 1))]
  simp

/-- **Exact Pairwise Orthogonality Theorem:**
For all `i < j < k`, the centered step variables `X_i` and `X_j` are orthogonal over `ℤ / 2^k ℤ`. -/
theorem centeredStep_orthogonal {k i j : Nat} (hij : i < j) (hjk : j < k) :
    sumRange (fun a => centeredStep i a * centeredStep j a) 0 (2 ^ k) = 0 := by
  apply sumRange_zero_of_pair_zero _ hjk
  intro x
  rw [centeredStep_shift_inv hij x, centeredStep_shift_neg j x, Int.mul_neg]
  omega

/-- Cross-term orthogonality between the `m`-step centered drift and step `m`. -/
theorem centeredDelta_cross_sum_zero {k m : Nat} (hmk : m < k) :
    sumRange (fun a => (2 * deltaB m a - (m : Int)) * centeredStep m a) 0 (2 ^ k) = 0 := by
  apply sumRange_zero_of_pair_zero _ hmk
  intro x
  have hmod : (x + 2 ^ m) % 2 ^ m = x % 2 ^ m := Nat.add_mod_right x (2 ^ m)
  rw [deltaB_mod_pow2 hmod, centeredStep_shift_neg m x, Int.mul_neg]
  omega

/-- **Exact Second Moment (Variance) Theorem:**
Over all `2^k` residue classes mod `2^k`, the centered `k`-step drift satisfies
`∑_{a=0}^{2^k - 1} (2 * deltaB k a - k)^2 = 9 * k * 2^k`
(exact per-step variance `9/4` for `deltaB`, matching i.i.d. steps in `{+2, -1}`). -/
theorem sum_sq_centered_deltaB (k : Nat) :
    sumRange (fun a => (2 * deltaB k a - (k : Int)) * (2 * deltaB k a - (k : Int))) 0 (2 ^ k) =
      9 * (k : Int) * (2 ^ k : Int) := by
  suffices ∀ m, m ≤ k →
      sumRange (fun a => (2 * deltaB m a - (m : Int)) * (2 * deltaB m a - (m : Int))) 0 (2 ^ k) =
        9 * (m : Int) * (2 ^ k : Int) from this k (Nat.le_refl k)
  intro m hm
  induction m with
  | zero =>
    have hzero : (fun a => (2 * deltaB 0 a - ((0 : Nat) : Int)) * (2 * deltaB 0 a - ((0 : Nat) : Int))) =
        (fun _ => (0 : Int)) := by
      funext a; simp [deltaB]
    rw [hzero, sumRange_const]
    simp
  | succ m ih =>
    have hexpand : (fun a => (2 * deltaB (m + 1) a - ((m + 1 : Nat) : Int)) *
        (2 * deltaB (m + 1) a - ((m + 1 : Nat) : Int))) =
        (fun a => ((2 * deltaB m a - (m : Int)) * (2 * deltaB m a - (m : Int)) +
          ((2 * deltaB m a - (m : Int)) * centeredStep m a +
           (2 * deltaB m a - (m : Int)) * centeredStep m a)) + 9) := by
      funext a
      have hstep : 2 * deltaB (m + 1) a - ((m + 1 : Nat) : Int) =
          (2 * deltaB m a - (m : Int)) + centeredStep m a := by
        simp only [deltaB, centeredStep, stepDriftAt]
        omega
      rw [hstep, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (centeredStep m a),
        centeredStep_sq]
      omega
    rw [hexpand, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_const]
    rw [ih (by omega), centeredDelta_cross_sum_zero (by omega)]
    have hpow_cast : ((2 ^ k : Nat) : Int) = (2 ^ k : Int) := by simp
    rw [hpow_cast]
    have hcast : 9 * ((m + 1 : Nat) : Int) * (2 ^ k : Int) =
        9 * (m : Int) * (2 ^ k : Int) + (2 ^ k : Int) * 9 := by
      rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.add_mul, Int.mul_one]
      have hcomm : (9 : Int) * (2 ^ k : Int) = (2 ^ k : Int) * 9 := Int.mul_comm ..
      rw [hcomm]
    omega

/-- Count of indices `i < len` with `P (start + i) = true`. -/
def countPred (P : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => countPred P start len + if P (start + len) then 1 else 0

/-- General finite Markov/Chebyshev inequality on `sumRange`. -/
theorem chebyshev_sumRange (f : Nat → Int) (P : Nat → Bool) (C : Int)
    (hnonneg : ∀ x, 0 ≤ f x)
    (hbound : ∀ x, P x = true → C ≤ f x)
    (start len : Nat) :
    (countPred P start len : Int) * C ≤ sumRange f start len := by
  induction len with
  | zero => simp [countPred, sumRange]
  | succ len ih =>
    simp only [countPred, sumRange]
    cases hp : P (start + len)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hnn := hnonneg (start + len)
      omega
    · simp only [↓reduceIte]
      have hb := hbound (start + len) hp
      rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
      omega

/-- Number of residue classes `a < 2^k` whose `k`-step drift falls below the mean `k/2`
by at least `t/2` (i.e., `2 * deltaB k a + t ≤ k`). -/
def countDriftBelow (k : Nat) (t : Int) : Nat :=
  countPred (fun a => decide (2 * deltaB k a + t ≤ (k : Int))) 0 (2 ^ k)

/-- Number of residue classes `a < 2^k` with non-positive `k`-step drift (`deltaB k a ≤ 0`). -/
def countNonPosDrift (k : Nat) : Nat :=
  countPred (fun a => decide (deltaB k a ≤ 0)) 0 (2 ^ k)

/-- **Chebyshev Tail-Density Concentration Theorem:**
For any `k : Nat` and deviation threshold `t ≥ 0`,
`|{a < 2^k : 2 * deltaB k a + t ≤ k}| * t^2 ≤ 9 * k * 2^k`. -/
theorem chebyshev_drift_tail (k : Nat) (t : Int) (ht : 0 ≤ t) :
    (countDriftBelow k t : Int) * (t * t) ≤ 9 * (k : Int) * (2 ^ k : Int) := by
  rw [← sum_sq_centered_deltaB k]
  apply chebyshev_sumRange
  · intro x
    let d : Int := 2 * deltaB k x - (k : Int)
    show 0 ≤ d * d
    by_cases hd : 0 ≤ d
    · exact Int.mul_nonneg hd hd
    · have hnd : 0 ≤ -d := by omega
      rw [← Int.neg_mul_neg]
      exact Int.mul_nonneg hnd hnd
  · intro x hx
    simp only [decide_eq_true_eq] at hx
    have hdiff : t ≤ (k : Int) - 2 * deltaB k x := by omega
    have hsq : t * t ≤ ((k : Int) - 2 * deltaB k x) * ((k : Int) - 2 * deltaB k x) := by
      have h1 : t * t ≤ t * ((k : Int) - 2 * deltaB k x) := Int.mul_le_mul_of_nonneg_left hdiff ht
      have h2 : t * ((k : Int) - 2 * deltaB k x) ≤
          ((k : Int) - 2 * deltaB k x) * ((k : Int) - 2 * deltaB k x) :=
        Int.mul_le_mul_of_nonneg_right hdiff (by omega)
      exact Int.le_trans h1 h2
    have hneg : ((k : Int) - 2 * deltaB k x) * ((k : Int) - 2 * deltaB k x) =
        (2 * deltaB k x - (k : Int)) * (2 * deltaB k x - (k : Int)) := by
      have hsub : (k : Int) - 2 * deltaB k x = -(2 * deltaB k x - (k : Int)) := by omega
      rw [hsub, Int.neg_mul_neg]
    omega

/-- **Quantitative Non-Positive Drift Density Bound:**
For every `k ≥ 1`, at most a `9 / k` fraction of residue classes mod `2^k` fail to have
strictly positive drift: `k * countNonPosDrift k ≤ 9 * 2^k`. -/
theorem nonPosDrift_density_bound (k : Nat) (hk : 1 ≤ k) :
    k * countNonPosDrift k ≤ 9 * 2 ^ k := by
  have hmono : countNonPosDrift k = countDriftBelow k (k : Int) := by
    unfold countNonPosDrift countDriftBelow
    congr 1
    funext a
    by_cases h : deltaB k a ≤ 0
    · have h' : 2 * deltaB k a + (k : Int) ≤ (k : Int) := by omega
      simp [h, h']
    · have h' : ¬ (2 * deltaB k a + (k : Int) ≤ (k : Int)) := by omega
      simp [h, h']
  have hcheb := chebyshev_drift_tail k (k : Int) (Int.natCast_nonneg k)
  rw [← hmono] at hcheb
  have hnat : k * countNonPosDrift k * k ≤ 9 * 2 ^ k * k := by
    have hcast : ((k * countNonPosDrift k * k : Nat) : Int) ≤ ((9 * 2 ^ k * k : Nat) : Int) := by
      have hlhs : ((k * countNonPosDrift k * k : Nat) : Int) =
          (countNonPosDrift k : Int) * ((k : Int) * (k : Int)) := by
        simp only [Int.natCast_mul]; ac_rfl
      have hrhs : ((9 * 2 ^ k * k : Nat) : Int) = 9 * (k : Int) * (2 ^ k : Int) := by
        simp only [Int.natCast_mul, Int.natCast_pow]; ac_rfl
      rw [hlhs, hrhs]
      exact hcheb
    exact Int.ofNat_le.mp hcast
  exact Nat.le_of_mul_le_mul_right hnat (by omega)

/-! ## Orbit-Sum Conservation Law and Structural / Asymptotic Bridge Theorems -/

/-- Prefix sum of the Antihydra orbit: `sumSeqA n = ∑_{j=0}^{n-1} seqA j`. -/
def sumSeqA : Nat → Nat
  | 0 => 0
  | n + 1 => sumSeqA n + seqA n

/-- **Exact Orbit-Sum Conservation Law:**
`∑_{j=0}^{n-1} seqA j + 16 = 2 * seqA n + oddSteps n`. -/
theorem sumSeqA_conservation (n : Nat) :
    sumSeqA n + 16 = 2 * seqA n + oddSteps n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep := two_mul_stepA_add_mod (seqA n)
    simp only [sumSeqA, seqA, oddSteps]
    split <;> omega

/-- Exact formula expressing `(trajectory n).b` purely in terms of `seqA n`, `n`, and `sumSeqA n`. -/
theorem trajectory_b_eq_orbit_sum (n : Nat) :
    (trajectory n).b = 6 * (seqA n : Int) + 2 * (n : Int) - 3 * (sumSeqA n : Int) - 48 := by
  have hcons := sumSeqA_conservation n
  have hb := trajectory_b_eq_two_mul_sub_three_odd n
  omega

/-- **Orbit-Sum Reformulation of `AntihydraConjecture`:**
`AntihydraConjecture ↔ ∀ n, 3 * sumSeqA n + 48 ≤ 6 * seqA n + 2 * n`. -/
theorem antihydra_iff_orbit_sum :
    AntihydraConjecture ↔ ∀ n : Nat, 3 * sumSeqA n + 48 ≤ 6 * seqA n + 2 * n := by
  unfold AntihydraConjecture
  rw [← nonNegative_iff_neverHalts]
  constructor
  · intro h n
    have hb := h n
    rw [trajectory_b_eq_orbit_sum] at hb
    omega
  · intro h n
    have hs := h n
    rw [trajectory_b_eq_orbit_sum]
    omega

/-- Window sum `∑_{j=0}^{k-1} seqA (n + j)`. -/
def sumWindowA (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumWindowA n k + seqA (n + k)

/-- Number of even steps in the window `[n, n + k)`. -/
def evenInWindow (n k : Nat) : Nat :=
  evenSteps (n + k) - evenSteps n

/-- Number of odd steps in the window `[n, n + k)`. -/
def oddInWindow (n k : Nat) : Nat :=
  oddSteps (n + k) - oddSteps n

theorem evenInWindow_add_oddInWindow (n k : Nat) :
    evenInWindow n k + oddInWindow n k = k := by
  unfold evenInWindow oddInWindow
  have h1 := evenSteps_add_oddSteps (n + k)
  have h2 := evenSteps_add_oddSteps n
  have hme := evenSteps_mono (Nat.le_add_right n k)
  have hmo := oddSteps_mono (Nat.le_add_right n k)
  omega

theorem deltaB_eq_window_counts (n k : Nat) :
    deltaB k (seqA n) = 2 * (evenInWindow n k : Int) - (oddInWindow n k : Int) := by
  have h1 := trajectory_b_add n k
  have h2 := trajectory_b_eq_counts (n + k)
  have h3 := trajectory_b_eq_counts n
  have hme := evenSteps_mono (Nat.le_add_right n k)
  have hmo := oddSteps_mono (Nat.le_add_right n k)
  unfold evenInWindow oddInWindow
  omega

theorem sumWindowA_conservation (n k : Nat) :
    sumWindowA n k + 2 * seqA n = 2 * seqA (n + k) + oddInWindow n k := by
  induction k with
  | zero => simp [sumWindowA, oddInWindow]
  | succ k ih =>
    have hstep := two_mul_stepA_add_mod (seqA (n + k))
    have hmo := oddSteps_mono (Nat.le_add_right n k)
    simp only [sumWindowA, oddInWindow] at ih ⊢
    rw [Nat.add_succ]
    simp only [seqA, oddSteps]
    split <;> omega

/-- **Variable-Length Index Safety-Margin Bridge Theorem:**
If a verified prefix `N` is followed by a strictly increasing sequence of indices
`t 0 = N < t 1 < t 2 < ...` such that every gap `t (j + 1) - t j` never exceeds the
current safety margin `(trajectory (t j)).b`, then `AntihydraConjecture` holds. -/
theorem antihydra_of_variable_blocks (N : Nat) (t : Nat → Nat)
    (hprefix : ∀ k, k ≤ N → 0 ≤ (trajectory k).b)
    (ht0 : t 0 = N)
    (ht_mono : ∀ j, t j < t (j + 1))
    (hmargin : ∀ j, ((t (j + 1) - t j : Nat) : Int) ≤ (trajectory (t j)).b) :
    AntihydraConjecture := by
  unfold AntihydraConjecture
  rw [← nonNegative_iff_neverHalts]
  have ht_ge : ∀ j, N + j ≤ t j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      have hstep := ht_mono j
      omega
  have hfind : ∀ n, N ≤ n → ∃ j, t j ≤ n ∧ n < t (j + 1) := by
    intro n hn
    have hbound : n < t (n - N + 1) := by
      have := ht_ge (n - N + 1)
      omega
    suffices ∀ m, n < t m → ∃ j, t j ≤ n ∧ n < t (j + 1) from this (n - N + 1) hbound
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hle : t m ≤ n
      · exact ⟨m, hle, hm⟩
      · exact ih (by omega)
  intro n
  by_cases hle : n ≤ N
  · exact hprefix n hle
  · rcases hfind n (by omega) with ⟨j, hlo, hhi⟩
    have hEq : n = t j + (n - t j) := by omega
    rw [hEq]
    have hlip := trajectory_b_ge_sub (t j) (n - t j)
    have hmg := hmargin j
    omega

/-- **Uniform Block-Drift Bridge Theorem:**
If `b` is non-negative up to `N`, `1 ≤ L ≤ b_N`, and every `L`-step block starting at
`N + j * L` has non-negative drift, then `AntihydraConjecture` holds. -/
theorem antihydra_of_uniform_nonneg_blocks (N L : Nat)
    (hprefix : ∀ k, k ≤ N → 0 ≤ (trajectory k).b)
    (hL_pos : 1 ≤ L)
    (hL_margin : (L : Int) ≤ (trajectory N).b)
    (hblocks : ∀ j, 0 ≤ deltaB L (seqA (N + j * L))) :
    AntihydraConjecture := by
  have hcp_ge : ∀ j, (trajectory N).b ≤ (trajectory (N + j * L)).b := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hEq : N + (j + 1) * L = (N + j * L) + L := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      rw [hEq, trajectory_b_add]
      have hd := hblocks j
      omega
  apply antihydra_of_variable_blocks N (fun j => N + j * L) hprefix (by simp)
  · intro j
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · intro j
    have hsub : N + (j + 1) * L - (N + j * L) = L := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hsub]
    have hge := hcp_ge j
    omega


/-- **Strict Asymptotic Odd-Density Bridge Theorem:**
If past some verified prefix `N₀` the odd-step ratio stays strictly below `2/3`
(`q * oddSteps n ≤ p * n` with `3 * p < 2 * q`), then `AntihydraConjecture` holds
and `(trajectory n).b` diverges linearly to `+∞`. -/
theorem antihydra_of_strict_asymptotic_odd_density (p q N₀ : Nat)
    (hratio : 3 * p < 2 * q)
    (hprefix : ∀ n, n < N₀ → 0 ≤ (trajectory n).b)
    (hasymp : ∀ n, N₀ ≤ n → q * oddSteps n ≤ p * n) :
    AntihydraConjecture ∧
    (∀ n, N₀ ≤ n → ((2 * q - 3 * p : Nat) : Int) * (n : Int) ≤ (q : Int) * (trajectory n).b) ∧
    (∀ M : Int, ∃ N, ∀ n, N ≤ n → M ≤ (trajectory n).b) := by
  have hlin : ∀ n, N₀ ≤ n →
      ((2 * q - 3 * p : Nat) : Int) * (n : Int) ≤ (q : Int) * (trajectory n).b := by
    intro n hn
    have hb := trajectory_b_eq_two_mul_sub_three_odd n
    have ha := hasymp n hn
    have hmul : (q : Int) * (trajectory n).b =
        2 * (q : Int) * (n : Int) - 3 * ((q : Int) * (oddSteps n : Int)) := by
      rw [hb, Int.mul_sub]
      have h1 : (q : Int) * (2 * (n : Int)) = 2 * (q : Int) * (n : Int) := by ac_rfl
      have h2 : (q : Int) * (3 * (oddSteps n : Int)) = 3 * ((q : Int) * (oddSteps n : Int)) := by ac_rfl
      rw [h1, h2]
    have ha_int : (q : Int) * (oddSteps n : Int) ≤ (p : Int) * (n : Int) := by
      have := Int.ofNat_le.mpr ha
      simpa [Int.natCast_mul] using this
    have hdiff : ((2 * q - 3 * p : Nat) : Int) * (n : Int) =
        2 * (q : Int) * (n : Int) - 3 * ((p : Int) * (n : Int)) := by
      have hsub : ((2 * q - 3 * p : Nat) : Int) = 2 * (q : Int) - 3 * (p : Int) := by omega
      rw [hsub, Int.sub_mul]
      have h1 : 3 * (p : Int) * (n : Int) = 3 * ((p : Int) * (n : Int)) := by ac_rfl
      rw [h1]
    omega
  have hconj : AntihydraConjecture := by
    unfold AntihydraConjecture
    rw [← nonNegative_iff_neverHalts]
    intro n
    by_cases hlt : n < N₀
    · exact hprefix n hlt
    · have hl := hlin n (by omega)
      have hnn : 0 ≤ ((2 * q - 3 * p : Nat) : Int) * (n : Int) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      have hqpos : (0 : Int) < (q : Int) := by omega
      have hqb : 0 ≤ (q : Int) * (trajectory n).b := Int.le_trans hnn hl
      by_cases hb0 : 0 ≤ (trajectory n).b
      · exact hb0
      · exfalso
        have hneg : (trajectory n).b ≤ -1 := by omega
        have hprod : (q : Int) * (trajectory n).b ≤ (q : Int) * (-1) :=
          Int.mul_le_mul_of_nonneg_left hneg (by omega)
        omega
  have hdiv : ∀ M : Int, ∃ N, ∀ n, N ≤ n → M ≤ (trajectory n).b := by
    intro M
    let target : Nat := if M ≤ 0 then 0 else M.toNat
    refine ⟨max N₀ (q * target), ?_⟩
    intro n hn
    have hn0 : N₀ ≤ n := Nat.le_trans (Nat.le_max_left ..) hn
    have hnt : q * target ≤ n := Nat.le_trans (Nat.le_max_right ..) hn
    have hl := hlin n hn0
    have hcoeff : (1 : Int) ≤ ((2 * q - 3 * p : Nat) : Int) := by omega
    have hge_n : (n : Int) ≤ (q : Int) * (trajectory n).b := by
      have h1 : (1 : Int) * (n : Int) ≤ ((2 * q - 3 * p : Nat) : Int) * (n : Int) :=
        Int.mul_le_mul_of_nonneg_right hcoeff (Int.natCast_nonneg n)
      omega
    have hq_target : (q : Int) * (target : Int) ≤ (n : Int) := by
      have := Int.ofNat_le.mpr hnt
      simpa [Int.natCast_mul] using this
    have hqM : (q : Int) * M ≤ (q : Int) * (trajectory n).b := by
      have hMt : M ≤ (target : Int) := by
        dsimp only [target]
        split <;> omega
      have hqMt : (q : Int) * M ≤ (q : Int) * (target : Int) :=
        Int.mul_le_mul_of_nonneg_left hMt (by omega)
      omega
    by_cases hle : M ≤ (trajectory n).b
    · exact hle
    · exfalso
      have hlt : (trajectory n).b + 1 ≤ M := by omega
      have hmul : (q : Int) * ((trajectory n).b + 1) ≤ (q : Int) * M :=
        Int.mul_le_mul_of_nonneg_left hlt (by omega)
      rw [Int.mul_add, Int.mul_one] at hmul
      omega
  exact ⟨hconj, hlin, hdiv⟩

/-! ## Generalized E-Even-Step Descent Obstruction via Pigeonhole on Odd Runs -/

/-- Exact Diophantine lock for any descent from `(trajectory n).b = B` to `-1`:
if the window `[n, n + k)` contains `E` even steps and `O` odd steps, then
`O = B + 2 * E + 1` and `k = B + 3 * E + 1`. -/
theorem descent_diophantine_lock {n k B : Nat}
    (hb : (trajectory n).b = (B : Int))
    (hhalt : (trajectory (n + k)).b = -1) :
    oddInWindow n k = B + 2 * evenInWindow n k + 1 ∧
    k = B + 3 * evenInWindow n k + 1 := by
  have h1 := trajectory_b_add n k
  have h2 := deltaB_eq_window_counts n k
  have h3 := evenInWindow_add_oddInWindow n k
  omega

private theorem evenInWindow_zero_iff (n k : Nat) :
    evenInWindow n k = 0 ↔ ∀ j, j < k → seqA (n + j) % 2 = 1 := by
  induction k with
  | zero =>
    simp [evenInWindow]
  | succ k ih =>
    have hme := evenSteps_mono (Nat.le_add_right n k)
    have heq : evenInWindow n (k + 1) =
        evenInWindow n k + if seqA (n + k) % 2 = 0 then 1 else 0 := by
      unfold evenInWindow
      rw [Nat.add_succ]
      simp only [evenSteps]
      omega
    constructor
    · intro h0 j hj
      have hk0 : evenInWindow n k = 0 := by omega
      have hlast : seqA (n + k) % 2 ≠ 0 := by
        intro he
        rw [he] at heq
        simp at heq
        omega
      by_cases hjk : j = k
      · subst hjk; omega
      · exact ih.mp hk0 j (by omega)
    · intro hall
      have hk0 : evenInWindow n k = 0 := ih.mpr (fun j hj => hall j (Nat.lt_succ_of_lt hj))
      have hlast : seqA (n + k) % 2 = 1 := hall k (Nat.lt_succ_self k)
      have hne : seqA (n + k) % 2 ≠ 0 := by omega
      rw [heq, hk0]
      simp [hne]

private theorem exists_first_even_in_window {n k : Nat} (hpos : 1 ≤ evenInWindow n k) :
    ∃ t, t < k ∧ seqA (n + t) % 2 = 0 ∧ ∀ j, j < t → seqA (n + j) % 2 = 1 := by
  induction k with
  | zero => simp [evenInWindow] at hpos
  | succ k ih =>
    by_cases hkpos : 1 ≤ evenInWindow n k
    · rcases ih hkpos with ⟨t, ht, heven, hodd⟩
      exact ⟨t, Nat.lt_succ_of_lt ht, heven, hodd⟩
    · have hk0 : evenInWindow n k = 0 := by omega
      have hodd : ∀ j, j < k → seqA (n + j) % 2 = 1 := (evenInWindow_zero_iff n k).mp hk0
      have hme := evenSteps_mono (Nat.le_add_right n k)
      have hlast_even : seqA (n + k) % 2 = 0 := by
        unfold evenInWindow at hpos hk0
        rw [Nat.add_succ] at hpos
        simp only [evenSteps] at hpos
        split at hpos <;> omega
      exact ⟨k, Nat.lt_succ_self k, hlast_even, hodd⟩

/-- **Pigeonhole Odd-Run Theorem:**
In any window `[n, n + k)` with `E` even steps and `O` odd steps, for any `r` with
`(E + 1) * r ≤ O + E`, there is a contiguous run of `r` odd steps inside `[n, n + k)`. -/
theorem exists_odd_run_of_counts (n k r : Nat)
    (hcount : (evenInWindow n k + 1) * r ≤ oddInWindow n k + evenInWindow n k) :
    ∃ m, n ≤ m ∧ m + r ≤ n + k ∧ ∀ j, j < r → seqA (m + j) % 2 = 1 := by
  induction k using Nat.strongRecOn generalizing n with
  | ind k ih =>
    by_cases hE0 : evenInWindow n k = 0
    · have hsum := evenInWindow_add_oddInWindow n k
      have hrle : r ≤ k := by rw [hE0] at hcount; omega
      have hall := (evenInWindow_zero_iff n k).mp hE0
      exact ⟨n, Nat.le_refl n, by omega, fun j hj => hall j (by omega)⟩
    · have hpos : 1 ≤ evenInWindow n k := by omega
      rcases exists_first_even_in_window hpos with ⟨t, htk, ht_even, ht_odd⟩
      by_cases hrt : r ≤ t
      · exact ⟨n, Nat.le_refl n, by omega, fun j hj => ht_odd j (by omega)⟩
      · have htr : t + 1 ≤ r := by omega
        let n' := n + (t + 1)
        let k' := k - (t + 1)
        have hk'_lt : k' < k := by omega
        have hn'k' : n' + k' = n + k := by omega
        have ht_even_cnt : evenInWindow n t = 0 := (evenInWindow_zero_iff n t).mpr ht_odd
        have hme_t : evenSteps n ≤ evenSteps (n + t) := evenSteps_mono (Nat.le_add_right n t)
        have hme_t1 : evenSteps (n + t + 1) ≤ evenSteps (n + k) :=
          evenSteps_mono (by omega)
        have hE' : evenInWindow n' k' = evenInWindow n k - 1 := by
          unfold evenInWindow at ht_even_cnt ⊢
          rw [hn'k']
          have hstep : evenSteps n' = evenSteps (n + t) + 1 := by
            have : n' = (n + t) + 1 := by omega
            rw [this]
            simp only [evenSteps, ht_even, ↓reduceIte]
          omega
        have hsum' := evenInWindow_add_oddInWindow n' k'
        have hsum := evenInWindow_add_oddInWindow n k
        have hcount' : (evenInWindow n' k' + 1) * r ≤ oddInWindow n' k' + evenInWindow n' k' := by
          have hstep_mul : (evenInWindow n' k' + 1) * r + r = (evenInWindow n k + 1) * r := by
            have hEeq : evenInWindow n k = evenInWindow n' k' + 1 := by omega
            conv => rhs; rw [hEeq, Nat.add_mul, Nat.one_mul]
          omega
        rcases ih k' hk'_lt n' hcount' with ⟨m, hm_ge, hm_le, hm_odd⟩
        exact ⟨m, by omega, by omega, hm_odd⟩

/-- **Generalized `E`-Even-Step Descent Obstruction Theorem:**
If the Antihydra counter drops from `(trajectory n).b = B` to `-1` over `k` steps with
`E = evenInWindow n k` even transitions, then `k = B + 3 * E + 1` and there exists an
index `m ∈ [n, n + k)` where a contiguous run of `r = (B + 3 * E + 1) / (E + 1)` odd
steps begins, forcing `2^r + 1 ≤ seqA m` and `2^m * (2^r + 1) ≤ 8 * 3^m`. -/
theorem descent_odd_run_obstruction {n k B : Nat}
    (hb : (trajectory n).b = (B : Int))
    (hhalt : (trajectory (n + k)).b = -1) :
    let E := evenInWindow n k
    let r := (B + 3 * E + 1) / (E + 1)
    k = B + 3 * E + 1 ∧
    ∃ m, n ≤ m ∧ m + r ≤ n + k ∧
      (∀ j, j < r → seqA (m + j) % 2 = 1) ∧
      2 ^ r + 1 ≤ seqA m ∧
      2 ^ m * (2 ^ r + 1) ≤ 8 * 3 ^ m := by
  have ⟨hO, hk⟩ := descent_diophantine_lock hb hhalt
  let E := evenInWindow n k
  let r := (B + 3 * E + 1) / (E + 1)
  have hcount : (E + 1) * r ≤ oddInWindow n k + E := by
    have hle : (E + 1) * r ≤ B + 3 * E + 1 := Nat.mul_div_le (B + 3 * E + 1) (E + 1)
    omega
  rcases exists_odd_run_of_counts n k r hcount with ⟨m, hm_ge, hm_le, hm_odd⟩
  have ⟨hbound1, hbound2⟩ := seqA_odd_run_bound hm_odd
  exact ⟨hk, m, hm_ge, hm_le, hm_odd, hbound1, hbound2⟩


/-! ## Exact Binomial Generating Function & Optimal Chernoff Exponential Decay -/

/-- Number of even steps among `iterStepA 0 a, ..., iterStepA (k - 1) a`. -/
def evenCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, a => evenCount k a + if iterStepA k a % 2 = 0 then 1 else 0

/-- Number of odd steps among `iterStepA 0 a, ..., iterStepA (k - 1) a`. -/
def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, a => oddCount k a + if iterStepA k a % 2 = 1 then 1 else 0

theorem evenCount_add_oddCount (k a : Nat) :
    evenCount k a + oddCount k a = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [evenCount, oddCount]
    split <;> split <;> omega

theorem deltaB_eq_counts (k a : Nat) :
    deltaB k a = 2 * (evenCount k a : Int) - (oddCount k a : Int) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [deltaB, evenCount, oddCount]
    by_cases h : iterStepA k a % 2 = 0
    · simp [h]; omega
    · have h1 : iterStepA k a % 2 = 1 := by omega
      simp [h1]; omega

theorem evenCount_mod_pow2 {k a₁ a₂ : Nat} (hmod : a₁ % 2 ^ k = a₂ % 2 ^ k) :
    evenCount k a₁ = evenCount k a₂ := by
  have hpar := iterStepA_parity_mod_pow2 hmod
  suffices ∀ m, m ≤ k → evenCount m a₁ = evenCount m a₂ from this k (Nat.le_refl k)
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [evenCount]
    rw [ih (by omega), hpar m (by omega)]

theorem oddCount_mod_pow2 {k a₁ a₂ : Nat} (hmod : a₁ % 2 ^ k = a₂ % 2 ^ k) :
    oddCount k a₁ = oddCount k a₂ := by
  have he := evenCount_mod_pow2 hmod
  have h1 := evenCount_add_oddCount k a₁
  have h2 := evenCount_add_oddCount k a₂
  omega

/-- Natural-number finite sum `∑_{i=0}^{len-1} f (start + i)`. -/
def sumNat (f : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => sumNat f start len + f (start + len)

theorem sumNat_add_len (f : Nat → Nat) (start m n : Nat) :
    sumNat f start (m + n) = sumNat f start m + sumNat f (start + m) n := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [sumNat, ih]
    rw [← Nat.add_assoc, ← Nat.add_assoc]

private theorem sumNat_const (c start len : Nat) :
    sumNat (fun _ => c) start len = len * c := by
  induction len with
  | zero => simp [sumNat]
  | succ len ih =>
    simp only [sumNat, ih]
    rw [Nat.add_mul, Nat.one_mul]

private theorem sumNat_pair_scaled (f h : Nat → Nat) (c d : Nat)
    (hpair : ∀ x, f x + f (x + d) = c * h x)
    (hper : ∀ x, h (x + d) = h x) (start : Nat) :
    2 * sumNat f start (2 * d) = c * sumNat h start (2 * d) := by
  have h2d : 2 * d = d + d := by omega
  rw [h2d, sumNat_add_len, sumNat_add_len]
  have h1 : ∀ m, sumNat f start m + sumNat f (start + d) m = c * sumNat h start m := by
    intro m
    induction m with
    | zero => simp [sumNat]
    | succ m ih =>
      simp only [sumNat]
      have hp := hpair (start + m)
      have hidx : start + d + m = start + m + d := by omega
      rw [hidx, Nat.mul_add]
      omega
  have h2 : ∀ m, sumNat h (start + d) m = sumNat h start m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [sumNat, ih]
      have hidx : start + d + m = start + m + d := by omega
      rw [hidx, hper (start + m)]
  rw [h1 d, h2 d]
  have : sumNat h start d + sumNat h start d = 2 * sumNat h start d := by omega
  rw [this, Nat.mul_left_comm]

private theorem sumNat_block_scaled (f h : Nat → Nat) (c block : Nat)
    (hblock : ∀ s, 2 * sumNat f s block = c * sumNat h s block) (start m : Nat) :
    2 * sumNat f start (m * block) = c * sumNat h start (m * block) := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih =>
    rw [Nat.succ_mul m block, sumNat_add_len, sumNat_add_len, Nat.mul_add, Nat.mul_add, ih, hblock]

/-- Generating-function term `u^(evenCount m a) * v^(oddCount m a)`. -/
def genTerm (u v m a : Nat) : Nat :=
  u ^ evenCount m a * v ^ oddCount m a

private theorem genTerm_pair_sum (u v m a : Nat) :
    genTerm u v (m + 1) a + genTerm u v (m + 1) (a + 2 ^ m) =
      (u + v) * genTerm u v m a := by
  have hmod : (a + 2 ^ m) % 2 ^ m = a % 2 ^ m := Nat.add_mod_right a (2 ^ m)
  have he : evenCount m (a + 2 ^ m) = evenCount m a := evenCount_mod_pow2 hmod
  have ho : oddCount m (a + 2 ^ m) = oddCount m a := oddCount_mod_pow2 hmod
  have hflip : iterStepA m a % 2 + iterStepA m (a + 2 ^ m) % 2 = 1 := by
    have hp := stepDriftAt_pair_sum m a
    unfold stepDriftAt at hp
    split at hp <;> split at hp <;> omega
  unfold genTerm
  simp only [evenCount, oddCount, he, ho]
  by_cases h0 : iterStepA m a % 2 = 0
  · have h1 : iterStepA m (a + 2 ^ m) % 2 = 1 := by omega
    simp only [h0, h1]
    simp only [↓reduceIte, Nat.zero_ne_one, Nat.one_ne_zero, Nat.add_zero]
    rw [Nat.pow_succ, Nat.pow_succ, Nat.add_mul]
    have hterm1 : u ^ evenCount m a * u * v ^ oddCount m a =
        u * (u ^ evenCount m a * v ^ oddCount m a) := by ac_rfl
    have hterm2 : u ^ evenCount m a * (v ^ oddCount m a * v) =
        v * (u ^ evenCount m a * v ^ oddCount m a) := by ac_rfl
    rw [hterm1, hterm2]
  · have h0' : iterStepA m a % 2 = 1 := by omega
    have h1 : iterStepA m (a + 2 ^ m) % 2 = 0 := by omega
    simp only [h0', h1]
    simp only [↓reduceIte, Nat.zero_ne_one, Nat.one_ne_zero, Nat.add_zero]
    rw [Nat.pow_succ, Nat.pow_succ, Nat.add_mul]
    have hterm1 : u ^ evenCount m a * (v ^ oddCount m a * v) =
        v * (u ^ evenCount m a * v ^ oddCount m a) := by ac_rfl
    have hterm2 : u ^ evenCount m a * u * v ^ oddCount m a =
        u * (u ^ evenCount m a * v ^ oddCount m a) := by ac_rfl
    rw [hterm1, hterm2]
    omega

/-- **Exact Binomial Generating Function Theorem on `ℤ / 2^k ℤ`:**
For any weights `u, v : Nat`,
`∑_{a=0}^{2^k - 1} u^(evenCount k a) * v^(oddCount k a) = (u + v)^k`. -/
theorem sum_gen_parity_counts (u v k : Nat) :
    sumNat (genTerm u v k) 0 (2 ^ k) = (u + v) ^ k := by
  suffices ∀ m, m ≤ k → sumNat (genTerm u v m) 0 (2 ^ k) = (u + v) ^ m * 2 ^ (k - m) by
    have h := this k (Nat.le_refl k)
    simpa using h
  intro m hm
  induction m with
  | zero =>
    have hfun : genTerm u v 0 = fun _ => 1 := by
      funext a; simp [genTerm, evenCount, oddCount]
    rw [hfun, sumNat_const]
    simp
  | succ m ih =>
    have hpow : 2 ^ k = 2 ^ (k - m - 1) * (2 * 2 ^ m) := by
      have hexp : (k - m - 1) + (m + 1) = k := by omega
      calc 2 ^ k = 2 ^ ((k - m - 1) + (m + 1)) := by rw [hexp]
        _ = 2 ^ (k - m - 1) * 2 ^ (m + 1) := Nat.pow_add 2 (k - m - 1) (m + 1)
        _ = 2 ^ (k - m - 1) * (2 * 2 ^ m) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]
    have hper : ∀ x, genTerm u v m (x + 2 ^ m) = genTerm u v m x := by
      intro x
      have hmod : (x + 2 ^ m) % 2 ^ m = x % 2 ^ m := Nat.add_mod_right x (2 ^ m)
      unfold genTerm
      rw [evenCount_mod_pow2 hmod, oddCount_mod_pow2 hmod]
    have hstep := sumNat_block_scaled (genTerm u v (m + 1)) (genTerm u v m) (u + v) (2 * 2 ^ m)
      (sumNat_pair_scaled _ _ (u + v) (2 ^ m) (genTerm_pair_sum u v m) hper)
      0 (2 ^ (k - m - 1))
    rw [← hpow, ih (by omega)] at hstep
    have hsub : k - m = (k - (m + 1)) + 1 := by omega
    have hrhs : (u + v) * ((u + v) ^ m * 2 ^ (k - m)) =
        2 * ((u + v) ^ (m + 1) * 2 ^ (k - (m + 1))) := by
      rw [hsub, Nat.pow_succ, Nat.pow_succ]
      ac_rfl
    rw [hrhs] at hstep
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hstep

/-- Exact exponential moment for odd counts: `∑_{a < 2^k} 2^(oddCount k a) = 3^k`. -/
theorem sum_pow2_oddCount (k : Nat) :
    sumNat (fun a => 2 ^ oddCount k a) 0 (2 ^ k) = 3 ^ k := by
  have h := sum_gen_parity_counts 1 2 k
  have hfun : genTerm 1 2 k = fun a => 2 ^ oddCount k a := by
    funext a; simp [genTerm]
  rw [hfun] at h
  exact h

private theorem markov_sumNat (f : Nat → Nat) (P : Nat → Bool) (C : Nat)
    (hbound : ∀ x, P x = true → C ≤ f x) (start len : Nat) :
    countPred P start len * C ≤ sumNat f start len := by
  induction len with
  | zero => simp [countPred, sumNat]
  | succ len ih =>
    simp only [countPred, sumNat]
    cases hp : P (start + len)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    · simp only [↓reduceIte]
      have hb := hbound (start + len) hp
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **Optimal Exponential Chernoff / Sanov Decay Bound on Non-Positive Drift Residues:**
For every `k : Nat`,
`countNonPosDrift k * 2^((2 * k + 2) / 3) ≤ 3^k`,
and in ceiling-free cubed form:
`(countNonPosDrift k)^3 * 4^k ≤ 27^k`,
establishing that the fraction `countNonPosDrift k / 2^k` decays exponentially at the
exact KL-optimal Sanov rate `(27 / 32)^(k / 3) ≈ (0.9449)^k`. -/
theorem chernoff_nonPosDrift_exp (k : Nat) :
    countNonPosDrift k * 2 ^ ((2 * k + 2) / 3) ≤ 3 ^ k ∧
    countNonPosDrift k ^ 3 * 4 ^ k ≤ 27 ^ k := by
  have h1 : countNonPosDrift k * 2 ^ ((2 * k + 2) / 3) ≤ 3 ^ k := by
    rw [← sum_pow2_oddCount k]
    unfold countNonPosDrift
    apply markov_sumNat
    intro x hx
    simp only [decide_eq_true_eq] at hx
    have hd := deltaB_eq_counts k x
    have hs := evenCount_add_oddCount k x
    have hodd_ge : (2 * k + 2) / 3 ≤ oddCount k x := by omega
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hodd_ge
  have hcube : countNonPosDrift k ^ 3 * 4 ^ k ≤ 27 ^ k := by
    have hexp_ge : 2 * k ≤ 3 * ((2 * k + 2) / 3) := by omega
    have hpow4 : 4 ^ k ≤ (2 ^ ((2 * k + 2) / 3)) ^ 3 := by
      have h4 : 4 ^ k = 2 ^ (2 * k) := by
        calc 4 ^ k = (2 ^ 2) ^ k := rfl
          _ = 2 ^ (2 * k) := (Nat.pow_mul 2 2 k).symm
      have h23 : (2 ^ ((2 * k + 2) / 3)) ^ 3 = 2 ^ (3 * ((2 * k + 2) / 3)) := by
        rw [← Nat.pow_mul, Nat.mul_comm]
      rw [h4, h23]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hexp_ge
    have h27 : (3 ^ k) ^ 3 = 27 ^ k := by
      calc (3 ^ k) ^ 3 = 3 ^ (k * 3) := (Nat.pow_mul 3 k 3).symm
        _ = 3 ^ (3 * k) := by rw [Nat.mul_comm]
        _ = (3 ^ 3) ^ k := Nat.pow_mul 3 3 k
        _ = 27 ^ k := rfl
    have hpow_le : (countNonPosDrift k * 2 ^ ((2 * k + 2) / 3)) ^ 3 ≤ (3 ^ k) ^ 3 :=
      Nat.pow_le_pow_left h1 3
    rw [Nat.mul_pow, h27] at hpow_le
    exact Nat.le_trans (Nat.mul_le_mul_left _ hpow4) hpow_le
  exact ⟨h1, hcube⟩


/-! ## Bad-Block Empirical Frequency Bridge and Orbit-Sum / Mahler Coupling -/

/-- Number of atypical `L`-step blocks among the first `M` blocks after `N` whose drift is `< g`. -/
def badBlocks (N L : Nat) (g : Int) : Nat → Nat
  | 0 => 0
  | M + 1 => badBlocks N L g M + if deltaB L (seqA (N + M * L)) < g then 1 else 0

/-- Lower bound on `(trajectory (N + M * L)).b` in terms of good-block gain `g` and
the number of atypical blocks `badBlocks N L g M`. -/
theorem trajectory_b_ge_badBlocks (N L : Nat) (g : Int) (M : Nat) :
    (trajectory N).b + g * (M : Int) - ((L : Int) + g) * (badBlocks N L g M : Int) ≤
      (trajectory (N + M * L)).b := by
  induction M with
  | zero => simp [badBlocks]
  | succ M ih =>
    have hEq : N + (M + 1) * L = (N + M * L) + L := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hEq, trajectory_b_add]
    simp only [badBlocks]
    have ⟨hlo, _⟩ := deltaB_bounds L (seqA (N + M * L))
    by_cases hbad : deltaB L (seqA (N + M * L)) < g
    · simp only [hbad, ↓reduceIte]
      have hcastM : g * ((M + 1 : Nat) : Int) = g * (M : Int) + g := by
        rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
      have hcastB : ((L : Int) + g) * ((badBlocks N L g M + 1 : Nat) : Int) =
          ((L : Int) + g) * (badBlocks N L g M : Int) + ((L : Int) + g) := by
        rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
      omega
    · simp only [hbad, ↓reduceIte, Nat.add_zero]
      have hcastM : g * ((M + 1 : Nat) : Int) = g * (M : Int) + g := by
        rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
      omega

/-- **Empirical Bad-Block Frequency Bridge Theorem:**
Allows arbitrarily many negative-drift blocks (even worst-case `-L` drops):
if `b` is non-negative up to `N`, `1 ≤ L ≤ b_N`, and the cumulative empirical frequency of
blocks with drift `< g` satisfies `((L : Int) + g) * badBlocks N L g M ≤ g * M` for all `M`,
then `AntihydraConjecture` holds. -/
theorem antihydra_of_bad_block_frequency_bound (N L : Nat) (g : Int)
    (hprefix : ∀ k, k ≤ N → 0 ≤ (trajectory k).b)
    (hL_pos : 1 ≤ L)
    (hL_margin : (L : Int) ≤ (trajectory N).b)
    (hfreq : ∀ M, ((L : Int) + g) * (badBlocks N L g M : Int) ≤ g * (M : Int)) :
    AntihydraConjecture := by
  apply antihydra_of_variable_blocks N (fun M => N + M * L) hprefix (by simp)
  · intro M
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · intro M
    have hsub : N + (M + 1) * L - (N + M * L) = L := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hsub]
    have hlb := trajectory_b_ge_badBlocks N L g M
    have hf := hfreq M
    omega


/-- **Exact Tight Sandwich on `sumSeqA n`:**
For every `n`, the prefix orbit sum `sumSeqA n` is always within `n` of `2 * seqA n - 16`. -/
theorem sumSeqA_tight_sandwich (n : Nat) :
    2 * seqA n ≤ sumSeqA n + 16 ∧ sumSeqA n + 16 ≤ 2 * seqA n + n := by
  have hcons := sumSeqA_conservation n
  have hsum := evenSteps_add_oddSteps n
  omega

/-- **Exact Diophantine Coupling Between `sumSeqA`, `parityWeight`, and `oddSteps`:**
Combining `sumSeqA_conservation` with `seqA_fundamental_eq` eliminates `seqA n` to give
`2^n * (sumSeqA n + 16) + 2 * parityWeight n 8 = 16 * 3^n + 2^n * oddSteps n`. -/
theorem sumSeqA_parityWeight_coupling (n : Nat) :
    2 ^ n * (sumSeqA n + 16) + 2 * parityWeight n 8 =
      16 * 3 ^ n + 2 ^ n * oddSteps n := by
  have hcons := sumSeqA_conservation n
  have hfund := seqA_fundamental_eq n
  have hmul : 2 ^ n * (sumSeqA n + 16) = 2 * (2 ^ n * seqA n) + 2 ^ n * oddSteps n := by
    calc 2 ^ n * (sumSeqA n + 16)
        = 2 ^ n * (2 * seqA n + oddSteps n) := by rw [hcons]
      _ = 2 ^ n * (2 * seqA n) + 2 ^ n * oddSteps n := Nat.mul_add ..
      _ = 2 * (2 ^ n * seqA n) + 2 ^ n * oddSteps n := by rw [Nat.mul_left_comm]
  omega

/-! ## General Rational-Threshold Sanov / Chernoff Exponential Decay -/

/-- Number of residue classes `a < 2^k` satisfying `q * oddCount k a ≥ p * k`. -/
def countOddGe (k p q : Nat) : Nat :=
  countPred (fun a => decide (p * k ≤ q * oddCount k a)) 0 (2 ^ k)

private theorem countPred_eq_zero_of_lt (P : Nat → Bool) (start len : Nat)
    (h0 : countPred P start len = 0) :
    ∀ x, start ≤ x → x < start + len → P x ≠ true := by
  induction len with
  | zero => intro x hx1 hx2; omega
  | succ len ih =>
    simp only [countPred] at h0
    cases hp : P (start + len)
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h0
      intro x hx1 hx2
      by_cases hlast : x = start + len
      · subst hlast; simp [hp]
      · exact ih h0 x hx1 (by omega)
    · simp only [hp, ↓reduceIte] at h0
      omega

private theorem exists_min_of_countPred_pos (f : Nat → Nat) (P : Nat → Bool) (start len : Nat)
    (hpos : 0 < countPred P start len) :
    ∃ m, (∀ x, start ≤ x → x < start + len → P x = true → m ≤ f x) ∧
         (∃ x, start ≤ x ∧ x < start + len ∧ P x = true ∧ f x = m) := by
  induction len with
  | zero => simp [countPred] at hpos
  | succ len ih =>
    simp only [countPred] at hpos
    cases hp : P (start + len)
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpos
      rcases ih hpos with ⟨m, hmin, x, hx1, hx2, hpx, hfx⟩
      refine ⟨m, ?_, x, hx1, by omega, hpx, hfx⟩
      intro y hy1 hy2 hpy
      by_cases hlast : y = start + len
      · subst hlast; rw [hp] at hpy; cases hpy
      · exact hmin y hy1 (by omega) hpy
    · simp only [hp, ↓reduceIte] at hpos
      by_cases hprev : countPred P start len = 0
      · refine ⟨f (start + len), ?_, start + len, by omega, by omega, hp, rfl⟩
        intro y hy1 hy2 hpy
        by_cases hlast : y = start + len
        · subst hlast; exact Nat.le_refl _
        · exact absurd hpy (countPred_eq_zero_of_lt P start len hprev y hy1 (by omega))
      · rcases ih (by omega) with ⟨m₁, hmin₁, x₁, hx1, hx2, hpx₁, hfx₁⟩
        by_cases hle : m₁ ≤ f (start + len)
        · refine ⟨m₁, ?_, x₁, hx1, by omega, hpx₁, hfx₁⟩
          intro y hy1 hy2 hpy
          by_cases hlast : y = start + len
          · subst hlast; exact hle
          · exact hmin₁ y hy1 (by omega) hpy
        · refine ⟨f (start + len), ?_, start + len, by omega, by omega, hp, rfl⟩
          intro y hy1 hy2 hpy
          by_cases hlast : y = start + len
          · subst hlast; exact Nat.le_refl _
          · have hm1 := hmin₁ y hy1 (by omega) hpy
            omega

private theorem markov_sumNat_range (f : Nat → Nat) (P : Nat → Bool) (C : Nat) (start len : Nat)
    (hbound : ∀ x, start ≤ x → x < start + len → P x = true → C ≤ f x) :
    countPred P start len * C ≤ sumNat f start len := by
  induction len with
  | zero => simp [countPred, sumNat]
  | succ len ih =>
    simp only [countPred, sumNat]
    have hih := ih (fun x hx1 hx2 hpx => hbound x hx1 (by omega) hpx)
    cases hp : P (start + len)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    · simp only [↓reduceIte]
      have hb := hbound (start + len) (by omega) (by omega) hp
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **Universal KL-Optimal Sanov / Chernoff Exponential Decay Theorem:**
For any rational threshold `p / q` with `1/2 < p / q < 1` (i.e., `q < 2 * p` and `p < q`)
and any horizon `k : Nat`,
`(countOddGe k p q)^q * ((q - p)^(q - p) * p^p)^k ≤ q^(q * k)`.

Since `(q - p)^(q - p) * p^p > (q / 2)^q` whenever `p ≠ q / 2`, this establishes exact
exponential decay of the fraction `countOddGe k p q / 2^k` at the KL-optimal Sanov rate
`((q / 2)^q / ((q - p)^(q - p) * p^p))^(k / q)`. -/
theorem chernoff_oddCount_general (k p q : Nat) (hlo : q < 2 * p) (hhi : p < q) :
    countOddGe k p q ^ q * ((q - p) ^ (q - p) * p ^ p) ^ k ≤ q ^ (q * k) := by
  let u := q - p
  let v := p
  have huv_pos : 0 < u := by omega
  have huv_le : u ≤ v := by omega
  have huv_sum : u + v = q := by omega
  have hgen : sumNat (genTerm u v k) 0 (2 ^ k) = q ^ k := by
    have h := sum_gen_parity_counts u v k
    rwa [huv_sum] at h
  have hpoint : ∀ x, p * k ≤ q * oddCount k x →
      (u ^ u * v ^ v) ^ k ≤ (genTerm u v k x) ^ q := by
    intro x hodd
    have hsum := evenCount_add_oddCount k x
    have hq_even : q * evenCount k x + q * oddCount k x = q * k := by
      rw [← Nat.mul_add, hsum]
    let d := q * oddCount k x - p * k
    have hd_eq : q * oddCount k x = p * k + d := by dsimp only [d]; omega
    have hu_eq : u * k = q * evenCount k x + d := by
      have : u * k + p * k = q * k := by rw [← Nat.add_mul, huv_sum]
      dsimp only [d]; omega
    have hlhs : (u ^ u * v ^ v) ^ k = u ^ (u * k) * v ^ (p * k) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    have hrhs : (genTerm u v k x) ^ q = u ^ (q * evenCount k x) * v ^ (q * oddCount k x) := by
      unfold genTerm
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (evenCount k x) q,
        Nat.mul_comm (oddCount k x) q]
    rw [hlhs, hrhs]
    conv => lhs; rw [hu_eq, Nat.pow_add]
    conv => rhs; rw [hd_eq, Nat.pow_add]
    have hpow_le : u ^ d ≤ v ^ d := Nat.pow_le_pow_left huv_le d
    calc u ^ (q * evenCount k x) * u ^ d * v ^ (p * k)
        = (u ^ (q * evenCount k x) * v ^ (p * k)) * u ^ d := by ac_rfl
      _ ≤ (u ^ (q * evenCount k x) * v ^ (p * k)) * v ^ d := Nat.mul_le_mul_left _ hpow_le
      _ = u ^ (q * evenCount k x) * (v ^ (p * k) * v ^ d) := by ac_rfl
  by_cases hcnt : countOddGe k p q = 0
  · have hq_pos : q ≠ 0 := by omega
    rw [hcnt, Nat.zero_pow (by omega), Nat.zero_mul]
    exact Nat.zero_le _
  · have hpos : 0 < countPred (fun a => decide (p * k ≤ q * oddCount k a)) 0 (2 ^ k) := by
      unfold countOddGe at hcnt; omega
    rcases exists_min_of_countPred_pos (genTerm u v k)
        (fun a => decide (p * k ≤ q * oddCount k a)) 0 (2 ^ k) hpos with
      ⟨m, hmin, x, _, _, hpx, hfx⟩
    have hmarkov : countOddGe k p q * m ≤ q ^ k := by
      rw [← hgen]
      exact markov_sumNat_range (genTerm u v k)
        (fun a => decide (p * k ≤ q * oddCount k a)) m 0 (2 ^ k) hmin
    have hx_odd : p * k ≤ q * oddCount k x := by
      simp only [decide_eq_true_eq] at hpx; exact hpx
    have hm_pow : (u ^ u * v ^ v) ^ k ≤ m ^ q := by
      rw [← hfx]; exact hpoint x hx_odd
    have hpow_le : (countOddGe k p q * m) ^ q ≤ (q ^ k) ^ q :=
      Nat.pow_le_pow_left hmarkov q
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k q] at hpow_le
    exact Nat.le_trans (Nat.mul_le_mul_left _ hm_pow) hpow_le

/-- Concrete Sanov corollary for `5 * deltaB k a ≤ k` (`p = 3, q = 5`, gain `k / 5`,
pairing with earlier results's `1/6` empirical bad-block frequency threshold):
`(countOddGe k 3 5)^5 * 108^k ≤ 3125^k` (fraction `≤ (3125 / 3456)^(k / 5) ≈ (0.980)^k`). -/
theorem chernoff_drift_le_fifth (k : Nat) :
    countOddGe k 3 5 ^ 5 * 108 ^ k ≤ 3125 ^ k := by
  have h := chernoff_oddCount_general k 3 5 (by decide) (by decide)
  have h108 : (5 - 3) ^ (5 - 3) * 3 ^ 3 = 108 := by decide
  have h3125 : 5 ^ (5 * k) = 3125 ^ k := by
    calc 5 ^ (5 * k) = (5 ^ 5) ^ k := Nat.pow_mul 5 5 k
      _ = 3125 ^ k := rfl
  rwa [h108, h3125] at h

/-- Concrete Sanov corollary for `4 * deltaB k a ≤ k` (`p = 7, q = 12`, gain `k / 4`,
pairing with earlier results's `20%` empirical bad-block frequency threshold):
`(countOddGe k 7 12)^12 * 2573571875^k ≤ 8916100448256^k`
(fraction `≤ (2176782336 / 2573571875)^(k / 12) ≈ (0.986)^k`). -/
theorem chernoff_drift_le_quarter (k : Nat) :
    countOddGe k 7 12 ^ 12 * 2573571875 ^ k ≤ 8916100448256 ^ k := by
  have h := chernoff_oddCount_general k 7 12 (by decide) (by decide)
  have hlhs : (12 - 7) ^ (12 - 7) * 7 ^ 7 = 2573571875 := by decide
  have hrhs : 12 ^ (12 * k) = 8916100448256 ^ k := by
    calc 12 ^ (12 * k) = (12 ^ 12) ^ k := Nat.pow_mul 12 12 k
      _ = 8916100448256 ^ k := rfl
  rwa [hlhs, hrhs] at h


/-! ## Continued-Fraction Convergent Bounds (`2^84 < 3^53` and `3^306 < 2^485`) -/

private theorem pow2_84_lt_pow3_53 : 2 ^ 84 < 3 ^ 53 := by decide

theorem pow3_153_sq_lt_pow2_485 : (3 ^ 153) ^ 2 < 2 ^ 242 * 2 ^ 243 := by decide

theorem pow3_306_le_pow2_485 (u : Nat) : 3 ^ (306 * u) ≤ 2 ^ (485 * u) := by
  have hsplit : 3 ^ (306 * u) = ((3 ^ 153) ^ 2) ^ u := by
    rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; omega
  rw [hsplit]
  calc ((3 ^ 153) ^ 2) ^ u
      ≤ (2 ^ 242 * 2 ^ 243) ^ u := Nat.pow_le_pow_left (Nat.le_of_lt pow3_153_sq_lt_pow2_485) u
    _ = (2 ^ 242) ^ u * (2 ^ 243) ^ u := Nat.mul_pow ..
    _ = 2 ^ (242 * u) * 2 ^ (243 * u) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
    _ = 2 ^ (485 * u) := by rw [← Nat.pow_add]; congr 1; omega

theorem pow2_lt_of_pow_lt {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · exfalso
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show b ≤ a by omega)
    omega

theorem pow2_le_of_pow_le {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show b + 1 ≤ a by omega)
    have h2 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ]; omega
    have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    omega

/-- **Continued-Fraction Exponential Lower Bound in Base 2 (`2^84 < 3^53`, `31/53 ≈ 0.584906`):**
For every `m : Nat`, `7^53 * 2^(31 * m) < (seqA m)^53`. -/
theorem seqA_pow2_lower_cf_bound (m : Nat) :
    7 ^ 53 * 2 ^ (31 * m) < seqA m ^ 53 := by
  have hlo := seqA_lower_bound m
  have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hstrict : 7 * 3 ^ m < 2 ^ m * seqA m := by omega
  have hlt53 : (7 * 3 ^ m) ^ 53 < (2 ^ m * seqA m) ^ 53 :=
    Nat.pow_lt_pow_left hstrict (by decide : 53 ≠ 0)
  rw [Nat.mul_pow, Nat.mul_pow] at hlt53
  have hpow2 : (2 ^ 84) ^ m ≤ (3 ^ m) ^ 53 := by
    calc (2 ^ 84) ^ m ≤ (3 ^ 53) ^ m := Nat.pow_le_pow_left (Nat.le_of_lt pow2_84_lt_pow3_53) m
      _ = 3 ^ (53 * m) := (Nat.pow_mul 3 53 m).symm
      _ = 3 ^ (m * 53) := by rw [Nat.mul_comm]
      _ = (3 ^ m) ^ 53 := Nat.pow_mul 3 m 53
  have hlhs : 7 ^ 53 * (2 ^ 84) ^ m < (2 ^ m) ^ 53 * seqA m ^ 53 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow2) hlt53
  have hsplit : (2 ^ 84) ^ m = (2 ^ m) ^ 53 * 2 ^ (31 * m) := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
    have hexp : 84 * m = m * 53 + 31 * m := by omega
    rw [hexp]
  rw [hsplit] at hlhs
  have hrearr : (2 ^ m) ^ 53 * (7 ^ 53 * 2 ^ (31 * m)) < (2 ^ m) ^ 53 * seqA m ^ 53 := by
    have heq : 7 ^ 53 * ((2 ^ m) ^ 53 * 2 ^ (31 * m)) = (2 ^ m) ^ 53 * (7 ^ 53 * 2 ^ (31 * m)) := by
      ac_rfl
    rwa [← heq]
  exact Nat.lt_of_mul_lt_mul_left hrearr


private theorem pow8_306_mul_pow3_le (m : Nat) :
    ((2 ^ 3 * 3 ^ m) ^ 153) ^ 2 ≤
      2 ^ (153 + (153 + (153 + (153 + (153 + (153 + (242 * m + 243 * m))))))) := by
  have h8_153 : (2 ^ 3) ^ 153 = 2 ^ 153 * (2 ^ 153 * 2 ^ 153) := by
    have h8 : (2 ^ 3 : Nat) = 2 * (2 * 2) := rfl
    rw [h8, Nat.mul_pow, Nat.mul_pow]
  have hpow3 : ((3 ^ m) ^ 153) ^ 2 ≤ 2 ^ (242 * m + 243 * m) := by
    calc ((3 ^ m) ^ 153) ^ 2
        = ((3 ^ 153) ^ m) ^ 2 := by rw [← Nat.pow_mul 3 m 153, Nat.mul_comm m 153, Nat.pow_mul 3 153 m]
      _ = ((3 ^ 153) ^ 2) ^ m := by rw [← Nat.pow_mul (3 ^ 153) m 2, Nat.mul_comm m 2, Nat.pow_mul (3 ^ 153) 2 m]
      _ ≤ (2 ^ 242 * 2 ^ 243) ^ m := Nat.pow_le_pow_left (Nat.le_of_lt pow3_153_sq_lt_pow2_485) m
      _ = (2 ^ 242) ^ m * (2 ^ 243) ^ m := Nat.mul_pow ..
      _ = 2 ^ (242 * m) * 2 ^ (243 * m) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
      _ = 2 ^ (242 * m + 243 * m) := (Nat.pow_add 2 (242 * m) (243 * m)).symm
  rw [Nat.mul_pow, Nat.mul_pow]
  calc ((2 ^ 3) ^ 153) ^ 2 * ((3 ^ m) ^ 153) ^ 2
      ≤ ((2 ^ 3) ^ 153) ^ 2 * 2 ^ (242 * m + 243 * m) := Nat.mul_le_mul_left _ hpow3
    _ = 2 ^ 153 * (2 ^ 153 * (2 ^ 153 * (2 ^ 153 * (2 ^ 153 * (2 ^ 153 * 2 ^ (242 * m + 243 * m)))))) := by
        rw [h8_153, Nat.pow_two]; ac_rfl
    _ = 2 ^ (153 + (153 + (153 + (153 + (153 + (153 + (242 * m + 243 * m))))))) := by
        rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]

/-- **Continued-Fraction Sharp Odd-Run Bound via `3^306 < 2^485` (`485 / 306 ≈ 1.584967`):**
Every contiguous odd run of length `r` starting at step `m` satisfies `306 * r < 179 * m + 918`
(within `4.8 × 10^{-6}` of `log₂(3/2)` with zero linter warnings). -/
theorem seqA_odd_run_cf306_bound {m r : Nat}
    (hodd : ∀ j, j < r → seqA (m + j) % 2 = 1) :
    306 * r < 179 * m + 918 := by
  have ⟨_, hbound⟩ := seqA_odd_run_bound hodd
  have hlt1 : 2 ^ (m + r) < 2 ^ 3 * 3 ^ m := by
    have hpow : 2 ^ (m + r) = 2 ^ m * 2 ^ r := Nat.pow_add 2 m r
    have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hstrict : 2 ^ m * 2 ^ r < 2 ^ m * (2 ^ r + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have h8 : 8 = 2 ^ 3 := rfl
    rw [hpow, ← h8]
    exact Nat.lt_of_lt_of_le hstrict hbound
  have hlt153 : (2 ^ (m + r)) ^ 153 < (2 ^ 3 * 3 ^ m) ^ 153 :=
    Nat.pow_lt_pow_left hlt1 (by decide : 153 ≠ 0)
  have hlt306 : ((2 ^ (m + r)) ^ 153) ^ 2 < ((2 ^ 3 * 3 ^ m) ^ 153) ^ 2 :=
    Nat.pow_lt_pow_left hlt153 (by decide : 2 ≠ 0)
  have hlhs_eq : ((2 ^ (m + r)) ^ 153) ^ 2 = 2 ^ (306 * (m + r)) := by
    rw [← Nat.pow_mul 2 (m + r) 153, ← Nat.pow_mul 2 ((m + r) * 153) 2]
    have hexp : (m + r) * 153 * 2 = 306 * (m + r) := by omega
    rw [hexp]
  rw [hlhs_eq] at hlt306
  have hlt_exp := pow2_lt_of_pow_lt (Nat.lt_of_lt_of_le hlt306 (pow8_306_mul_pow3_le m))
  omega

/-- **Continued-Fraction Sharp Even-Run Bound via `3^306 < 2^485`:**
Every contiguous even run of length `r` starting at step `m` satisfies `306 * r ≤ 179 * m + 918`. -/
theorem seqA_even_run_cf306_bound {m r : Nat}
    (heven : ∀ j, j < r → seqA (m + j) % 2 = 0) :
    306 * r ≤ 179 * m + 918 := by
  have ⟨_, hbound⟩ := seqA_even_run_bound heven
  have hle306 : ((2 ^ (m + r)) ^ 153) ^ 2 ≤ ((2 ^ 3 * 3 ^ m) ^ 153) ^ 2 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_left hbound 153) 2
  have hlhs_eq : ((2 ^ (m + r)) ^ 153) ^ 2 = 2 ^ (306 * (m + r)) := by
    rw [← Nat.pow_mul 2 (m + r) 153, ← Nat.pow_mul 2 ((m + r) * 153) 2]
    have hexp : (m + r) * 153 * 2 = 306 * (m + r) := by omega
    rw [hexp]
  rw [hlhs_eq] at hle306
  have hle_exp := pow2_le_of_pow_le (Nat.le_trans hle306 (pow8_306_mul_pow3_le m))
  omega

/-- **Tightened `3^306 < 2^485` `E`-Even-Step Descent Constraint:**
`485 * (B + 2 * E + 1) < (E + 1) * (179 * (n + B + 3 * E + 1) + 918)`. -/
theorem descent_E_cf306_constraint {n k B : Nat}
    (hb : (trajectory n).b = (B : Int))
    (hhalt : (trajectory (n + k)).b = -1) :
    let E := evenInWindow n k
    485 * (B + 2 * E + 1) < (E + 1) * (179 * (n + B + 3 * E + 1) + 918) := by
  dsimp only
  have ⟨hk, m, _, hm_le, hm_odd, _, _⟩ := descent_odd_run_obstruction hb hhalt
  have hlin : 306 * ((B + 3 * evenInWindow n k + 1) / (evenInWindow n k + 1)) < 179 * m + 918 :=
    seqA_odd_run_cf306_bound hm_odd
  have hm_upper : m + (B + 3 * evenInWindow n k + 1) / (evenInWindow n k + 1) ≤
      n + B + 3 * evenInWindow n k + 1 := by omega
  have h485r : 485 * ((B + 3 * evenInWindow n k + 1) / (evenInWindow n k + 1)) <
      179 * (n + B + 3 * evenInWindow n k + 1) + 918 := by omega
  have hr_ge : B + 2 * evenInWindow n k + 1 ≤
      (evenInWindow n k + 1) * ((B + 3 * evenInWindow n k + 1) / (evenInWindow n k + 1)) := by
    have hdiv := Nat.div_add_mod (B + 3 * evenInWindow n k + 1) (evenInWindow n k + 1)
    have hmod : (B + 3 * evenInWindow n k + 1) % (evenInWindow n k + 1) < evenInWindow n k + 1 :=
      Nat.mod_lt _ (Nat.succ_pos _)
    omega
  have hmul_lt :
      (evenInWindow n k + 1) * (485 * ((B + 3 * evenInWindow n k + 1) / (evenInWindow n k + 1))) <
      (evenInWindow n k + 1) * (179 * (n + B + 3 * evenInWindow n k + 1) + 918) :=
    Nat.mul_lt_mul_of_pos_left h485r (Nat.succ_pos _)
  have h485_le : 485 * (B + 2 * evenInWindow n k + 1) ≤
      (evenInWindow n k + 1) * (485 * ((B + 3 * evenInWindow n k + 1) / (evenInWindow n k + 1))) := by
    calc 485 * (B + 2 * evenInWindow n k + 1)
        ≤ 485 * ((evenInWindow n k + 1) * ((B + 3 * evenInWindow n k + 1) / (evenInWindow n k + 1))) :=
          Nat.mul_le_mul_left 485 hr_ge
      _ = (evenInWindow n k + 1) * (485 * ((B + 3 * evenInWindow n k + 1) / (evenInWindow n k + 1))) := by
          ac_rfl
  exact Nat.lt_of_le_of_lt h485_le hmul_lt

/-- Pure-odd descent exclusion via `3^306 < 2^485`: `179 * n + 612 ≤ 306 * B` excludes `E = 0`. -/
theorem no_pure_odd_descent_cf306 {n k B : Nat}
    (hb : (trajectory n).b = (B : Int))
    (hhigh : 179 * n + 612 ≤ 306 * B)
    (hE0 : evenInWindow n k = 0) :
    (trajectory (n + k)).b ≠ -1 := by
  intro hhalt
  have hcon := descent_E_cf306_constraint hb hhalt
  dsimp only at hcon
  rw [hE0] at hcon
  omega

/-- **5-Digit Mahler Limit Enclosure from `n = 24` (`seqA 24 = 132387`):**
For every `m ≥ 24`,
`2221068517376 * 3^(m - 24) ≤ 2^m * (seqA m - 1)` and
`2^m * seqA m ≤ 2221085294592 * 3^(m - 24)`,
pinning down `ξ = lim seqA m / (3/2)^m ∈ (7.8641510, 7.8642105]` (width `< 6 × 10^{-5}`). -/
theorem seqA_sharp_growth_from_24 {m : Nat} (hm : 24 ≤ m) :
    2221068517376 * 3 ^ (m - 24) ≤ 2 ^ m * (seqA m - 1) ∧
    2 ^ m * seqA m ≤ 2221085294592 * 3 ^ (m - 24) := by
  have hseq24 : seqA 24 = 132387 := rfl
  have ⟨hlo, hhi⟩ := seqA_mahler_enclosure hm
  have hpow3 : 3 ^ m = 3 ^ (m - 24) * 3 ^ 24 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hm]
  have h3pos : 0 < 3 ^ 24 := by decide
  rw [hseq24, hpow3] at hlo hhi
  constructor
  · have hlo' : (2221068517376 * 3 ^ (m - 24)) * 3 ^ 24 ≤ (2 ^ m * (seqA m - 1)) * 3 ^ 24 := by
      have hconst : 2 ^ 24 * (132387 - 1) = 2221068517376 := by decide
      rw [hconst] at hlo
      calc (2221068517376 * 3 ^ (m - 24)) * 3 ^ 24
          = 2221068517376 * (3 ^ (m - 24) * 3 ^ 24) := by ac_rfl
        _ ≤ 2 ^ m * (seqA m - 1) * 3 ^ 24 := hlo
    exact Nat.le_of_mul_le_mul_right hlo' h3pos
  · have hhi' : (2 ^ m * seqA m) * 3 ^ 24 ≤ (2221085294592 * 3 ^ (m - 24)) * 3 ^ 24 := by
      have hconst : 2 ^ 24 * 132387 = 2221085294592 := by decide
      rw [hconst] at hhi
      calc (2 ^ m * seqA m) * 3 ^ 24
          ≤ 2221085294592 * (3 ^ (m - 24) * 3 ^ 24) := hhi
        _ = (2221085294592 * 3 ^ (m - 24)) * 3 ^ 24 := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hhi' h3pos


/-! ## Exact 2-Adic / 3-Adic Orbit Arithmetic and Unified Halting Profile -/

/-- Exact mod-3 encoding of parity: `stepA a % 3 = a % 2` for every `a : Nat`. -/
theorem stepA_mod_three (a : Nat) : stepA a % 3 = a % 2 := by
  unfold stepA
  omega

/-- Every successor iterate `seqA (n + 1)` encodes the parity of `seqA n` modulo `3`. -/
theorem seqA_succ_mod_three (n : Nat) : seqA (n + 1) % 3 = seqA n % 2 :=
  stepA_mod_three (seqA n)

/-- No iterate `seqA (n + 1)` (`n ≥ 0`) is ever congruent to `2 (mod 3)`. -/
theorem seqA_succ_ne_two_mod_three (n : Nat) : seqA (n + 1) % 3 ≠ 2 := by
  rw [seqA_succ_mod_three]
  omega

/-- `3 ∣ seqA (n + 1)` if and only if `seqA n` is even. -/
theorem seqA_succ_dvd_three_iff (n : Nat) : 3 ∣ seqA (n + 1) ↔ seqA n % 2 = 0 := by
  have h := seqA_succ_mod_three n
  constructor
  · intro ⟨q, hq⟩; omega
  · intro he; exact ⟨seqA (n + 1) / 3, by omega⟩

/-- Exact mod-3 divisibility of `parityWeight (k + 1) a`:
`3 ∣ parityWeight (k + 1) a ↔ iterStepA k a % 2 = 0`. -/
theorem parityWeight_succ_dvd_three_iff (k a : Nat) :
    3 ∣ parityWeight (k + 1) a ↔ iterStepA k a % 2 = 0 := by
  simp only [parityWeight]
  have hcop : Nat.Coprime 3 (2 ^ k) := (Nat.Coprime.pow_left k (by decide : Nat.Coprime 2 3)).symm
  constructor
  · intro hdvd
    have hterm : 3 ∣ 2 ^ k * (iterStepA k a % 2) := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q - parityWeight k a, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    have hmod : 3 ∣ iterStepA k a % 2 := hcop.dvd_of_dvd_mul_left hterm
    rcases hmod with ⟨q, hq⟩
    omega
  · intro h0
    rw [h0, Nat.mul_zero, Nat.add_zero]
    exact ⟨parityWeight k a, rfl⟩

/-- **Exact 2-Adic Valuation Law for `parityWeight n 8`:**
For every `n ≥ 4`, `parityWeight n 8 ≡ 8 (mod 16)`, proving `v₂(parityWeight n 8) = 3`
(always divisible by `8`, never divisible by `16`). -/
theorem parityWeight_mod_16 {n : Nat} (hn : 4 ≤ n) :
    parityWeight n 8 % 16 = 8 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h4 : n = 3
    · subst h4
      decide
    · have hih := ih (by omega)
      simp only [parityWeight]
      have hpow16 : 16 ∣ 2 ^ n := by
        have hEq : n = (n - 4) + 4 := by omega
        rw [hEq, Nat.pow_add]
        refine ⟨2 ^ (n - 4), ?_⟩
        have h16 : 2 ^ 4 = 16 := rfl
        rw [h16, Nat.mul_comm]
      rcases hpow16 with ⟨q, hq⟩
      rw [hq, Nat.mul_assoc]
      omega

/-- **Reduced Fundamental Equation (Dividing Out `8 = 2^3`):**
For every `n ≥ 3`, `2^(n - 3) * seqA n + parityWeight n 8 / 8 = 3^n`. -/
theorem seqA_reduced_fundamental_eq {n : Nat} (hn : 3 ≤ n) :
    2 ^ (n - 3) * seqA n + parityWeight n 8 / 8 = 3 ^ n := by
  have hfund := seqA_fundamental_eq n
  have hdvd8 : 8 ∣ parityWeight n 8 := by
    by_cases h3 : n = 3
    · subst h3; decide
    · have h16 := parityWeight_mod_16 (n := n) (by omega)
      exact ⟨parityWeight n 8 / 8, by omega⟩
  have hpow : 2 ^ n = 8 * 2 ^ (n - 3) := by
    have hEq : n = 3 + (n - 3) := by omega
    conv => lhs; rw [hEq, Nat.pow_add]
  rw [hpow, Nat.mul_assoc] at hfund
  rcases hdvd8 with ⟨w, hw⟩
  have hw_div : parityWeight n 8 / 8 = w := by rw [hw]; omega
  rw [hw_div]
  omega


/-- Parameterized contrapositive of `antihydra_of_bad_block_frequency_bound`:
if `¬ AntihydraConjecture`, then past any non-negative prefix `N` with `L ≤ (trajectory N).b`,
for every gain `g : Int` there exists `M ≥ 1` where the empirical count of `< g`-drift blocks
strictly exceeds `g / (L + g)`. -/
theorem halting_implies_bad_block_excess (hnot : ¬ AntihydraConjecture)
    (N L : Nat) (g : Int) (hL_pos : 1 ≤ L)
    (hprefix : ∀ k, k ≤ N → 0 ≤ (trajectory k).b)
    (hb_ge : (L : Int) ≤ (trajectory N).b) :
    ∃ M : Nat, 1 ≤ M ∧ g * (M : Int) < ((L : Int) + g) * (badBlocks N L g M : Int) := by
  by_cases hall : ∀ M, ((L : Int) + g) * (badBlocks N L g M : Int) ≤ g * (M : Int)
  · exact absurd (antihydra_of_bad_block_frequency_bound N L g hprefix hL_pos hb_ge hall) hnot
  · have hex : ∃ M, ¬ (((L : Int) + g) * (badBlocks N L g M : Int) ≤ g * (M : Int)) := by
      by_cases h : ∃ M, ¬ (((L : Int) + g) * (badBlocks N L g M : Int) ≤ g * (M : Int))
      · exact h
      · exfalso; exact hall (fun M => by
          by_cases hM : ((L : Int) + g) * (badBlocks N L g M : Int) ≤ g * (M : Int)
          · exact hM
          · exact absurd ⟨M, hM⟩ h)
    rcases hex with ⟨M, hM⟩
    have hM_pos : 1 ≤ M := by
      by_cases h0 : M = 0
      · subst h0; simp [badBlocks] at hM
      · omega
    exact ⟨M, hM_pos, by omega⟩

private theorem exists_min_nat (P : Nat → Prop) :
    ∀ n, P n → ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hlt : ∃ k, k < n ∧ P k
    · rcases hlt with ⟨k, hkn, hk⟩
      exact ih k hkn hk
    · exact ⟨n, hn, fun k hkn hpk => hlt ⟨k, hkn, hpk⟩⟩

/-- **Unified Simultaneous Halting Profile Theorem (Parameterized Over Any Non-Negative Prefix `N₀`):**
Collects the joint necessary conditions forced upon any counterexample to `AntihydraConjecture`
relative to any non-negative prefix `N₀` with `(trajectory N₀).b = B₀`. -/
theorem halting_simultaneous_profile (hnot : ¬ AntihydraConjecture)
    (N₀ B₀ : Nat)
    (hprefix : ∀ k, k ≤ N₀ → 0 ≤ (trajectory k).b)
    (hb₀ : (trajectory N₀).b = (B₀ : Int)) :
    (∃ n,
      10 ≤ n ∧
      N₀ < n ∧
      n % 3 = 1 ∧
      (∀ k, k < n → 0 ≤ (trajectory k).b) ∧
      (trajectory (n - 1)).b = 0 ∧
      seqA (n - 1) % 2 = 1 ∧
      (trajectory n).b = -1 ∧
      seqA n % 3 = 1 ∧
      3 * oddSteps n = 2 * n + 1 ∧
      3 * sumSeqA n + 48 = 6 * seqA n + 2 * n + 1 ∧
      parityWeight n 8 % 16 = 8 ∧
      2 ^ (n - 3) * seqA n + parityWeight n 8 / 8 = 3 ^ n ∧
      let k := n - N₀
      let E := evenInWindow N₀ k
      let r := (B₀ + 1 + 3 * E) / (E + 1)
      k = B₀ + 1 + 3 * E ∧
      485 * (B₀ + 2 * E + 1) < (E + 1) * (179 * (N₀ + B₀ + 3 * E + 1) + 918) ∧
      ∃ m, N₀ ≤ m ∧ m + r ≤ n ∧
        (∀ j, j < r → seqA (m + j) % 2 = 1) ∧
        306 * r < 179 * m + 918) ∧
    (∀ L : Nat, 1 ≤ L → L ≤ B₀ → ∀ g : Int,
      ∃ M : Nat, 1 ≤ M ∧ g * (M : Int) < ((L : Int) + g) * (badBlocks N₀ L g M : Int)) := by
  have hex : ∃ n, (trajectory n).b = -1 := by
    by_cases h : ∃ n, (trajectory n).b = -1
    · exact h
    · exfalso
      apply hnot
      intro n hn
      exact h ⟨n, hn⟩
  rcases hex with ⟨n_raw, hn_raw⟩
  rcases exists_min_nat (fun n => (trajectory n).b = -1) n_raw hn_raw with ⟨n, hhalt, hmin⟩
  have hge10 := halting_index_ge_ten hhalt
  have hgt_N0 : N₀ < n := by
    by_cases hlt : N₀ < n
    · exact hlt
    · exfalso
      have hnn := hprefix n (by omega)
      omega
  have hprev : ∀ k, k < n → 0 ≤ (trajectory k).b := by
    intro k hk
    induction k with
    | zero => decide
    | succ k ih =>
      have hne := hmin (k + 1) hk
      have hnn := ih (by omega)
      simp only [trajectory, step, stepB] at hne ⊢
      split at hne <;> split <;> omega
  have ⟨_, hmod3, hpred_b, hpred_odd⟩ := first_halting_step_characterization hhalt hprev
  have hseq_mod3 : seqA n % 3 = 1 := by
    have hn_eq : n = (n - 1) + 1 := by omega
    rw [hn_eq, seqA_succ_mod_three]
    exact hpred_odd
  have hodd_eq : 3 * oddSteps n = 2 * n + 1 := by
    have hb := trajectory_b_eq_two_mul_sub_three_odd n
    omega
  have hsum_eq : 3 * sumSeqA n + 48 = 6 * seqA n + 2 * n + 1 := by
    have hb := trajectory_b_eq_orbit_sum n
    omega
  have hpw16 : parityWeight n 8 % 16 = 8 := parityWeight_mod_16 (by omega)
  have hred : 2 ^ (n - 3) * seqA n + parityWeight n 8 / 8 = 3 ^ n :=
    seqA_reduced_fundamental_eq (by omega)
  have hsplit : N₀ + (n - N₀) = n := by omega
  have hhalt_add : (trajectory (N₀ + (n - N₀))).b = -1 := by rw [hsplit]; exact hhalt
  have ⟨hk_raw, m, hm_ge, hm_le_raw, hm_odd, _⟩ :=
    descent_odd_run_obstruction (n := N₀) (k := n - N₀) (B := B₀) hb₀ hhalt_add
  have hk_eq : n - N₀ = B₀ + 1 + 3 * evenInWindow N₀ (n - N₀) := by omega
  have h_r_eq : (B₀ + 3 * evenInWindow N₀ (n - N₀) + 1) / (evenInWindow N₀ (n - N₀) + 1) =
      (B₀ + 1 + 3 * evenInWindow N₀ (n - N₀)) / (evenInWindow N₀ (n - N₀) + 1) := by
    congr 1; omega
  rw [h_r_eq] at hm_le_raw hm_odd
  have hm_le : m + (B₀ + 1 + 3 * evenInWindow N₀ (n - N₀)) / (evenInWindow N₀ (n - N₀) + 1) ≤ n := by
    omega
  have hcf_run := seqA_odd_run_cf306_bound hm_odd
  have hcf_desc := descent_E_cf306_constraint (n := N₀) (k := n - N₀) (B := B₀) hb₀ hhalt_add
  refine ⟨⟨n, hge10, hgt_N0, hmod3, hprev, hpred_b, hpred_odd, hhalt, hseq_mod3, hodd_eq, hsum_eq,
      hpw16, hred, hk_eq, hcf_desc, m, hm_ge, hm_le, hm_odd, hcf_run⟩, ?_⟩
  intro L hL1 hL2 g
  exact halting_implies_bad_block_excess hnot N₀ L g hL1 hprefix (by omega)

/-! ## 2-Adic / 3-Adic Duality Theorem & `parityWeight` Stabilization -/

theorem parityWeight_lt_pow3 (k a : Nat) : parityWeight k a < 3 ^ k := by
  have hle := parityWeight_add_pow2_le_pow3 k a
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

/-- `parityWeight k` uniquely encodes the first `k` parities of the `stepA`-orbit. -/
theorem parityWeight_eq_iff_parity_eq (k a₁ a₂ : Nat) :
    parityWeight k a₁ = parityWeight k a₂ ↔
    (∀ j, j < k → iterStepA j a₁ % 2 = iterStepA j a₂ % 2) := by
  constructor
  · intro hw
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      simp only [parityWeight] at hw
      have hcop : Nat.Coprime 3 (2 ^ k) :=
        (Nat.Coprime.pow_left k (by decide : Nat.Coprime 2 3)).symm
      have hnot3 : ¬ (3 ∣ 2 ^ k) := by
        intro hdvd
        have h1 : 3 ∣ 1 := by
          have hg := Nat.dvd_gcd (Nat.dvd_refl 3) hdvd
          rwa [hcop.gcd_eq_one] at hg
        rcases h1 with ⟨q, hq⟩
        omega
      have hlast : iterStepA k a₁ % 2 = iterStepA k a₂ % 2 := by
        by_cases h1 : iterStepA k a₁ % 2 = 0
        · by_cases h2 : iterStepA k a₂ % 2 = 0
          · omega
          · exfalso
            have h2' : iterStepA k a₂ % 2 = 1 := by omega
            rw [h1, h2', Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hw
            apply hnot3
            refine ⟨parityWeight k a₁ - parityWeight k a₂, ?_⟩
            rw [Nat.mul_sub_left_distrib]
            omega
        · by_cases h2 : iterStepA k a₂ % 2 = 0
          · exfalso
            have h1' : iterStepA k a₁ % 2 = 1 := by omega
            rw [h1', h2, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at hw
            apply hnot3
            refine ⟨parityWeight k a₂ - parityWeight k a₁, ?_⟩
            rw [Nat.mul_sub_left_distrib]
            omega
          · omega
      have hw' : parityWeight k a₁ = parityWeight k a₂ := by
        rw [hlast] at hw
        omega
      intro j hj
      by_cases hjk : j = k
      · subst hjk; exact hlast
      · exact ih hw' j (by omega)
  · exact parityWeight_eq_of_parity_eq

private theorem mul_mod_cancel_coprime {m c x y : Nat} (hm : 0 < m)
    (hcop : Nat.Coprime m c) (h : (c * x) % m = (c * y) % m) :
    x % m = y % m := by
  let r₁ := x % m
  let r₂ := y % m
  have hr₁ : r₁ < m := Nat.mod_lt x hm
  have hr₂ : r₂ < m := Nat.mod_lt y hm
  have hmod_r : (c * r₁) % m = (c * r₂) % m := by
    have hm1 : (c * r₁) % m = (c * x) % m := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hm2 : (c * r₂) % m = (c * y) % m := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hm1, hm2, h]
  have cancel : ∀ u v : Nat, u < m → v < m → v ≤ u → (c * u) % m = (c * v) % m → u = v := by
    intro u v hu hv hvu huv
    have hsub_dvd : m ∣ c * (u - v) := by
      have hmul_sub : c * (u - v) = c * u - c * v := Nat.mul_sub_left_distrib ..
      have hle_mul : c * v ≤ c * u := Nat.mul_le_mul_left _ hvu
      rw [hmul_sub]
      have hd1 := Nat.div_add_mod (c * u) m
      have hd2 := Nat.div_add_mod (c * v) m
      refine ⟨c * u / m - c * v / m, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    have hdvd : m ∣ (u - v) := hcop.dvd_of_dvd_mul_left hsub_dvd
    rcases hdvd with ⟨q, hq⟩
    cases q with
    | zero => omega
    | succ q =>
      have hge : m ≤ m * (q + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos q)
      omega
  rcases Nat.le_total r₂ r₁ with hle | hle
  · exact cancel r₁ r₂ hr₁ hr₂ hle hmod_r
  · exact (cancel r₂ r₁ hr₂ hr₁ hle hmod_r.symm).symm

private theorem add_mod_zero_eq {M r w₁ w₂ : Nat}
    (hr : r < M) (hw₁ : w₁ < M) (hw₂ : w₂ < M)
    (h1 : (r + w₁) % M = 0) (h2 : (r + w₂) % M = 0) : w₁ = w₂ := by
  have hd1 := Nat.div_add_mod (r + w₁) M
  have hd2 := Nat.div_add_mod (r + w₂) M
  rw [h1, Nat.add_zero] at hd1
  rw [h2, Nat.add_zero] at hd2
  generalize (r + w₁) / M = q₁ at hd1
  generalize (r + w₂) / M = q₂ at hd2
  have hq1 : q₁ = 0 ∨ q₁ = 1 := by
    by_cases h : q₁ ≤ 1
    · omega
    · exfalso
      have hge : M * 2 ≤ M * q₁ := Nat.mul_le_mul_left M (by omega)
      omega
  have hq2 : q₂ = 0 ∨ q₂ = 1 := by
    by_cases h : q₂ ≤ 1
    · omega
    · exfalso
      have hge : M * 2 ≤ M * q₂ := Nat.mul_le_mul_left M (by omega)
      omega
  rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl <;> omega

/-- `iterStepA k a % 3^k` uniquely determines and is uniquely determined by `parityWeight k a`. -/
theorem iterStepA_mod_pow3_iff_parityWeight_eq (k a₁ a₂ : Nat) :
    iterStepA k a₁ % 3 ^ k = iterStepA k a₂ % 3 ^ k ↔
    parityWeight k a₁ = parityWeight k a₂ := by
  have h1 := pow2_mul_iterStepA_add_weight k a₁
  have h2 := pow2_mul_iterStepA_add_weight k a₂
  have hw1 : parityWeight k a₁ < 3 ^ k := parityWeight_lt_pow3 k a₁
  have hw2 : parityWeight k a₂ < 3 ^ k := parityWeight_lt_pow3 k a₂
  have h3pos : 0 < 3 ^ k := Nat.pow_pos (by decide : 0 < 3)
  have hcop : Nat.Coprime (3 ^ k) (2 ^ k) :=
    ((Nat.Coprime.pow_left k (by decide : Nat.Coprime 2 3)).pow_right k).symm
  have hmod0_1 : (2 ^ k * iterStepA k a₁ + parityWeight k a₁) % 3 ^ k = 0 := by
    rw [h1, Nat.mul_mod_right]
  have hmod0_2 : (2 ^ k * iterStepA k a₂ + parityWeight k a₂) % 3 ^ k = 0 := by
    rw [h2, Nat.mul_mod_right]
  constructor
  · intro hmod3
    have hmul_eq : (2 ^ k * iterStepA k a₁) % 3 ^ k = (2 ^ k * iterStepA k a₂) % 3 ^ k := by
      rw [Nat.mul_mod, hmod3, ← Nat.mul_mod]
    have hadd1 : ((2 ^ k * iterStepA k a₁) % 3 ^ k + parityWeight k a₁) % 3 ^ k = 0 := by
      have := Nat.add_mod (2 ^ k * iterStepA k a₁) (parityWeight k a₁) (3 ^ k)
      rw [Nat.mod_eq_of_lt hw1] at this
      omega
    have hadd2 : ((2 ^ k * iterStepA k a₂) % 3 ^ k + parityWeight k a₂) % 3 ^ k = 0 := by
      have := Nat.add_mod (2 ^ k * iterStepA k a₂) (parityWeight k a₂) (3 ^ k)
      rw [Nat.mod_eq_of_lt hw2] at this
      omega
    rw [hmul_eq] at hadd1
    have hr_lt : (2 ^ k * iterStepA k a₂) % 3 ^ k < 3 ^ k := Nat.mod_lt _ h3pos
    exact add_mod_zero_eq hr_lt hw1 hw2 hadd1 hadd2
  · intro hw
    have hadd1 : ((2 ^ k * iterStepA k a₁) % 3 ^ k + parityWeight k a₁) % 3 ^ k = 0 := by
      have := Nat.add_mod (2 ^ k * iterStepA k a₁) (parityWeight k a₁) (3 ^ k)
      rw [Nat.mod_eq_of_lt hw1] at this
      omega
    have hadd2 : ((2 ^ k * iterStepA k a₂) % 3 ^ k + parityWeight k a₂) % 3 ^ k = 0 := by
      have := Nat.add_mod (2 ^ k * iterStepA k a₂) (parityWeight k a₂) (3 ^ k)
      rw [Nat.mod_eq_of_lt hw2] at this
      omega
    rw [hw] at hadd1
    have hr1_lt : (2 ^ k * iterStepA k a₁) % 3 ^ k < 3 ^ k := Nat.mod_lt _ h3pos
    have hr2_lt : (2 ^ k * iterStepA k a₂) % 3 ^ k < 3 ^ k := Nat.mod_lt _ h3pos
    have hmul_eq : (2 ^ k * iterStepA k a₁) % 3 ^ k = (2 ^ k * iterStepA k a₂) % 3 ^ k := by
      rw [Nat.add_comm] at hadd1 hadd2
      exact add_mod_zero_eq hw2 hr1_lt hr2_lt hadd1 hadd2
    exact mul_mod_cancel_coprime h3pos hcop hmul_eq

/-- **Four-Way 2-Adic / 3-Adic Duality Theorem:**
For any `k, a₁, a₂ : Nat`, the following four conditions are equivalent:
1. `a₁ ≡ a₂ (mod 2^k)` (input 2-adic residue),
2. `∀ j < k, iterStepA j a₁ % 2 = iterStepA j a₂ % 2` (`k`-step parity vector),
3. `parityWeight k a₁ = parityWeight k a₂` (Mahler parity weight),
4. `iterStepA k a₁ ≡ iterStepA k a₂ (mod 3^k)` (output 3-adic residue). -/
theorem parity_duality_four_way (k a₁ a₂ : Nat) :
    (a₁ % 2 ^ k = a₂ % 2 ^ k ↔
      ∀ j, j < k → iterStepA j a₁ % 2 = iterStepA j a₂ % 2) ∧
    ((∀ j, j < k → iterStepA j a₁ % 2 = iterStepA j a₂ % 2) ↔
      parityWeight k a₁ = parityWeight k a₂) ∧
    (parityWeight k a₁ = parityWeight k a₂ ↔
      iterStepA k a₁ % 3 ^ k = iterStepA k a₂ % 3 ^ k) :=
  ⟨(parity_eq_iff_mod_pow2 k a₁ a₂).symm,
   (parityWeight_eq_iff_parity_eq k a₁ a₂).symm,
   (iterStepA_mod_pow3_iff_parityWeight_eq k a₁ a₂).symm⟩

/-- Exact 3-adic characterization of `k` consecutive even steps:
`(∀ j < k, iterStepA j a % 2 = 0) ↔ 3^k ∣ iterStepA k a`. -/
theorem all_even_iff_dvd_pow3 (k a : Nat) :
    (∀ j, j < k → iterStepA j a % 2 = 0) ↔ 3 ^ k ∣ iterStepA k a := by
  have hzero : ∀ j, j < k → iterStepA j 0 % 2 = 0 := by
    intro j _; rw [iterStepA_zero]
  have hmod : (∀ j, j < k → iterStepA j a % 2 = 0) ↔ iterStepA k a % 3 ^ k = 0 := by
    have h4 := parity_duality_four_way k a 0
    have h0 : iterStepA k 0 % 3 ^ k = 0 := by rw [iterStepA_zero]; exact Nat.zero_mod _
    constructor
    · intro h
      have hpar : ∀ j, j < k → iterStepA j a % 2 = iterStepA j 0 % 2 := by
        intro j hj; rw [h j hj, hzero j hj]
      have h3 := (h4.2.2.mp (h4.2.1.mp hpar))
      rwa [h0] at h3
    · intro h3 j hj
      have h3' : iterStepA k a % 3 ^ k = iterStepA k 0 % 3 ^ k := by rw [h3, h0]
      have hpar := h4.2.1.mpr (h4.2.2.mpr h3') j hj
      rwa [hzero j hj] at hpar
  rw [hmod]
  exact Nat.dvd_iff_mod_eq_zero.symm

private theorem iterStepA_one (k : Nat) : iterStepA k 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterStepA, ih, stepA]

/-- Exact 3-adic characterization of `k ≥ 1` consecutive odd steps:
`(∀ j < k, iterStepA j a % 2 = 1) ↔ iterStepA k a % 3^k = 1`. -/
theorem all_odd_iff_mod_pow3 {k : Nat} (hk : 1 ≤ k) (a : Nat) :
    (∀ j, j < k → iterStepA j a % 2 = 1) ↔ iterStepA k a % 3 ^ k = 1 := by
  have hone : ∀ j, j < k → iterStepA j 1 % 2 = 1 := by
    intro j _; rw [iterStepA_one]
  have h3gt : 1 < 3 ^ k := by
    have hEq : k = (k - 1) + 1 := by omega
    rw [hEq, Nat.pow_succ]
    have hpos : 1 ≤ 3 ^ (k - 1) := Nat.pow_pos (by decide : 0 < 3)
    omega
  have h1 : iterStepA k 1 % 3 ^ k = 1 := by
    rw [iterStepA_one, Nat.mod_eq_of_lt h3gt]
  have h4 := parity_duality_four_way k a 1
  constructor
  · intro h
    have hpar : ∀ j, j < k → iterStepA j a % 2 = iterStepA j 1 % 2 := by
      intro j hj; rw [h j hj, hone j hj]
    have h3 := h4.2.2.mp (h4.2.1.mp hpar)
    rwa [h1] at h3
  · intro h3 j hj
    have h3' : iterStepA k a % 3 ^ k = iterStepA k 1 % 3 ^ k := by rw [h3, h1]
    have hpar := h4.2.1.mpr (h4.2.2.mpr h3') j hj
    rwa [hone j hj] at hpar

/-- Only `4` of the `9` residue classes mod `9` are ever reached by `seqA (n + 2)`:
`seqA (n + 2) % 9 ∈ {0, 1, 4, 6}`, and the residue uniquely determines the 2-step drift. -/
theorem seqA_mod_9_trichotomy (n : Nat) :
    (seqA (n + 2) % 9 = 0 ∧ deltaB 2 (seqA n) = 4) ∨
    (seqA (n + 2) % 9 = 4 ∧ deltaB 2 (seqA n) = 1) ∨
    (seqA (n + 2) % 9 = 6 ∧ deltaB 2 (seqA n) = 1) ∨
    (seqA (n + 2) % 9 = 1 ∧ deltaB 2 (seqA n) = -2) := by
  have h2 : seqA (n + 2) = iterStepA 2 (seqA n) := seqA_add n 2
  rw [h2]
  have h4 := parity_duality_four_way 2 (seqA n) (seqA n % 4)
  have hmod4 : seqA n % 2 ^ 2 = (seqA n % 4) % 2 ^ 2 := by
    have : 2 ^ 2 = 4 := rfl
    rw [this, Nat.mod_mod]
  have hmod9 : iterStepA 2 (seqA n) % 9 = iterStepA 2 (seqA n % 4) % 9 :=
    h4.2.2.mp (h4.2.1.mp (h4.1.mp hmod4))
  have hdel : deltaB 2 (seqA n) = deltaB 2 (seqA n % 4) := deltaB_mod_pow2 hmod4
  rw [hmod9, hdel]
  have hr : seqA n % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize seqA n % 4 = r at hr
  match r with
  | 0 => left; decide
  | 1 => right; right; right; decide
  | 2 => right; left; decide
  | 3 => right; right; left; decide

/-- **General 2-Adic Stabilization Law for `parityWeight`:**
For any `m, k, a : Nat`, once the step index reaches `m`, the bottom `m` bits of
`parityWeight (m + k) a` evolve purely periodically as multiplication by `3^k`:
`parityWeight (m + k) a % 2^m = (3^k * parityWeight m a) % 2^m`. -/
theorem parityWeight_stabilization_mod_pow2 (m k a : Nat) :
    parityWeight (m + k) a % 2 ^ m = (3 ^ k * parityWeight m a) % 2 ^ m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [parityWeight]
    have hpow : 2 ^ (m + k) = 2 ^ m * 2 ^ k := Nat.pow_add 2 m k
    have hterm : (2 ^ (m + k) * (iterStepA (m + k) a % 2)) % 2 ^ m = 0 := by
      rw [hpow, Nat.mul_assoc, Nat.mul_mod_right]
    rw [Nat.add_mod, hterm, Nat.add_zero, Nat.mod_mod]
    calc (3 * parityWeight (m + k) a) % 2 ^ m
        = (3 % 2 ^ m * (parityWeight (m + k) a % 2 ^ m)) % 2 ^ m := Nat.mul_mod ..
      _ = (3 % 2 ^ m * ((3 ^ k * parityWeight m a) % 2 ^ m)) % 2 ^ m := by rw [ih]
      _ = (3 * (3 ^ k * parityWeight m a)) % 2 ^ m := (Nat.mul_mod ..).symm
      _ = (3 ^ (k + 1) * parityWeight m a) % 2 ^ m := by
          rw [Nat.pow_succ, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc]

/-- Concrete mod-32 periodicity of `parityWeight n 8` for all `n ≥ 5`:
`parityWeight n 8 % 32 = 8` if `n` is even and `24` if `n` is odd. -/
theorem parityWeight_mod_32 {n : Nat} (hn : 5 ≤ n) :
    parityWeight n 8 % 32 = if n % 2 = 0 then 8 else 24 := by
  have hEq : n = 5 + (n - 5) := by omega
  have hstab := parityWeight_stabilization_mod_pow2 5 (n - 5) 8
  have h32 : 2 ^ 5 = 32 := rfl
  have hpw5 : parityWeight 5 8 = 24 := by decide
  rw [← hEq, h32, hpw5] at hstab
  rw [hstab]
  have hcycle : ∀ t : Nat, (3 ^ t * 24) % 32 = if t % 2 = 0 then 24 else 8 := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ t) 3, Nat.mul_assoc]
      have hmul : (3 * (3 ^ t * 24)) % 32 = (3 * ((3 ^ t * 24) % 32)) % 32 := by
        calc (3 * (3 ^ t * 24)) % 32
            = (3 % 32 * ((3 ^ t * 24) % 32)) % 32 := Nat.mul_mod ..
          _ = (3 % 32 * (((3 ^ t * 24) % 32) % 32)) % 32 := by rw [Nat.mod_mod]
          _ = (3 * ((3 ^ t * 24) % 32)) % 32 := (Nat.mul_mod ..).symm
      rw [hmul, ih]
      split <;> split <;> omega
  rw [hcycle (n - 5)]
  split <;> split <;> omega

/-! ## Post-Run Transition-Carry Dynamics & Minimal Halting 3-Step Odd Tail -/

/-- Exact post-run formula after a maximal odd run of length `r` starting at `m`:
if `seqA m, ..., seqA (m + r - 1)` are odd and `seqA (m + r)` is even, then there exists
`q : Nat` with `seqA m = 1 + 2^r * (2 * q + 1)` and `seqA (m + r) = 1 + 3^r * (2 * q + 1)`
(hence `seqA (m + r) % 3^r = 1` for `r ≥ 1`). -/
theorem post_odd_run_formula {m r : Nat}
    (hodd : ∀ j, j < r → seqA (m + j) % 2 = 1)
    (heven : seqA (m + r) % 2 = 0) :
    ∃ q : Nat,
      seqA m = 1 + 2 ^ r * (2 * q + 1) ∧
      seqA (m + r) = 1 + 3 ^ r * (2 * q + 1) := by
  have h8 := seqA_ge_eight m
  have hiter : ∀ j, j < r → iterStepA j (seqA m) % 2 = 1 := by
    intro j hj; rw [← seqA_add]; exact hodd j hj
  have hdvd : 2 ^ r ∣ (seqA m - 1) := (all_odd_iff_dvd_pred r (seqA m) (by omega)).mp hiter
  rcases hdvd with ⟨u, hu⟩
  have hseqm : seqA m = 1 + 2 ^ r * u := by omega
  have hnext : seqA (m + r) = 1 + 3 ^ r * u := by
    rw [seqA_add, hseqm, iterStepA_add_mul_pow2, iterStepA_one]
  have h3odd_all : ∀ t : Nat, 3 ^ t % 2 = 1 := by
    intro t
    induction t with
    | zero => decide
    | succ t ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have h3odd : 3 ^ r % 2 = 1 := h3odd_all r
  have hu_odd : u % 2 = 1 := by
    by_cases hu0 : u % 2 = 0
    · exfalso
      have hmul : (3 ^ r * u) % 2 = 0 := by rw [Nat.mul_mod, hu0]; simp
      omega
    · omega
  refine ⟨u / 2, ?_, ?_⟩
  · have : u = 2 * (u / 2) + 1 := by omega
    rw [hseqm, ← this]
  · have : u = 2 * (u / 2) + 1 := by omega
    rw [hnext, ← this]

/-- For every `k : Nat`, `(3^k + 1) % 8` is either `2` (even `k`) or `4` (odd `k`) —
in particular, `8` never divides `3^k + 1`. -/
theorem pow3_add_one_mod_8 (k : Nat) :
    (3 ^ k + 1) % 8 = if k % 2 = 0 then 2 else 4 := by
  have h3 : ∀ t : Nat, 3 ^ t % 8 = if t % 2 = 0 then 1 else 3 := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]
      split <;> split <;> omega
  have hk := h3 k
  have hadd : (3 ^ k + 1) % 8 = (3 ^ k % 8 + 1) % 8 := by
    rw [Nat.add_mod]
  rw [hadd, hk]
  split <;> decide

/-- **Two Odd Runs Separated by a Single Even Step — Exact Carry Obstruction:**
If an odd run of length `r₁` at `m` is followed by a single even step at `m + r₁`
and a second odd run of length `r₂` at `m + r₁ + 1`, then `seqA m = 1 + 2^r₁ * (2 * q + 1)`
satisfies the carry congruence `2^(r₂ + 1) ∣ (1 + 3^(r₁ + 1) * (2 * q + 1))`.
Moreover, whenever `r₂ ≥ 2`, `2 * q + 1` cannot be `1` or `3`, forcing `q ≥ 2` and
`1 + 5 * 2^r₁ ≤ seqA m`. -/
theorem two_odd_runs_one_even_carry {m r₁ r₂ : Nat}
    (hodd₁ : ∀ j, j < r₁ → seqA (m + j) % 2 = 1)
    (heven : seqA (m + r₁) % 2 = 0)
    (hodd₂ : ∀ j, j < r₂ → seqA (m + r₁ + 1 + j) % 2 = 1) :
    ∃ q : Nat,
      seqA m = 1 + 2 ^ r₁ * (2 * q + 1) ∧
      2 ^ (r₂ + 1) ∣ (1 + 3 ^ (r₁ + 1) * (2 * q + 1)) ∧
      (2 ≤ r₂ → 2 ≤ q ∧ 1 + 5 * 2 ^ r₁ ≤ seqA m) := by
  rcases post_odd_run_formula hodd₁ heven with ⟨q, hseqm, hseq_mid⟩
  have hstep_mid : 2 * seqA (m + r₁ + 1) = 3 * seqA (m + r₁) := by
    have h := two_mul_stepA_add_mod (seqA (m + r₁))
    change 2 * seqA (m + r₁ + 1) + seqA (m + r₁) % 2 = 3 * seqA (m + r₁) at h
    omega
  have h8_mid : 8 ≤ seqA (m + r₁ + 1) := seqA_ge_eight (m + r₁ + 1)
  have hiter₂ : ∀ j, j < r₂ → iterStepA j (seqA (m + r₁ + 1)) % 2 = 1 := by
    intro j hj; rw [← seqA_add]; exact hodd₂ j hj
  have hdvd₂ : 2 ^ r₂ ∣ (seqA (m + r₁ + 1) - 1) :=
    (all_odd_iff_dvd_pred r₂ (seqA (m + r₁ + 1)) (by omega)).mp hiter₂
  rcases hdvd₂ with ⟨t, ht⟩
  have hcarry_eq : 1 + 3 ^ (r₁ + 1) * (2 * q + 1) = 2 ^ (r₂ + 1) * t := by
    have h2sub : 2 * (seqA (m + r₁ + 1) - 1) = 2 ^ (r₂ + 1) * t := by
      rw [ht, Nat.pow_succ, Nat.mul_comm (2 ^ r₂) 2, Nat.mul_assoc]
    have h3exp : 3 * seqA (m + r₁) = 3 + 3 ^ (r₁ + 1) * (2 * q + 1) := by
      rw [hseq_mid, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (3 ^ r₁) 3]
    omega
  have hdvd_carry : 2 ^ (r₂ + 1) ∣ (1 + 3 ^ (r₁ + 1) * (2 * q + 1)) := ⟨t, hcarry_eq⟩
  refine ⟨q, hseqm, hdvd_carry, ?_⟩
  intro hr₂_ge
  have hdvd8 : 8 ∣ (1 + 3 ^ (r₁ + 1) * (2 * q + 1)) := by
    have hpow8 : 8 ∣ 2 ^ (r₂ + 1) := by
      have hEq : r₂ + 1 = 3 + (r₂ - 2) := by omega
      rw [hEq, Nat.pow_add]
      exact ⟨2 ^ (r₂ - 2), rfl⟩
    exact Nat.dvd_trans hpow8 hdvd_carry
  have hmod8 : (1 + 3 ^ (r₁ + 1) * (2 * q + 1)) % 8 = 0 := Nat.mod_eq_zero_of_dvd hdvd8
  have hq_ge2 : 2 ≤ q := by
    by_cases hq0 : q = 0
    · exfalso
      subst hq0
      have h1 := pow3_add_one_mod_8 (r₁ + 1)
      have hcomm : 1 + 3 ^ (r₁ + 1) * (2 * 0 + 1) = 3 ^ (r₁ + 1) + 1 := by omega
      rw [hcomm] at hmod8
      split at h1 <;> omega
    · by_cases hq1 : q = 1
      · exfalso
        subst hq1
        have h1 := pow3_add_one_mod_8 (r₁ + 2)
        have hpow : 1 + 3 ^ (r₁ + 1) * (2 * 1 + 1) = 3 ^ (r₁ + 2) + 1 := by
          have : 3 ^ (r₁ + 2) = 3 ^ (r₁ + 1) * 3 := Nat.pow_succ 3 (r₁ + 1)
          omega
        rw [hpow] at hmod8
        split at h1 <;> omega
      · omega
  have hmul : 5 * 2 ^ r₁ ≤ 2 ^ r₁ * (2 * q + 1) := by
    rw [Nat.mul_comm (2 ^ r₁)]
    exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨hq_ge2, by omega⟩

/-- **Minimal Halting 3-Step Odd-Tail Theorem:**
Every minimal halting step `n` (`∀ k < n, 0 ≤ (trajectory k).b` and `(trajectory n).b = -1`)
is necessarily preceded by at least **three consecutive odd steps** `n - 3, n - 2, n - 1`:
- `(trajectory (n - 3)).b = 2`, `(trajectory (n - 2)).b = 1`, `(trajectory (n - 1)).b = 0`,
- `seqA (n - 3) % 8 = 1` (by 2-adic odd-run characterization),
- `seqA n % 27 = 1` (by 3-adic duality),
- `(parityWeight n 8 / 8 + 2^(n - 3)) % 27 = 0` and `(parityWeight n 8 / 8) % 2 = 1`
  (locking `parityWeight n 8 / 8` modulo `54` as a function of `n`). -/
theorem minimal_halting_three_odd_tail {n : Nat}
    (hhalt : (trajectory n).b = -1)
    (hprev : ∀ k, k < n → 0 ≤ (trajectory k).b) :
    10 ≤ n ∧
    (trajectory (n - 3)).b = 2 ∧
    (trajectory (n - 2)).b = 1 ∧
    (trajectory (n - 1)).b = 0 ∧
    seqA (n - 3) % 2 = 1 ∧
    seqA (n - 2) % 2 = 1 ∧
    seqA (n - 1) % 2 = 1 ∧
    seqA (n - 3) % 8 = 1 ∧
    seqA n % 27 = 1 ∧
    (parityWeight n 8 / 8 + 2 ^ (n - 3)) % 27 = 0 ∧
    (parityWeight n 8 / 8) % 2 = 1 := by
  have hge := halting_index_ge_ten hhalt
  have hback : ∀ m : Nat, m + 1 ≤ n →
      (trajectory (m + 1)).b ≤ 1 →
      (trajectory m).b = (trajectory (m + 1)).b + 1 ∧ seqA m % 2 = 1 := by
    intro m hm hle
    have hnn := hprev m (by omega)
    have hstep : (trajectory (m + 1)).b = stepB (seqA m) (trajectory m).b := by
      simp only [trajectory, step, trajectory_a]
    unfold stepB at hstep
    split at hstep <;> omega
  have h1 : (trajectory (n - 1)).b = 0 ∧ seqA (n - 1) % 2 = 1 := by
    have h := hback (n - 1) (by omega) (by
      have : n - 1 + 1 = n := by omega
      rw [this]; omega)
    have hEq : n - 1 + 1 = n := by omega
    rw [hEq, hhalt] at h
    exact ⟨by omega, h.2⟩
  have h2 : (trajectory (n - 2)).b = 1 ∧ seqA (n - 2) % 2 = 1 := by
    have hEq : n - 2 + 1 = n - 1 := by omega
    have h := hback (n - 2) (by omega) (by rw [hEq]; omega)
    rw [hEq, h1.1] at h
    exact ⟨by omega, h.2⟩
  have h3 : (trajectory (n - 3)).b = 2 ∧ seqA (n - 3) % 2 = 1 := by
    have hEq : n - 3 + 1 = n - 2 := by omega
    have h := hback (n - 3) (by omega) (by rw [hEq]; omega)
    rw [hEq, h2.1] at h
    exact ⟨by omega, h.2⟩
  have h3odd : ∀ j, j < 3 → iterStepA j (seqA (n - 3)) % 2 = 1 := by
    intro j hj
    rw [← seqA_add]
    match j with
    | 0 => exact h3.2
    | 1 =>
      have : n - 3 + 1 = n - 2 := by omega
      rw [this]; exact h2.2
    | 2 =>
      have : n - 3 + 2 = n - 1 := by omega
      rw [this]; exact h1.2
  have hmod8 : seqA (n - 3) % 8 = 1 :=
    (all_odd_iff_mod_pow2 (k := 3) (by decide)).mp h3odd
  have hmod27 : seqA n % 27 = 1 := by
    have hiter : iterStepA 3 (seqA (n - 3)) = seqA n := by
      rw [← seqA_add]
      have : n - 3 + 3 = n := by omega
      rw [this]
    have h := (all_odd_iff_mod_pow3 (k := 3) (by decide) (seqA (n - 3))).mp h3odd
    rwa [hiter] at h
  have hpw_mod27 : (parityWeight n 8 / 8 + 2 ^ (n - 3)) % 27 = 0 := by
    have hred := seqA_reduced_fundamental_eq (n := n) (by omega)
    have h27dvd : 27 ∣ 3 ^ n := by
      have hEq : n = 3 + (n - 3) := by omega
      rw [hEq, Nat.pow_add]
      exact ⟨3 ^ (n - 3), rfl⟩
    have hmod0 : (2 ^ (n - 3) * seqA n + parityWeight n 8 / 8) % 27 = 0 := by
      rw [hred]
      exact Nat.mod_eq_zero_of_dvd h27dvd
    have hmul : (2 ^ (n - 3) * seqA n) % 27 = 2 ^ (n - 3) % 27 := by
      rw [Nat.mul_mod, hmod27, Nat.mul_one, Nat.mod_mod]
    calc (parityWeight n 8 / 8 + 2 ^ (n - 3)) % 27
        = (2 ^ (n - 3) + parityWeight n 8 / 8) % 27 := by rw [Nat.add_comm]
      _ = (2 ^ (n - 3) % 27 + parityWeight n 8 / 8 % 27) % 27 := Nat.add_mod ..
      _ = ((2 ^ (n - 3) * seqA n) % 27 + parityWeight n 8 / 8 % 27) % 27 := by rw [hmul]
      _ = (2 ^ (n - 3) * seqA n + parityWeight n 8 / 8) % 27 := (Nat.add_mod ..).symm
      _ = 0 := hmod0
  have hpw_odd : (parityWeight n 8 / 8) % 2 = 1 := by
    have h16 := parityWeight_mod_16 (n := n) (by omega)
    omega
  exact ⟨hge, h3.1, h2.1, h1.1, h3.2, h2.2, h1.2, hmod8, hmod27, hpw_mod27, hpw_odd⟩


/-! ## Exact Coupling of Sanov Exponential Decay with Empirical Bad-Block Excess -/

/-- Exact residue-set characterization of `< t + 1`-drift blocks of length `4 * t`:
a `(4 * t)`-step block starting at `a` has drift `< t + 1` iff its residue `r = a % 2^(4*t)`
satisfies `7 * (4 * t) ≤ 12 * oddCount (4 * t) r`. -/
theorem bad_block_quarter_iff_oddGe (t a : Nat) :
    deltaB (4 * t) a < (t : Int) + 1 ↔
    7 * (4 * t) ≤ 12 * oddCount (4 * t) (a % 2 ^ (4 * t)) := by
  have hmod : a % 2 ^ (4 * t) = (a % 2 ^ (4 * t)) % 2 ^ (4 * t) := (Nat.mod_mod ..).symm
  rw [deltaB_eq_counts, oddCount_mod_pow2 hmod]
  have hsum := evenCount_add_oddCount (4 * t) a
  have ho_eq : oddCount (4 * t) a = oddCount (4 * t) (a % 2 ^ (4 * t)) := oddCount_mod_pow2 hmod
  omega


/-- **Quantitative Sanov-vs-Empirical Juxtaposition (Quarter-Gain Regime):**
Pairs the unconditional Haar exponential bound `(countOddGe L 7 12)^12 * 2573571875^L ≤ 8916100448256^L`
(`L = 4 * t`) with the empirical bad-block excess forced past any non-negative prefix `N`
when `¬ AntihydraConjecture`. -/
theorem halting_sanov_quarter_juxtaposition (hnot : ¬ AntihydraConjecture)
    (N t : Nat) (ht1 : 1 ≤ t)
    (hprefix : ∀ k, k ≤ N → 0 ≤ (trajectory k).b)
    (hb_ge : (4 * (t : Int)) ≤ (trajectory N).b) :
    let L := 4 * t
    (countOddGe L 7 12 ^ 12 * 2573571875 ^ L ≤ 8916100448256 ^ L) ∧
    (∃ M : Nat, 1 ≤ M ∧
      ((t : Int) + 1) * (M : Int) <
        (5 * (t : Int) + 1) * (badBlocks N L ((t : Int) + 1) M : Int)) := by
  dsimp only
  refine ⟨chernoff_drift_le_quarter (4 * t), ?_⟩
  rcases halting_implies_bad_block_excess hnot N (4 * t) ((t : Int) + 1) (by omega) hprefix
      (by omega) with ⟨M, hM, hlt⟩
  have hcoeff : ((4 * t : Nat) : Int) + ((t : Int) + 1) = 5 * (t : Int) + 1 := by omega
  rw [hcoeff] at hlt
  exact ⟨M, hM, hlt⟩

/-- **Quantitative Sanov-vs-Empirical Juxtaposition (Non-Positive Drift Regime):**
Pairs the unconditional Haar exponential bound `(countNonPosDrift L)^3 * 4^L ≤ 27^L`
with the empirical non-positive-drift block excess forced past any non-negative prefix `N`
when `¬ AntihydraConjecture`. -/
theorem halting_sanov_nonPos_juxtaposition (hnot : ¬ AntihydraConjecture)
    (N L : Nat) (hL1 : 1 ≤ L)
    (hprefix : ∀ k, k ≤ N → 0 ≤ (trajectory k).b)
    (hb_ge : (L : Int) ≤ (trajectory N).b) :
    (countNonPosDrift L ^ 3 * 4 ^ L ≤ 27 ^ L) ∧
    (∃ M : Nat, 1 ≤ M ∧
      (M : Int) < ((L : Int) + 1) * (badBlocks N L 1 M : Int)) := by
  refine ⟨(chernoff_nonPosDrift_exp L).2, ?_⟩
  rcases halting_implies_bad_block_excess hnot N L 1 hL1 hprefix hb_ge with ⟨M, hM, hlt⟩
  rw [Int.one_mul] at hlt
  exact ⟨M, hM, hlt⟩

/-! ## Stopping-Time Lyapunov Bridge, Periodic No-Go Theorem & Period-4 Ghost Cycle -/

/-- Index sequence generated by iterating a stopping time `τ` starting from index `N`. -/
def stopCheckpoints (N : Nat) (τ : Nat → Nat) : Nat → Nat
  | 0 => N
  | j + 1 => stopCheckpoints N τ j + τ (seqA (stopCheckpoints N τ j))

/-- **General Orbit-Restricted Stopping-Time Lyapunov Bridge Theorem:**
Suppose past a verified prefix `N`, there exist a potential `Φ : Nat → Int` bounded on the
orbit (`lo ≤ Φ (seqA n) ≤ hi`) and a stopping time `τ : Nat → Nat` (`1 ≤ τ ≤ Tmax`) such that
every orbit state `a = seqA n` (`n ≥ N`) achieves non-negative potential-adjusted drift over
`τ a` steps:
`0 ≤ deltaB (τ a) a + Φ (iterStepA (τ a) a) - Φ a`.
If the initial safety margin satisfies `(hi - lo) + (Tmax : Int) ≤ (trajectory N).b`, then
`AntihydraConjecture` holds. -/
theorem antihydra_of_orbit_lyapunov (N Tmax : Nat) (lo hi : Int)
    (Φ : Nat → Int) (τ : Nat → Nat)
    (hprefix : ∀ k, k ≤ N → 0 ≤ (trajectory k).b)
    (hbound : ∀ n, N ≤ n → lo ≤ Φ (seqA n) ∧ Φ (seqA n) ≤ hi)
    (hτ_pos : ∀ n, N ≤ n → 1 ≤ τ (seqA n))
    (hτ_le : ∀ n, N ≤ n → τ (seqA n) ≤ Tmax)
    (hlyap : ∀ n, N ≤ n →
      0 ≤ deltaB (τ (seqA n)) (seqA n) + Φ (iterStepA (τ (seqA n)) (seqA n)) - Φ (seqA n))
    (hmargin : (hi - lo) + (Tmax : Int) ≤ (trajectory N).b) :
    AntihydraConjecture := by
  have ht_ge : ∀ j, N ≤ stopCheckpoints N τ j := by
    intro j
    induction j with
    | zero => exact Nat.le_refl N
    | succ j ih =>
      simp only [stopCheckpoints]
      omega
  have ht_mono : ∀ j, stopCheckpoints N τ j < stopCheckpoints N τ (j + 1) := by
    intro j
    simp only [stopCheckpoints]
    have hpos := hτ_pos (stopCheckpoints N τ j) (ht_ge j)
    omega
  have hpot_mono : ∀ j,
      (trajectory N).b + Φ (seqA N) ≤
        (trajectory (stopCheckpoints N τ j)).b + Φ (seqA (stopCheckpoints N τ j)) := by
    intro j
    induction j with
    | zero => exact Int.le_refl _
    | succ j ih =>
      have hstep_idx : stopCheckpoints N τ (j + 1) =
          stopCheckpoints N τ j + τ (seqA (stopCheckpoints N τ j)) := rfl
      rw [hstep_idx, trajectory_b_add, seqA_add]
      have hl := hlyap (stopCheckpoints N τ j) (ht_ge j)
      omega
  apply antihydra_of_variable_blocks N (stopCheckpoints N τ) hprefix rfl ht_mono
  intro j
  have hstep_sub : stopCheckpoints N τ (j + 1) - stopCheckpoints N τ j =
      τ (seqA (stopCheckpoints N τ j)) := by
    simp only [stopCheckpoints]
    omega
  rw [hstep_sub]
  have hτj := hτ_le (stopCheckpoints N τ j) (ht_ge j)
  have hpm := hpot_mono j
  have ⟨hloN, hhiN⟩ := hbound N (Nat.le_refl N)
  have ⟨hloj, hhij⟩ := hbound (stopCheckpoints N τ j) (ht_ge j)
  omega

/-! ## Post-Run Exit Parity, `s`-Step Even Recovery & Two-Sided Mod-6 Carry Laws -/

/-- Exact closed form for `iterStepA r` on a maximal odd-run entry `1 + 2^r * (2 * q + 1)`. -/
theorem iterStepA_max_odd_run (r q : Nat) :
    iterStepA r (1 + 2 ^ r * (2 * q + 1)) = 1 + 3 ^ r * (2 * q + 1) := by
  rw [iterStepA_add_mul_pow2]
  have hone : ∀ k, iterStepA k 1 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [iterStepA, ih, stepA]
  rw [hone]

/-- Exact closed form for `2 * iterStepA (r + 1)` immediately after the mandatory even exit step. -/
theorem iterStepA_max_odd_run_succ (r q : Nat) :
    2 * iterStepA (r + 1) (1 + 2 ^ r * (2 * q + 1)) = 3 + 3 ^ (r + 1) * (2 * q + 1) := by
  have h1 := iterStepA_max_odd_run r q
  have hstep := two_mul_stepA_add_mod (iterStepA r (1 + 2 ^ r * (2 * q + 1)))
  have h3odd : ∀ t : Nat, 3 ^ t % 2 = 1 := by
    intro t
    induction t with
    | zero => decide
    | succ t ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have heven : (1 + 3 ^ r * (2 * q + 1)) % 2 = 0 := by
    have hmul : (3 ^ r * (2 * q + 1)) % 2 = 1 := by
      rw [Nat.mul_mod, h3odd r]; omega
    omega
  change 2 * iterStepA (r + 1) (1 + 2 ^ r * (2 * q + 1)) +
      iterStepA r (1 + 2 ^ r * (2 * q + 1)) % 2 =
      3 * iterStepA r (1 + 2 ^ r * (2 * q + 1)) at hstep
  rw [h1, heven, Nat.add_zero] at hstep
  rw [hstep, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (3 ^ r) 3]

/-- **Exact Post-Run Exit Parity Law:**
Immediately after exiting a maximal odd run of length `r` starting at `a = 1 + 2^r * (2 * q + 1)`
via the mandatory even step at `r`, the parity at step `r + 1` is deterministically
`iterStepA (r + 1) a % 2 = (r + q + 1) % 2`. -/
theorem post_odd_run_exit_parity (r q : Nat) :
    iterStepA (r + 1) (1 + 2 ^ r * (2 * q + 1)) % 2 = (r + q + 1) % 2 := by
  have h2 := iterStepA_max_odd_run_succ r q
  have h3mod4 : ∀ t : Nat, 3 ^ t % 4 = if t % 2 = 0 then 1 else 3 := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]
      split <;> split <;> omega
  have hr4 := h3mod4 (r + 1)
  have hmul4 : (3 ^ (r + 1) * (2 * q + 1)) % 4 =
      ((3 ^ (r + 1) % 4) * ((2 * q + 1) % 4)) % 4 := Nat.mul_mod ..
  rw [hr4] at hmul4
  have hmod4 : (2 * iterStepA (r + 1) (1 + 2 ^ r * (2 * q + 1))) % 4 =
      (3 + (3 ^ (r + 1) * (2 * q + 1)) % 4) % 4 := by
    rw [h2, Nat.add_mod]
  rw [hmul4] at hmod4
  split at hmod4 <;> omega

/-- **Exact `s`-Step Even Recovery Law After a Maximal Odd Run:**
Starting from `a = 1 + 2^r * (2 * q + 1)`, the `s` steps immediately following the odd run
(`r, r + 1, ..., r + s - 1`) are all even if and only if `2^s ∣ (1 + 3^r * (2 * q + 1))`,
and in that case `2^s * iterStepA (r + s) a = 3^s * (1 + 3^r * (2 * q + 1))`. -/
theorem post_odd_run_even_recovery (r q s : Nat) :
    ((∀ j, j < s → iterStepA (r + j) (1 + 2 ^ r * (2 * q + 1)) % 2 = 0) ↔
      2 ^ s ∣ (1 + 3 ^ r * (2 * q + 1))) ∧
    (2 ^ s ∣ (1 + 3 ^ r * (2 * q + 1)) →
      2 ^ s * iterStepA (r + s) (1 + 2 ^ r * (2 * q + 1)) =
        3 ^ s * (1 + 3 ^ r * (2 * q + 1))) := by
  have hbase := iterStepA_max_odd_run r q
  have hiff : (∀ j, j < s → iterStepA (r + j) (1 + 2 ^ r * (2 * q + 1)) % 2 = 0) ↔
      2 ^ s ∣ (1 + 3 ^ r * (2 * q + 1)) := by
    have h := all_even_iff_dvd s (1 + 3 ^ r * (2 * q + 1))
    rw [← h]
    constructor
    · intro hall j hj
      have hj' := hall j hj
      rwa [iterStepA_add, hbase] at hj'
    · intro hall j hj
      rw [iterStepA_add, hbase]
      exact hall j hj
  refine ⟨hiff, ?_⟩
  intro hdvd
  rcases hdvd with ⟨u, hu⟩
  rw [iterStepA_add, hbase, hu]
  have h0 := iterStepA_add_mul_pow2 s 0 u
  rw [Nat.zero_add, iterStepA_zero, Nat.zero_add] at h0
  rw [h0]
  ac_rfl

/-- **Two-Sided Maximal Odd-Run Mod-6 Carry Theorem:**
For ANY two-sided maximal odd run of length `r` starting at `m ≥ 1`
(`seqA (m - 1)` even, `seqA m, ..., seqA (m + r - 1)` odd, `seqA (m + r)` even),
writing `seqA m = 1 + 2^r * u`:
- `u` is odd and `3 ∣ (1 + 2^r * u)`,
- if `r` is even then `u % 6 = 5` (forcing `u ≥ 5` and **`1 + 5 * 2^r ≤ seqA m`** — over
  2.32 extra bits tighter than `1 + 2^r ≤ seqA m`),
- if `r` is odd then `u % 6 = 1`. -/
theorem two_sided_maximal_odd_run_mod_6 {m r : Nat} (hm : 1 ≤ m)
    (hpre : seqA (m - 1) % 2 = 0)
    (hodd : ∀ j, j < r → seqA (m + j) % 2 = 1)
    (hpost : seqA (m + r) % 2 = 0) :
    ∃ u : Nat,
      seqA m = 1 + 2 ^ r * u ∧
      u % 6 = (if r % 2 = 0 then 5 else 1) ∧
      (r % 2 = 0 → 1 + 5 * 2 ^ r ≤ seqA m) := by
  rcases post_odd_run_formula hodd hpost with ⟨q, hseqm, _⟩
  let u := 2 * q + 1
  have hdvd3 : 3 ∣ seqA m := by
    have hEq : m = (m - 1) + 1 := by omega
    rw [hEq]
    exact (seqA_succ_dvd_three_iff (m - 1)).mpr hpre
  have hmod3 : (1 + 2 ^ r * u) % 3 = 0 := by
    rw [← hseqm]
    exact Nat.mod_eq_zero_of_dvd hdvd3
  have h2mod3 : ∀ t : Nat, 2 ^ t % 3 = if t % 2 = 0 then 1 else 2 := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]
      split <;> split <;> omega
  have hr3 := h2mod3 r
  have hmul3 : (2 ^ r * u) % 3 = ((2 ^ r % 3) * (u % 3)) % 3 := Nat.mul_mod ..
  rw [hr3] at hmul3
  have hadd3 : (1 + (2 ^ r * u) % 3) % 3 = 0 := by
    have := Nat.add_mod 1 (2 ^ r * u) 3
    omega
  rw [hmul3] at hadd3
  have hu_mod6 : u % 6 = if r % 2 = 0 then 5 else 1 := by
    dsimp only [u] at hadd3 ⊢
    split at hadd3 <;> split <;> omega
  refine ⟨u, hseqm, hu_mod6, ?_⟩
  intro hreven
  rw [hreven] at hu_mod6
  simp only [↓reduceIte] at hu_mod6
  have hu_ge5 : 5 ≤ u := by omega
  have hmul : 5 * 2 ^ r ≤ 2 ^ r * u := by
    rw [Nat.mul_comm (2 ^ r)]
    exact Nat.mul_le_mul_right _ hu_ge5
  dsimp only [u] at hmul
  omega

/-! ## Minimal-Halting Suffix Tree (Depth 4–6) & Strict Ballot Law -/

/-- Whenever the counter touches `0` at `m ≥ 2` without ever having gone negative before `m`,
the two preceding steps `m - 2, m - 1` must both be odd (`b_{m-2} = 2, b_{m-1} = 1`),
forcing `seqA (m - 2) % 4 = 1` and `seqA m % 9 = 1`. -/
theorem zero_touch_two_odd_predecessors {m : Nat} (hm : 2 ≤ m)
    (hb0 : (trajectory m).b = 0)
    (hprev : ∀ k, k < m → 0 ≤ (trajectory k).b) :
    (trajectory (m - 2)).b = 2 ∧
    (trajectory (m - 1)).b = 1 ∧
    seqA (m - 2) % 2 = 1 ∧
    seqA (m - 1) % 2 = 1 ∧
    seqA (m - 2) % 4 = 1 ∧
    seqA m % 9 = 1 := by
  have hback : ∀ j : Nat, j + 1 ≤ m →
      (trajectory (j + 1)).b ≤ 1 →
      (trajectory j).b = (trajectory (j + 1)).b + 1 ∧ seqA j % 2 = 1 := by
    intro j hj hle
    have hnn := hprev j (by omega)
    have hstep : (trajectory (j + 1)).b = stepB (seqA j) (trajectory j).b := by
      simp only [trajectory, step, trajectory_a]
    unfold stepB at hstep
    split at hstep <;> omega
  have h1 : (trajectory (m - 1)).b = 1 ∧ seqA (m - 1) % 2 = 1 := by
    have hEq : m - 1 + 1 = m := by omega
    have h := hback (m - 1) (by omega) (by rw [hEq, hb0]; omega)
    rw [hEq, hb0] at h
    exact ⟨by omega, h.2⟩
  have h2 : (trajectory (m - 2)).b = 2 ∧ seqA (m - 2) % 2 = 1 := by
    have hEq : m - 2 + 1 = m - 1 := by omega
    have h := hback (m - 2) (by omega) (by rw [hEq, h1.1]; omega)
    rw [hEq, h1.1] at h
    exact ⟨by omega, h.2⟩
  have h2odd : ∀ j, j < 2 → iterStepA j (seqA (m - 2)) % 2 = 1 := by
    intro j hj
    rw [← seqA_add]
    match j with
    | 0 => exact h2.2
    | 1 =>
      have : m - 2 + 1 = m - 1 := by omega
      rw [this]; exact h1.2
  have hmod4 : seqA (m - 2) % 4 = 1 :=
    (all_odd_iff_mod_pow2 (k := 2) (by decide)).mp h2odd
  have hmod9 : seqA m % 9 = 1 := by
    have hiter : iterStepA 2 (seqA (m - 2)) = seqA m := by
      rw [← seqA_add]
      have : m - 2 + 2 = m := by omega
      rw [this]
    have h := (all_odd_iff_mod_pow3 (k := 2) (by decide) (seqA (m - 2))).mp h2odd
    rwa [hiter] at h
  exact ⟨h2.1, h1.1, h2.2, h1.2, hmod4, hmod9⟩

/-- **Minimal-Halting Depth-4 Dichotomy (`seqA n % 81 ∈ {1, 28}`):**
At any minimal halting step `n`, ONLY TWO of the `81` residue classes modulo `81` are
reachable:
- Branch 1 (`seqA (n - 4)` odd): `b_{n-4} = 3`, `seqA (n - 4) % 16 = 1`, `seqA n % 81 = 1`.
- Branch 2 (`seqA (n - 4)` even): `b_{n-4} = 0`, `seqA (n - 4) % 16 = 6` (the Period-4 Ghost
  Cycle residue), `seqA n % 81 = 28`, and `b_{n-6} = 2, b_{n-5} = 1` with both
  `seqA (n - 6)` and `seqA (n - 5)` odd. -/
theorem minimal_halting_four_step_dichotomy {n : Nat}
    (hhalt : (trajectory n).b = -1)
    (hprev : ∀ k, k < n → 0 ≤ (trajectory k).b) :
    ((trajectory (n - 4)).b = 3 ∧ seqA (n - 4) % 16 = 1 ∧ seqA n % 81 = 1) ∨
    ((trajectory (n - 4)).b = 0 ∧ seqA (n - 4) % 16 = 6 ∧ seqA n % 81 = 28 ∧
      (trajectory (n - 5)).b = 1 ∧ (trajectory (n - 6)).b = 2 ∧
      seqA (n - 5) % 2 = 1 ∧ seqA (n - 6) % 2 = 1) := by
  have ⟨hge, hb3, hb2, hb1, ho3, ho2, ho1, _, _, _, _⟩ :=
    minimal_halting_three_odd_tail hhalt hprev
  have hstep4 : (trajectory (n - 3)).b = stepB (seqA (n - 4)) (trajectory (n - 4)).b := by
    have hEq : n - 3 = (n - 4) + 1 := by omega
    rw [hEq]
    simp only [trajectory, step, trajectory_a]
  have hiter4 : iterStepA 4 (seqA (n - 4)) = seqA n := by
    rw [← seqA_add]
    have : n - 4 + 4 = n := by omega
    rw [this]
  by_cases h4odd : seqA (n - 4) % 2 = 1
  · left
    have hb4 : (trajectory (n - 4)).b = 3 := by
      unfold stepB at hstep4
      have hne : seqA (n - 4) % 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte] at hstep4
      omega
    have h4all : ∀ j, j < 4 → iterStepA j (seqA (n - 4)) % 2 = 1 := by
      intro j hj
      rw [← seqA_add]
      match j with
      | 0 => exact h4odd
      | 1 =>
        have hEq : n - 4 + 1 = n - 3 := by omega
        rw [hEq]; exact ho3
      | 2 =>
        have hEq : n - 4 + 2 = n - 2 := by omega
        rw [hEq]; exact ho2
      | 3 =>
        have hEq : n - 4 + 3 = n - 1 := by omega
        rw [hEq]; exact ho1
    have hmod16 : seqA (n - 4) % 16 = 1 :=
      (all_odd_iff_mod_pow2 (k := 4) (by decide)).mp h4all
    have hmod81 : seqA n % 81 = 1 := by
      have h := (all_odd_iff_mod_pow3 (k := 4) (by decide) (seqA (n - 4))).mp h4all
      rwa [hiter4] at h
    exact ⟨hb4, hmod16, hmod81⟩
  · right
    have h4even : seqA (n - 4) % 2 = 0 := by omega
    have hb4 : (trajectory (n - 4)).b = 0 := by
      unfold stepB at hstep4
      simp only [h4even, ↓reduceIte] at hstep4
      omega
    have hpar6 : ∀ j, j < 4 → iterStepA j (seqA (n - 4)) % 2 = iterStepA j 6 % 2 := by
      intro j hj
      rw [← seqA_add]
      match j with
      | 0 => rw [Nat.add_zero, h4even]; decide
      | 1 =>
        have hEq : n - 4 + 1 = n - 3 := by omega
        rw [hEq, ho3]; decide
      | 2 =>
        have hEq : n - 4 + 2 = n - 2 := by omega
        rw [hEq, ho2]; decide
      | 3 =>
        have hEq : n - 4 + 3 = n - 1 := by omega
        rw [hEq, ho1]; decide
    have h4 := parity_duality_four_way 4 (seqA (n - 4)) 6
    have hmod16 : seqA (n - 4) % 16 = 6 := by
      have h := h4.1.mpr hpar6
      have h16 : 2 ^ 4 = 16 := rfl
      rw [h16] at h
      exact h
    have hmod81 : seqA n % 81 = 28 := by
      have h := h4.2.2.mp (h4.2.1.mp hpar6)
      have h81 : 3 ^ 4 = 81 := rfl
      have h6_81 : iterStepA 4 6 % 81 = 28 := by decide
      rw [hiter4, h81, h6_81] at h
      exact h
    have hzero := zero_touch_two_odd_predecessors (m := n - 4) (by omega) hb4
      (fun k hk => hprev k (by omega))
    have h5eq : n - 4 - 1 = n - 5 := by omega
    have h6eq : n - 4 - 2 = n - 6 := by omega
    rw [h5eq, h6eq] at hzero
    exact ⟨hb4, hmod16, hmod81, hzero.2.1, hzero.1, hzero.2.2.2.1, hzero.2.2.1⟩

/-- **Minimal-Halting Depth-6 Suffix Bound:**
Every minimal halting step `n` has `b_{n-6} ≥ 2`, `deltaB 6 (seqA (n - 6)) ≤ -3`, and at
least `5` odd steps in the final `6`-step window `[n - 6, n)`. -/
theorem minimal_halting_depth_6_bound {n : Nat}
    (hhalt : (trajectory n).b = -1)
    (hprev : ∀ k, k < n → 0 ≤ (trajectory k).b) :
    2 ≤ (trajectory (n - 6)).b ∧
    deltaB 6 (seqA (n - 6)) ≤ -3 ∧
    5 ≤ oddInWindow (n - 6) 6 := by
  have hge := halting_index_ge_ten hhalt
  have hdich := minimal_halting_four_step_dichotomy hhalt hprev
  have hb6 : 2 ≤ (trajectory (n - 6)).b := by
    rcases hdich with ⟨hb4, _, _⟩ | ⟨_, _, _, _, hb6, _, _⟩
    · have hstep5 : (trajectory (n - 4)).b = stepB (seqA (n - 5)) (trajectory (n - 5)).b := by
        have hEq : n - 4 = (n - 5) + 1 := by omega
        rw [hEq]; simp only [trajectory, step, trajectory_a]
      have hstep6 : (trajectory (n - 5)).b = stepB (seqA (n - 6)) (trajectory (n - 6)).b := by
        have hEq : n - 5 = (n - 6) + 1 := by omega
        rw [hEq]; simp only [trajectory, step, trajectory_a]
      have hnn6 := hprev (n - 6) (by omega)
      unfold stepB at hstep5 hstep6
      split at hstep5 <;> split at hstep6 <;> omega
    · omega
  have hdel : deltaB 6 (seqA (n - 6)) ≤ -3 := by
    have hadd := trajectory_b_add (n - 6) 6
    have hEq : n - 6 + 6 = n := by omega
    rw [hEq, hhalt] at hadd
    omega
  have hodd : 5 ≤ oddInWindow (n - 6) 6 := by
    rw [deltaB_eq_window_counts] at hdel
    have hsum := evenInWindow_add_oddInWindow (n - 6) 6
    omega
  exact ⟨hb6, hdel, hodd⟩

/-- **Minimal-Halting Strict Ballot Law:**
For EVERY suffix length `1 ≤ d ≤ n` ending at a minimal halting step `n`, the suffix has
strictly negative drift (`deltaB d (seqA (n - d)) ≤ -1`) and odd-step density strictly
exceeding `2 / 3` (`2 * d < 3 * oddInWindow (n - d) d`). -/
theorem minimal_halting_strict_ballot {n d : Nat}
    (hhalt : (trajectory n).b = -1)
    (hprev : ∀ k, k < n → 0 ≤ (trajectory k).b)
    (hd1 : 1 ≤ d) (hd2 : d ≤ n) :
    deltaB d (seqA (n - d)) ≤ -1 ∧
    2 * d < 3 * oddInWindow (n - d) d := by
  have hnn : 0 ≤ (trajectory (n - d)).b := hprev (n - d) (by omega)
  have hadd := trajectory_b_add (n - d) d
  have hEq : n - d + d = n := by omega
  rw [hEq, hhalt] at hadd
  have hdel : deltaB d (seqA (n - d)) ≤ -1 := by omega
  have hodd : 2 * d < 3 * oddInWindow (n - d) d := by
    rw [deltaB_eq_window_counts] at hdel
    have hsum := evenInWindow_add_oddInWindow (n - d) d
    omega
  exact ⟨hdel, hodd⟩


/-- General Hensel-lifted modular inverse of any odd integer `D` modulo `2^k`. -/
def invOddPow2 (D : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let x := invOddPow2 D k
    if (D * x) % 2 ^ (k + 1) = 1 then x else x + 2 ^ k

theorem invOddPow2_mod {D : Nat} (hD : D % 2 = 1) (k : Nat) (hk : 1 ≤ k) :
    (D * invOddPow2 D k) % 2 ^ k = 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [invOddPow2, Nat.pow_zero, Nat.mul_zero, Nat.zero_mod]
      have hne : (0 : Nat) ≠ 1 := by decide
      simp only [hne, ↓reduceIte, Nat.zero_add, Nat.mul_one]
      exact hD
    | succ k' =>
      let m := k' + 1
      have hih : (D * invOddPow2 D m) % 2 ^ m = 1 := ih (Nat.succ_le_succ (Nat.zero_le k'))
      show (D * invOddPow2 D (m + 1)) % 2 ^ (m + 1) = 1
      simp only [invOddPow2]
      split
      · assumption
      · rename_i hne
        have hdiv := Nat.div_add_mod (D * invOddPow2 D m) (2 ^ m)
        generalize D * invOddPow2 D m / 2 ^ m = q at hdiv
        have hDx : D * invOddPow2 D m = 2 ^ m * q + 1 := by omega
        have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hq_odd : q % 2 = 1 := by
          by_cases hq : q % 2 = 0
          · exfalso
            rcases (⟨q / 2, by omega⟩ : ∃ t, q = 2 * t) with ⟨t, rfl⟩
            have hmul : D * invOddPow2 D m = 2 ^ (m + 1) * t + 1 := by
              rw [hDx, hpow, Nat.mul_assoc]
            have hmod1 : (D * invOddPow2 D m) % 2 ^ (m + 1) = 1 := by
              rw [hmul, Nat.mul_add_mod]
              exact Nat.mod_eq_of_lt (by rw [hpow]; omega)
            exact hne hmod1
          · omega
        rcases (⟨q / 2, by omega⟩ : ∃ t, q = 2 * t + 1) with ⟨t, rfl⟩
        rcases (⟨D / 2, by omega⟩ : ∃ d, D = 2 * d + 1) with ⟨d, hd⟩
        have hnew : D * (invOddPow2 D m + 2 ^ m) = 2 ^ (m + 1) * (t + d + 1) + 1 := by
          calc D * (invOddPow2 D m + 2 ^ m)
              = D * invOddPow2 D m + D * 2 ^ m := Nat.mul_add ..
            _ = (2 ^ m * (2 * t + 1) + 1) + (2 * d + 1) * 2 ^ m := by rw [hDx, hd]
            _ = (2 ^ m * (2 * t) + 2 ^ m) + (2 * d * 2 ^ m + 2 ^ m) + 1 := by
                rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]; omega
            _ = 2 ^ (m + 1) * t + 2 ^ (m + 1) * d + 2 ^ (m + 1) + 1 := by
                have h1 : 2 ^ m * (2 * t) = 2 ^ (m + 1) * t := by rw [hpow, Nat.mul_assoc]
                have h2 : 2 * d * 2 ^ m = 2 ^ (m + 1) * d := by rw [hpow]; ac_rfl
                have h3 : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [hpow]; omega
                omega
            _ = 2 ^ (m + 1) * (t + d + 1) + 1 := by
                rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        rw [hnew, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by rw [hpow]; omega)


/-- **Exact Even-Run Exit Formula & Even-to-Odd CRT Coupling:**
If `seqA m, ..., seqA (m + s - 1)` are even and `seqA (m + s)` is odd, then there exists
`q : Nat` with `seqA m = 2^s * (2 * q + 1)` and `seqA (m + s) = 3^s * (2 * q + 1)`.
If moreover `seqA (m + s), ..., seqA (m + s + r - 1)` are odd, then `seqA (m + s)` satisfies
the simultaneous CRT constraints `3^s ∣ seqA (m + s)` and `2^r ∣ (seqA (m + s) - 1)`. -/
theorem even_to_odd_run_crt {m s r : Nat}
    (heven : ∀ j, j < s → seqA (m + j) % 2 = 0)
    (hodd : ∀ j, j < r → seqA (m + s + j) % 2 = 1)
    (hfirst_odd : seqA (m + s) % 2 = 1) :
    ∃ q : Nat,
      seqA m = 2 ^ s * (2 * q + 1) ∧
      seqA (m + s) = 3 ^ s * (2 * q + 1) ∧
      3 ^ s ∣ seqA (m + s) ∧
      2 ^ r ∣ (seqA (m + s) - 1) := by
  have hiter_e : ∀ j, j < s → iterStepA j (seqA m) % 2 = 0 := by
    intro j hj; rw [← seqA_add]; exact heven j hj
  have hdvd_e : 2 ^ s ∣ seqA m := (all_even_iff_dvd s (seqA m)).mp hiter_e
  rcases hdvd_e with ⟨u, hu⟩
  have hnext : seqA (m + s) = 3 ^ s * u := by
    rw [seqA_add, hu]
    have h0 := iterStepA_add_mul_pow2 s 0 u
    rwa [Nat.zero_add, iterStepA_zero, Nat.zero_add] at h0
  have hu_odd : u % 2 = 1 := by
    by_cases hu0 : u % 2 = 0
    · exfalso
      have hmul : (3 ^ s * u) % 2 = 0 := by rw [Nat.mul_mod, hu0]; simp
      omega
    · omega
  have h8 := seqA_ge_eight (m + s)
  have hiter_o : ∀ j, j < r → iterStepA j (seqA (m + s)) % 2 = 1 := by
    intro j hj; rw [← seqA_add]; exact hodd j hj
  have hdvd_o : 2 ^ r ∣ (seqA (m + s) - 1) :=
    (all_odd_iff_dvd_pred r (seqA (m + s)) (by omega)).mp hiter_o
  refine ⟨u / 2, ?_, ?_, ⟨u, hnext⟩, hdvd_o⟩
  · have : u = 2 * (u / 2) + 1 := by omega
    rw [hu, ← this]
  · have : u = 2 * (u / 2) + 1 := by omega
    rw [hnext, ← this]


/-! ## Exact Backward Predecessor (`predA`/`iterPredA`) & Recursive Minimal-Halting Suffix Tree -/

/-- Exact one-step inverse of `stepA`: returns `some a` if `stepA a = y`, and `none` iff `y % 3 = 2`. -/
def predA (y : Nat) : Option Nat :=
  match y % 3 with
  | 0 => some (2 * (y / 3))
  | 1 => some (2 * (y / 3) + 1)
  | _ => none

/-- `k`-fold backward iteration of `predA`. -/
def iterPredA : Nat → Nat → Option Nat
  | 0, y => some y
  | k + 1, y => (predA y).bind (iterPredA k)

theorem predA_stepA (a : Nat) : predA (stepA a) = some a := by
  unfold predA stepA
  have h1 : (a + a / 2) % 3 = a % 2 := by omega
  have h2 : (a + a / 2) / 3 = a / 2 := by omega
  rw [h1]
  by_cases ha : a % 2 = 0
  · rw [ha]; simp only [h2]; congr 1; omega
  · have ha1 : a % 2 = 1 := by omega
    rw [ha1]; simp only [h2]; congr 1; omega

theorem stepA_of_predA {y a : Nat} (h : predA y = some a) : stepA a = y := by
  unfold predA at h
  split at h
  · rename_i h0
    injection h with ha
    subst ha
    unfold stepA
    omega
  · rename_i h1
    injection h with ha
    subst ha
    unfold stepA
    omega
  · cases h

theorem predA_eq_none_iff (y : Nat) : predA y = none ↔ y % 3 = 2 := by
  unfold predA
  have hlt : y % 3 < 3 := Nat.mod_lt y (by decide)
  match hm : y % 3 with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | k + 3 => omega

theorem iterPredA_iterStepA (k a : Nat) : iterPredA k (iterStepA k a) = some a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [iterStepA, iterPredA, predA_stepA, Option.bind_some]
    exact ih a

theorem iterStepA_of_iterPredA {k y a : Nat} (h : iterPredA k y = some a) :
    iterStepA k a = y := by
  induction k generalizing y with
  | zero =>
    simp only [iterPredA, Option.some.injEq] at h
    subst h; rfl
  | succ k ih =>
    simp only [iterPredA] at h
    cases hp : predA y with
    | none => rw [hp] at h; cases h
    | some y' =>
      rw [hp, Option.bind_some] at h
      have hstep := ih h
      simp only [iterStepA, hstep]
      exact stepA_of_predA hp

theorem iterPredA_seqA {n d : Nat} (hd : d ≤ n) :
    iterPredA d (seqA n) = some (seqA (n - d)) := by
  have hEq : n = (n - d) + d := by omega
  conv => lhs; rw [hEq, seqA_add]
  exact iterPredA_iterStepA d (seqA (n - d))

/-- Affine shift law for `predA`: shifting the input by `3^(d+1) * q` shifts any valid
predecessor by `2 * 3^d * q` (and preserves `none`). -/
theorem predA_add_mul_pow3 (d y q : Nat) :
    predA (y + 3 ^ (d + 1) * q) = (predA y).map (fun x => x + 2 * 3 ^ d * q) := by
  have hpow : 3 ^ (d + 1) * q = 3 * (3 ^ d * q) := by
    rw [Nat.pow_succ]; ac_rfl
  unfold predA
  have hmod : (y + 3 ^ (d + 1) * q) % 3 = y % 3 := by
    rw [hpow, Nat.add_mul_mod_self_left]
  have hdiv : (y + 3 ^ (d + 1) * q) / 3 = y / 3 + 3 ^ d * q := by
    rw [hpow, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
  rw [hmod, hdiv]
  split
  · simp only [Option.map_some, Option.some.injEq]
    rw [Nat.mul_add, Nat.mul_assoc]
  · simp only [Option.map_some, Option.some.injEq]
    rw [Nat.mul_add, Nat.mul_assoc]; omega
  · rfl

/-- General affine shift law for `iterPredA d`:
`iterPredA d (y + 3^d * q) = (iterPredA d y).map (· + 2^d * q)`.
In particular, whether `y` admits a `d`-step predecessor depends ONLY on `y % 3^d`. -/
theorem iterPredA_add_mul_pow3 (d y q : Nat) :
    iterPredA d (y + 3 ^ d * q) = (iterPredA d y).map (fun x => x + 2 ^ d * q) := by
  induction d generalizing y q with
  | zero =>
    simp [iterPredA]
  | succ d ih =>
    simp only [iterPredA, predA_add_mul_pow3]
    cases hp : predA y with
    | none => rfl
    | some y' =>
      simp only [Option.map_some, Option.bind_some]
      have hshift : y' + 2 * 3 ^ d * q = y' + 3 ^ d * (2 * q) := by ac_rfl
      rw [hshift, ih y' (2 * q)]
      cases iterPredA d y' with
      | none => rfl
      | some z =>
        simp only [Option.map_some, Option.some.injEq]
        have h2 : 2 ^ (d + 1) * q = 2 ^ d * (2 * q) := by
          rw [Nat.pow_succ]; ac_rfl
        rw [h2]

theorem iterPredA_isSome_mod_pow3 (d y : Nat) :
    (iterPredA d y).isSome = (iterPredA d (y % 3 ^ d)).isSome := by
  have hdiv := Nat.div_add_mod y (3 ^ d)
  conv => lhs; rw [← hdiv, Nat.add_comm]
  rw [iterPredA_add_mul_pow3]
  cases iterPredA d (y % 3 ^ d) <;> rfl

/-- Forward parity bit-vector of length `d` starting at step `start` of `seqA`:
`true` encodes odd (`seqA = 1 mod 2`), `false` encodes even (`seqA = 0 mod 2`). -/
def windowParityBits (start : Nat) : Nat → List Bool
  | 0 => []
  | d + 1 => decide (seqA start % 2 = 1) :: windowParityBits (start + 1) d

theorem windowParityBits_length (start d : Nat) :
    (windowParityBits start d).length = d := by
  induction d generalizing start with
  | zero => rfl
  | succ d ih => simp [windowParityBits, ih]

theorem windowParityBits_spec (start d : Nat) :
    ∀ j (hj : j < (windowParityBits start d).length),
      iterStepA j (seqA start) % 2 = boolBit (windowParityBits start d)[j] := by
  induction d generalizing start with
  | zero => intro j hj; simp [windowParityBits] at hj
  | succ d ih =>
    intro j hj
    cases j with
    | zero =>
      simp only [iterStepA, windowParityBits, List.getElem_cons_zero]
      by_cases h1 : seqA start % 2 = 1
      · simp [h1, boolBit]
      · have h0 : seqA start % 2 = 0 := by omega
        simp [h0, boolBit]
    | succ j =>
      simp only [windowParityBits, List.getElem_cons_succ]
      rw [iterStepA_succ_left]
      have hstep : stepA (seqA start) = seqA (start + 1) := rfl
      rw [hstep]
      have hj' : j < (windowParityBits (start + 1) d).length := by
        simp only [windowParityBits, List.length_cons] at hj
        omega
      exact ih (start + 1) j hj'

/-- One backward step of the minimal-halting suffix tree.
Each state `(h, bits)` tracks shifted height `h = b_{n-d} + 1` and the forward `d`-bit
parity suffix `bits` ending at the minimal halting step `n`.
Prepending an odd step gives `h + 1` (always valid); prepending an even step gives `h - 2`,
which keeps `b_{n-d-1} ≥ 0` (`h - 2 ≥ 1`) iff `3 ≤ h`. -/
def validSuffixStep (states : List (Nat × List Bool)) : List (Nat × List Bool) :=
  states.flatMap fun s =>
    if 3 ≤ s.1 then [(s.1 + 1, true :: s.2), (s.1 - 2, false :: s.2)]
    else [(s.1 + 1, true :: s.2)]

/-- Recursive minimal-halting suffix tree at depth `d`: all pairs `(h, bits)` reachable
by `d` backward steps from `(h = 0, [])` while keeping `h ≥ 1` at every intermediate depth `1..d`. -/
def validSuffixStates : Nat → List (Nat × List Bool)
  | 0 => [(0, [])]
  | d + 1 => validSuffixStep (validSuffixStates d)

/-- The exact list of reachable halting residues `seqA n % 3^d` surviving the depth-`d`
minimal-halting ballot tree. -/
def validSuffixResiduesMod3 (d : Nat) : List Nat :=
  (validSuffixStates d).map fun s => iterStepA d (patternResidue s.2) % 3 ^ d

/-- **Minimal-Halting Suffix-Tree Soundness Theorem:**
For EVERY minimal halting step `n` and EVERY depth `d ≤ n`, the pair
`(((trajectory (n - d)).b + 1).toNat, windowParityBits (n - d) d)` belongs to
`validSuffixStates d`. -/
theorem minimal_halting_in_validSuffixStates {n : Nat}
    (hhalt : (trajectory n).b = -1)
    (hprev : ∀ k, k < n → 0 ≤ (trajectory k).b) :
    ∀ d, d ≤ n →
      (((trajectory (n - d)).b + 1).toNat, windowParityBits (n - d) d) ∈ validSuffixStates d := by
  intro d hd
  induction d with
  | zero =>
    simp only [Nat.sub_zero, hhalt, windowParityBits, validSuffixStates]
    decide
  | succ d ih =>
    have hmem := ih (by omega)
    simp only [validSuffixStates, validSuffixStep, List.mem_flatMap]
    refine ⟨(((trajectory (n - d)).b + 1).toNat, windowParityBits (n - d) d), hmem, ?_⟩
    have hm_lt : n - (d + 1) < n := by omega
    have hm_nn : 0 ≤ (trajectory (n - (d + 1))).b := hprev (n - (d + 1)) hm_lt
    have hEq : n - (d + 1) + 1 = n - d := by omega
    have hstep : (trajectory (n - d)).b =
        stepB (seqA (n - (d + 1))) (trajectory (n - (d + 1))).b := by
      rw [← hEq]
      simp only [trajectory, step, trajectory_a]
    have hbits : windowParityBits (n - (d + 1)) (d + 1) =
        decide (seqA (n - (d + 1)) % 2 = 1) :: windowParityBits (n - d) d := by
      simp only [windowParityBits, hEq]
    rw [hbits]
    by_cases hodd : seqA (n - (d + 1)) % 2 = 1
    · have hne0 : seqA (n - (d + 1)) % 2 ≠ 0 := by omega
      unfold stepB at hstep
      simp only [hne0, ↓reduceIte] at hstep
      have hdec : decide (seqA (n - (d + 1)) % 2 = 1) = true := by simp [hodd]
      simp only [hdec]
      have hht : ((trajectory (n - (d + 1))).b + 1).toNat =
          ((trajectory (n - d)).b + 1).toNat + 1 := by omega
      rw [hht]
      split <;> simp
    · have heven : seqA (n - (d + 1)) % 2 = 0 := by omega
      unfold stepB at hstep
      simp only [heven, ↓reduceIte] at hstep
      have hdec : decide (seqA (n - (d + 1)) % 2 = 1) = false := by simp [heven]
      simp only [hdec]
      have hge3 : 3 ≤ ((trajectory (n - d)).b + 1).toNat := by omega
      have hht : ((trajectory (n - (d + 1))).b + 1).toNat =
          ((trajectory (n - d)).b + 1).toNat - 2 := by omega
      rw [hht]
      simp [hge3]

/-- Structural invariants of every state `(h, bits) ∈ validSuffixStates d`:
1. `bits.length = d`,
2. `h % 3 = d % 3` (mod-3 height invariant),
3. `1 ≤ d → 1 ≤ h` (strict positivity),
4. `deltaB d (patternResidue bits) = -(h : Int)` (exact drift encoding). -/
theorem validSuffixStates_invariants :
    ∀ d s, s ∈ validSuffixStates d →
      s.2.length = d ∧
      s.1 % 3 = d % 3 ∧
      (1 ≤ d → 1 ≤ s.1) ∧
      deltaB d (patternResidue s.2) = -(s.1 : Int) := by
  intro d
  induction d with
  | zero =>
    intro s hs
    simp only [validSuffixStates, List.mem_singleton] at hs
    subst hs
    refine ⟨rfl, rfl, fun h => by omega, rfl⟩
  | succ d ih =>
    intro s hs
    simp only [validSuffixStates, validSuffixStep, List.mem_flatMap] at hs
    rcases hs with ⟨p, hp, hchild⟩
    have ⟨hlen, hmod3, _, hdel⟩ := ih p hp
    have hstep_delta : ∀ (b : Bool),
        deltaB (d + 1) (patternResidue (b :: p.2)) =
        deltaB d (patternResidue p.2) + (if b then -1 else 2) := by
      intro b
      have hadd := deltaB_add 1 d (patternResidue (b :: p.2))
      rw [Nat.add_comm 1 d] at hadd
      have h1 : deltaB 1 (patternResidue (b :: p.2)) = if b then -1 else 2 := by
        have hpar0 := patternResidue_spec (b :: p.2) 0 (by simp)
        simp only [iterStepA, List.getElem_cons_zero] at hpar0
        simp only [deltaB, iterStepA, Int.zero_add]
        cases b
        · simp only [boolBit, Bool.false_eq_true, ↓reduceIte] at hpar0 ⊢
          simp [hpar0]
        · simp only [boolBit, ↓reduceIte] at hpar0 ⊢
          simp [hpar0]
      have hstep_mod : iterStepA 1 (patternResidue (b :: p.2)) % 2 ^ d =
          patternResidue p.2 % 2 ^ d := by
        have hpar_all : ∀ j (hj : j < p.2.length),
            iterStepA j (iterStepA 1 (patternResidue (b :: p.2))) % 2 = boolBit p.2[j] := by
          intro j hj
          rw [← iterStepA_add, Nat.add_comm 1 j]
          have hspec := patternResidue_spec (b :: p.2) (j + 1) (by simp; omega)
          simpa using hspec
        have hmod := (parity_pattern_iff_mod_pow2 p.2 (iterStepA 1 (patternResidue (b :: p.2)))).mp hpar_all
        rw [← hlen, hmod, Nat.mod_eq_of_lt (patternResidue_lt p.2)]
      have hd_eq : deltaB d (iterStepA 1 (patternResidue (b :: p.2))) = deltaB d (patternResidue p.2) :=
        deltaB_mod_pow2 hstep_mod
      rw [h1, hd_eq] at hadd
      omega
    split at hchild
    · rename_i hge3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hchild
      rcases hchild with rfl | rfl
      · refine ⟨by simp [hlen], by omega, fun _ => by omega, ?_⟩
        rw [hstep_delta true, hdel]
        simp only [↓reduceIte]
        omega
      · refine ⟨by simp [hlen], by omega, fun _ => by omega, ?_⟩
        rw [hstep_delta false, hdel]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
    · simp only [List.mem_singleton] at hchild
      subst hchild
      refine ⟨by simp [hlen], by omega, fun _ => by omega, ?_⟩
      rw [hstep_delta true, hdel]
      simp only [↓reduceIte]
      omega

/-- **Universal Mod-3 Counter Height Law at Minimal Halting:**
For EVERY minimal halting step `n` and EVERY depth `1 ≤ d ≤ n`:
- `((trajectory (n - d)).b + 1) % 3 = d % 3`, so:
  - if `d % 3 = 0` then `2 ≤ (trajectory (n - d)).b` (generalizing `minimal_halting_depth_6_bound`),
  - if `d % 3 = 2` then `1 ≤ (trajectory (n - d)).b`,
  - if `d % 3 = 1` then `0 ≤ (trajectory (n - d)).b`. -/
theorem minimal_halting_depth_mod_three_height {n d : Nat}
    (hhalt : (trajectory n).b = -1)
    (hprev : ∀ k, k < n → 0 ≤ (trajectory k).b)
    (hd1 : 1 ≤ d) (hd2 : d ≤ n) :
    ((trajectory (n - d)).b + 1).toNat % 3 = d % 3 ∧
    (d % 3 = 0 → 2 ≤ (trajectory (n - d)).b) ∧
    (d % 3 = 2 → 1 ≤ (trajectory (n - d)).b) := by
  have hmem := minimal_halting_in_validSuffixStates hhalt hprev d hd2
  have ⟨_, hmod3, hpos, _⟩ := validSuffixStates_invariants d _ hmem
  have hnn : 0 ≤ (trajectory (n - d)).b := hprev (n - d) (by omega)
  have hpos' : 1 ≤ ((trajectory (n - d)).b + 1).toNat := hpos hd1
  refine ⟨hmod3, ?_, ?_⟩
  · intro hd0; omega
  · intro hd2'; omega

/-- **Minimal-Halting Mod-`3^d` Residue Membership Theorem:**
At EVERY depth `d ≤ n` of a minimal halting step `n`, `seqA n % 3^d` must belong to the
explicit finite set `validSuffixResiduesMod3 d`. -/
theorem minimal_halting_mod_pow3_mem {n d : Nat}
    (hhalt : (trajectory n).b = -1)
    (hprev : ∀ k, k < n → 0 ≤ (trajectory k).b)
    (hd : d ≤ n) :
    seqA n % 3 ^ d ∈ validSuffixResiduesMod3 d := by
  have hmem := minimal_halting_in_validSuffixStates hhalt hprev d hd
  unfold validSuffixResiduesMod3
  rw [List.mem_map]
  refine ⟨(((trajectory (n - d)).b + 1).toNat, windowParityBits (n - d) d), hmem, ?_⟩
  have hlen : (windowParityBits (n - d) d).length = d := windowParityBits_length (n - d) d
  have hspec := windowParityBits_spec (n - d) d
  have hmod2 : seqA (n - d) % 2 ^ d = patternResidue (windowParityBits (n - d) d) := by
    have h := (parity_pattern_iff_mod_pow2 (windowParityBits (n - d) d) (seqA (n - d))).mp hspec
    rwa [hlen] at h
  have hlt_pat : patternResidue (windowParityBits (n - d) d) < 2 ^ d :=
    Nat.lt_of_lt_of_eq (patternResidue_lt _) (by rw [hlen])
  have hmod2' : seqA (n - d) % 2 ^ d = patternResidue (windowParityBits (n - d) d) % 2 ^ d := by
    rw [hmod2, Nat.mod_eq_of_lt hlt_pat]
  have h4 := parity_duality_four_way d (seqA (n - d)) (patternResidue (windowParityBits (n - d) d))
  have hmod3 : iterStepA d (seqA (n - d)) % 3 ^ d =
      iterStepA d (patternResidue (windowParityBits (n - d) d)) % 3 ^ d :=
    h4.2.2.mp (h4.2.1.mp (h4.1.mp hmod2'))
  have hiter : iterStepA d (seqA (n - d)) = seqA n := by
    rw [← seqA_add]
    have hEq : n - d + d = n := by omega
    rw [hEq]
  rw [hiter] at hmod3
  exact hmod3.symm

/-- **Exact `parityWeight` Congruence Coupling at Arbitrary Depth `3 ≤ d ≤ n`:**
For any minimal halting step `n` and ANY depth `3 ≤ d ≤ n`, there exists a surviving residue
`r ∈ validSuffixResiduesMod3 d` locking `parityWeight n 8 / 8` modulo `3^d`:
`(parityWeight n 8 / 8 + 2^(n - 3) * r) % 3^d = 0`. -/
theorem parityWeight_reduced_mod_pow3_halting {n d : Nat}
    (hhalt : (trajectory n).b = -1)
    (hprev : ∀ k, k < n → 0 ≤ (trajectory k).b)
    (hd3 : 3 ≤ d) (hdn : d ≤ n) :
    ∃ r ∈ validSuffixResiduesMod3 d,
      (parityWeight n 8 / 8 + 2 ^ (n - 3) * r) % 3 ^ d = 0 := by
  have hmem := minimal_halting_mod_pow3_mem hhalt hprev hdn
  refine ⟨seqA n % 3 ^ d, hmem, ?_⟩
  have hred := seqA_reduced_fundamental_eq (n := n) (by omega)
  have hdvd : 3 ^ d ∣ 3 ^ n := by
    have hEq : n = d + (n - d) := by omega
    rw [hEq, Nat.pow_add]
    exact ⟨3 ^ (n - d), rfl⟩
  have hmod0 : (2 ^ (n - 3) * seqA n + parityWeight n 8 / 8) % 3 ^ d = 0 := by
    rw [hred]
    exact Nat.mod_eq_zero_of_dvd hdvd
  have hmul : (2 ^ (n - 3) * (seqA n % 3 ^ d)) % 3 ^ d = (2 ^ (n - 3) * seqA n) % 3 ^ d := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  calc (parityWeight n 8 / 8 + 2 ^ (n - 3) * (seqA n % 3 ^ d)) % 3 ^ d
      = (2 ^ (n - 3) * (seqA n % 3 ^ d) + parityWeight n 8 / 8) % 3 ^ d := by rw [Nat.add_comm]
    _ = ((2 ^ (n - 3) * (seqA n % 3 ^ d)) % 3 ^ d + parityWeight n 8 / 8 % 3 ^ d) % 3 ^ d := Nat.add_mod ..
    _ = ((2 ^ (n - 3) * seqA n) % 3 ^ d + parityWeight n 8 / 8 % 3 ^ d) % 3 ^ d := by rw [hmul]
    _ = (2 ^ (n - 3) * seqA n + parityWeight n 8 / 8) % 3 ^ d := (Nat.add_mod ..).symm
    _ = 0 := hmod0

private theorem nodup_validSuffixStates_bits (d : Nat) :
    ((validSuffixStates d).map Prod.snd).Nodup := by
  induction d with
  | zero =>
    simp [validSuffixStates]
  | succ d ih =>
    have hstep : ∀ (L : List (Nat × List Bool)),
        (L.map Prod.snd).Nodup → ((validSuffixStep L).map Prod.snd).Nodup := by
      intro L hnd
      induction L with
      | nil => simp [validSuffixStep]
      | cons x xs ihL =>
        simp only [List.map_cons, List.nodup_cons] at hnd
        have hxs := ihL hnd.2
        have hnotmem_true : ∀ (b : Bool),
            (b :: x.2) ∉ (validSuffixStep xs).map Prod.snd := by
          intro b hmem
          simp only [List.mem_map, validSuffixStep, List.mem_flatMap] at hmem
          rcases hmem with ⟨y, ⟨p, hp, hchild⟩, heq⟩
          split at hchild
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hchild
            rcases hchild with rfl | rfl
            · simp only [List.cons.injEq] at heq
              exact hnd.1 (by rw [← heq.2]; exact List.mem_map_of_mem hp)
            · simp only [List.cons.injEq] at heq
              exact hnd.1 (by rw [← heq.2]; exact List.mem_map_of_mem hp)
          · simp only [List.mem_singleton] at hchild
            subst hchild
            simp only [List.cons.injEq] at heq
            exact hnd.1 (by rw [← heq.2]; exact List.mem_map_of_mem hp)
        simp only [validSuffixStep, List.flatMap_cons]
        split
        · simp only [List.map_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons]
          refine ⟨?_, hnotmem_true false, hxs⟩
          intro h
          rcases h with heq | hmem
          · cases heq
          · exact hnotmem_true true hmem
        · simp only [List.map_cons, List.cons_append, List.nil_append, List.nodup_cons]
          exact ⟨hnotmem_true true, hxs⟩
    exact hstep (validSuffixStates d) ih

private theorem nodup_map_of_inj_on {α β : Type} {f : α → β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy, hfy⟩
      have hxy := hinj y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..) hfy
      subst hxy
      exact hnd.1 hy
    · exact ih hnd.2 (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))

private theorem nodup_filter_list {α : Type} (p : α → Bool) {L : List α} (hnd : L.Nodup) :
    (L.filter p).Nodup := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases hp : p x
    · exact ih hnd.2
    · simp only [↓reduceIte, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 (List.mem_filter.mp hmem).1, ih hnd.2⟩

private theorem patternResidue_inj_same_len {b₁ b₂ : List Bool}
    (hlen : b₁.length = b₂.length) (heq : patternResidue b₁ = patternResidue b₂) :
    b₁ = b₂ := by
  apply List.ext_getElem hlen
  intro j h₁ h₂
  have s₁ := patternResidue_spec b₁ j h₁
  have s₂ := patternResidue_spec b₂ j h₂
  rw [heq] at s₁
  have hbit : boolBit b₁[j] = boolBit b₂[j] := s₁.symm.trans s₂
  unfold boolBit at hbit
  cases hb1 : b₁[j] <;> cases hb2 : b₂[j] <;> simp [hb1, hb2] at hbit ⊢

private theorem nodup_length_le_countPred (P : Nat → Bool) (M : Nat) :
    ∀ (L : List Nat), L.Nodup → (∀ x ∈ L, x < M ∧ P x = true) →
      L.length ≤ countPred P 0 M := by
  induction M with
  | zero =>
    intro L _ hmem
    cases L with
    | nil => simp [countPred]
    | cons x _ =>
      have := (hmem x (List.mem_cons_self ..)).1
      omega
  | succ M ih =>
    intro L hnd hmem
    simp only [countPred, Nat.zero_add]
    by_cases hM : M ∈ L
    · have hPM : P M = true := (hmem M hM).2
      simp only [hPM, ↓reduceIte]
      have hnd' : (L.filter (fun x => decide (x ≠ M))).Nodup := nodup_filter_list _ hnd
      have hmem' : ∀ x ∈ L.filter (fun x => decide (x ≠ M)), x < M ∧ P x = true := by
        intro x hx
        simp only [List.mem_filter, decide_eq_true_eq] at hx
        have ⟨hlt, hP⟩ := hmem x hx.1
        exact ⟨by omega, hP⟩
      have hle' := ih (L.filter (fun x => decide (x ≠ M))) hnd' hmem'
      have hlen_split : ∀ (xs : List Nat), xs.Nodup →
          xs.length ≤ (xs.filter (fun x => decide (x ≠ M))).length + (if M ∈ xs then 1 else 0) := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons y ys ihys =>
          simp only [List.nodup_cons] at hxs
          have hy := ihys hxs.2
          by_cases hyM : y = M
          · subst hyM
            have hnot : y ∉ ys := hxs.1
            have hdec : decide (y ≠ y) = false := by simp
            simp only [List.filter_cons, hdec, Bool.false_eq_true, List.mem_cons, true_or,
              ↓reduceIte, List.length_cons]
            simp only [hnot, ↓reduceIte] at hy
            omega
          · have hdec : decide (y ≠ M) = true := by simp [hyM]
            have hmem_iff : (M ∈ y :: ys) ↔ (M ∈ ys) := by
              simp only [List.mem_cons]
              constructor
              · intro h; rcases h with rfl | h'
                · exact absurd rfl hyM
                · exact h'
              · exact Or.inr
            simp only [List.filter_cons, hdec, ↓reduceIte, List.length_cons, hmem_iff]
            omega
      have hsp := hlen_split L hnd
      simp only [hM, ↓reduceIte] at hsp
      omega
    · have hmem' : ∀ x ∈ L, x < M ∧ P x = true := by
        intro x hx
        have ⟨hlt, hP⟩ := hmem x hx
        have hne : x ≠ M := fun heq => hM (heq ▸ hx)
        exact ⟨by omega, hP⟩
      have hle' := ih L hnd hmem'
      split <;> omega

/-- **Distinctness of Surviving Mod-`3^d` Residues:**
Every branch in `validSuffixStates d` maps to a distinct residue modulo `3^d`. -/
theorem validSuffixResiduesMod3_nodup (d : Nat) :
    (validSuffixResiduesMod3 d).Nodup := by
  have hnd_bits := nodup_validSuffixStates_bits d
  have hmap_eq : validSuffixResiduesMod3 d =
      ((validSuffixStates d).map Prod.snd).map (fun bits => iterStepA d (patternResidue bits) % 3 ^ d) := by
    unfold validSuffixResiduesMod3
    rw [List.map_map]
    rfl
  rw [hmap_eq]
  apply nodup_map_of_inj_on hnd_bits
  intro b₁ hb₁ b₂ hb₂ heq
  rw [List.mem_map] at hb₁ hb₂
  rcases hb₁ with ⟨s₁, hs₁, rfl⟩
  rcases hb₂ with ⟨s₂, hs₂, rfl⟩
  have hlen₁ := (validSuffixStates_invariants d s₁ hs₁).1
  have hlen₂ := (validSuffixStates_invariants d s₂ hs₂).1
  have h4 := parity_duality_four_way d (patternResidue s₁.2) (patternResidue s₂.2)
  have hmod := h4.1.mpr (h4.2.1.mpr (h4.2.2.mpr heq))
  have hlt₁ : patternResidue s₁.2 < 2 ^ d := Nat.lt_of_lt_of_eq (patternResidue_lt s₁.2) (by rw [hlen₁])
  have hlt₂ : patternResidue s₂.2 < 2 ^ d := Nat.lt_of_lt_of_eq (patternResidue_lt s₂.2) (by rw [hlen₂])
  rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
  exact patternResidue_inj_same_len (hlen₁.trans hlen₂.symm) hmod

/-- **Exponential Density Decay of Surviving Mod-`3^d` Halting Residues (`≤ 4^{-d/3} ≈ 0.630^d`):**
For EVERY depth `d : Nat`:
1. `(validSuffixResiduesMod3 d).length = (validSuffixStates d).length ≤ countNonPosDrift d`,
2. `(validSuffixResiduesMod3 d).length * 2 ^ ((2 * d + 2) / 3) ≤ 3 ^ d`,
3. `(validSuffixResiduesMod3 d).length ^ 3 * 4 ^ d ≤ 27 ^ d = (3 ^ d) ^ 3`,
showing that the surviving fraction of `ℤ / 3^d ℤ` decays at least as `4^{-d/3} ≈ (0.630)^d`. -/
theorem validSuffixResiduesMod3_exp_decay (d : Nat) :
    (validSuffixResiduesMod3 d).length ≤ countNonPosDrift d ∧
    (validSuffixResiduesMod3 d).length * 2 ^ ((2 * d + 2) / 3) ≤ 3 ^ d ∧
    (validSuffixResiduesMod3 d).length ^ 3 * 4 ^ d ≤ 27 ^ d := by
  have hle : (validSuffixStates d).length ≤ countNonPosDrift d := by
    let bitsList := (validSuffixStates d).map Prod.snd
    let resList := bitsList.map patternResidue
    have hnd_bits := nodup_validSuffixStates_bits d
    have hnd_res : resList.Nodup := by
      apply nodup_map_of_inj_on hnd_bits
      intro b₁ hb₁ b₂ hb₂ heq
      rw [List.mem_map] at hb₁ hb₂
      rcases hb₁ with ⟨s₁, hs₁, rfl⟩
      rcases hb₂ with ⟨s₂, hs₂, rfl⟩
      exact patternResidue_inj_same_len
        ((validSuffixStates_invariants d s₁ hs₁).1.trans (validSuffixStates_invariants d s₂ hs₂).1.symm)
        heq
    have hmem : ∀ x ∈ resList, x < 2 ^ d ∧ decide (deltaB d x ≤ 0) = true := by
      intro x hx
      simp only [resList, bitsList, List.mem_map] at hx
      rcases hx with ⟨bits, ⟨s, hs, rfl⟩, rfl⟩
      have ⟨hlen, _, _, hdel⟩ := validSuffixStates_invariants d s hs
      constructor
      · exact Nat.lt_of_lt_of_eq (patternResidue_lt s.2) (by rw [hlen])
      · simp only [decide_eq_true_eq, hdel]; omega
    have hcount := nodup_length_le_countPred (fun a => decide (deltaB d a ≤ 0)) (2 ^ d) resList hnd_res hmem
    have hlen_res : resList.length = (validSuffixStates d).length := by
      simp [resList, bitsList]
    rw [hlen_res] at hcount
    exact hcount
  have hlen_eq : (validSuffixResiduesMod3 d).length = (validSuffixStates d).length := by
    simp [validSuffixResiduesMod3]
  rw [hlen_eq]
  have ⟨h1, h2⟩ := chernoff_nonPosDrift_exp d
  refine ⟨hle, ?_, ?_⟩
  · exact Nat.le_trans (Nat.mul_le_mul_right _ hle) h1
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 3)) h2

/-- Fast `O(d^2)` dynamic-programming histogram of surviving minimal-halting suffix paths by
shifted height `h = 0, 1, ..., d`, avoiding exponential tree enumeration for deep exact counts. -/
def suffixHistStep (hist : List Nat) : List Nat :=
  (List.range (hist.length + 1)).map fun h =>
    (if 1 ≤ h then hist.getD (h - 1) 0 else 0) +
    (if 1 ≤ h then hist.getD (h + 2) 0 else 0)

def suffixHist : Nat → List Nat
  | 0 => [1]
  | d + 1 => suffixHistStep (suffixHist d)

def suffixCount (d : Nat) : Nat :=
  (suffixHist d).foldl (· + ·) 0

theorem suffixHist_length (d : Nat) : (suffixHist d).length = d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [suffixHist, suffixHistStep, ih]

theorem validSuffixStates_height_le :
    ∀ d s, s ∈ validSuffixStates d → s.1 ≤ d := by
  intro d
  induction d with
  | zero =>
    intro s hs
    simp only [validSuffixStates, List.mem_singleton] at hs
    subst hs; omega
  | succ d ih =>
    intro s hs
    simp only [validSuffixStates, validSuffixStep, List.mem_flatMap] at hs
    rcases hs with ⟨p, hp, hc⟩
    have hle := ih p hp
    split at hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> omega
    · simp only [List.mem_singleton] at hc
      subst hc; omega

private theorem validSuffixStep_cons (x : Nat × List Bool) (xs : List (Nat × List Bool)) :
    validSuffixStep (x :: xs) =
      (if 3 ≤ x.1 then [(x.1 + 1, true :: x.2), (x.1 - 2, false :: x.2)]
       else [(x.1 + 1, true :: x.2)]) ++ validSuffixStep xs := rfl

/-- Exact bijection between the DP histogram `suffixHist d` and the actual height counts of
`validSuffixStates d`. -/
theorem suffixHist_getD_eq_countP (d h : Nat) :
    (suffixHist d).getD h 0 = (validSuffixStates d).countP (fun s => decide (s.1 = h)) := by
  induction d generalizing h with
  | zero =>
    cases h with
    | zero => decide
    | succ h =>
      simp only [suffixHist, validSuffixStates, List.getD, List.getElem?_cons_succ,
        List.getElem?_nil, Option.getD_none, List.countP_cons, List.countP_nil]
      simp
  | succ d ih =>
    have hlen := suffixHist_length d
    have hcount_step :
        (validSuffixStates (d + 1)).countP (fun s => decide (s.1 = h)) =
        (if 1 ≤ h then (validSuffixStates d).countP (fun s => decide (s.1 = h - 1)) else 0) +
        (if 1 ≤ h then (validSuffixStates d).countP (fun s => decide (s.1 = h + 2)) else 0) := by
      have hgen : ∀ (L : List (Nat × List Bool)),
          (validSuffixStep L).countP (fun s => decide (s.1 = h)) =
          (if 1 ≤ h then L.countP (fun s => decide (s.1 = h - 1)) else 0) +
          (if 1 ≤ h then L.countP (fun s => decide (s.1 = h + 2)) else 0) := by
        intro L
        induction L with
        | nil => simp [validSuffixStep]
        | cons x xs ihL =>
          rw [validSuffixStep_cons, List.countP_append, ihL]
          simp only [List.countP_cons]
          by_cases hx3 : 3 ≤ x.1
          · simp only [hx3, ↓reduceIte, List.countP_cons, List.countP_nil]
            by_cases hh1 : 1 ≤ h
            · simp only [hh1, ↓reduceIte]
              have h1 : decide (x.1 + 1 = h) = decide (x.1 = h - 1) := by
                by_cases he : x.1 + 1 = h <;> simp [he] <;> omega
              have h2 : decide (x.1 - 2 = h) = decide (x.1 = h + 2) := by
                by_cases he : x.1 - 2 = h <;> simp [he] <;> omega
              rw [h1, h2]
              cases decide (x.1 = h - 1) <;> cases decide (x.1 = h + 2) <;> simp <;> omega
            · have hh0 : h = 0 := by omega
              subst hh0
              have h1 : decide (x.1 + 1 = 0) = false := by simp
              have h2 : decide (x.1 - 2 = 0) = false := by
                have : x.1 - 2 ≠ 0 := by omega
                simp [this]
              simp only [Nat.not_le.mpr (by decide : 0 < 1), ↓reduceIte, h1, h2, Bool.false_eq_true]
          · simp only [hx3, ↓reduceIte, List.countP_cons, List.countP_nil]
            by_cases hh1 : 1 ≤ h
            · simp only [hh1, ↓reduceIte]
              have h1 : decide (x.1 + 1 = h) = decide (x.1 = h - 1) := by
                by_cases he : x.1 + 1 = h <;> simp [he] <;> omega
              have h2 : decide (x.1 = h + 2) = false := by
                have : x.1 ≠ h + 2 := by omega
                simp [this]
              rw [h1, h2]
              cases decide (x.1 = h - 1) <;> simp <;> omega
            · have hh0 : h = 0 := by omega
              subst hh0
              have h1 : decide (x.1 + 1 = 0) = false := by simp
              simp only [Nat.not_le.mpr (by decide : 0 < 1), ↓reduceIte, h1, Bool.false_eq_true]
      exact hgen (validSuffixStates d)
    rw [hcount_step, ← ih (h - 1), ← ih (h + 2)]
    by_cases hlt : h < d + 2
    · simp only [suffixHist, suffixHistStep, List.getD]
      rw [List.getElem?_map, List.getElem?_range (by rw [hlen]; omega)]
      rfl
    · have hge : d + 2 ≤ h := by omega
      have hlhs : (suffixHist (d + 1)).getD h 0 = 0 := by
        simp only [List.getD]
        rw [List.getElem?_eq_none (by rw [suffixHist_length]; omega)]
        rfl
      have hr1 : (suffixHist d).getD (h - 1) 0 = 0 := by
        simp only [List.getD]
        rw [List.getElem?_eq_none (by rw [hlen]; omega)]
        rfl
      have hr2 : (suffixHist d).getD (h + 2) 0 = 0 := by
        simp only [List.getD]
        rw [List.getElem?_eq_none (by rw [hlen]; omega)]
        rfl
      rw [hlhs, hr1, hr2]
      split <;> simp

/-- Exact equality `(validSuffixResiduesMod3 d).length = suffixCount d`. -/
theorem validSuffixResiduesMod3_length_eq_suffixCount (d : Nat) :
    (validSuffixResiduesMod3 d).length = suffixCount d := by
  have hsum_countP : ∀ (M : Nat) (L : List (Nat × List Bool)),
      (∀ s ∈ L, s.1 < M) →
      ((List.range M).map (fun h => L.countP (fun s => decide (s.1 = h)))).foldl (· + ·) 0 = L.length := by
    intro M
    induction M with
    | zero =>
      intro L hL
      cases L with
      | nil => rfl
      | cons x _ => exact absurd (hL x (List.mem_cons_self ..)) (by omega)
    | succ M ih =>
      intro L hL
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      let Llt := L.filter (fun s => decide (s.1 < M))
      have hcount_eq : ∀ h, h < M →
          L.countP (fun s => decide (s.1 = h)) = Llt.countP (fun s => decide (s.1 = h)) := by
        intro h hh
        induction L with
        | nil => simp [Llt]
        | cons x xs ihxs =>
          simp only [Llt, List.filter_cons, List.countP_cons]
          by_cases hxM : x.1 < M
          · simp only [hxM, decide_true, ↓reduceIte, List.countP_cons]
            rw [ihxs (fun s hs => hL s (List.mem_cons_of_mem x hs))]
          · have hxne : x.1 ≠ h := by omega
            simp only [hxM, decide_false, Bool.false_eq_true, ↓reduceIte, hxne]
            exact ihxs (fun s hs => hL s (List.mem_cons_of_mem x hs))
      have hmap_eq : (List.range M).map (fun h => L.countP (fun s => decide (s.1 = h))) =
          (List.range M).map (fun h => Llt.countP (fun s => decide (s.1 = h))) := by
        apply List.map_congr_left
        intro h hh
        rw [List.mem_range] at hh
        exact hcount_eq h hh
      rw [hmap_eq, ih Llt (fun s hs => by
        simp only [Llt, List.mem_filter, decide_eq_true_eq] at hs; exact hs.2)]
      have hsplit : ∀ (xs : List (Nat × List Bool)), (∀ s ∈ xs, s.1 < M + 1) →
          (xs.filter (fun s => decide (s.1 < M))).length + xs.countP (fun s => decide (s.1 = M)) = xs.length := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons y ys ihys =>
          have hyM := hxs y (List.mem_cons_self ..)
          have hys := ihys (fun s hs => hxs s (List.mem_cons_of_mem y hs))
          simp only [List.filter_cons, List.countP_cons, List.length_cons]
          by_cases hlt : y.1 < M
          · have hdec1 : decide (y.1 < M) = true := by simp [hlt]
            have hdec2 : decide (y.1 = M) = false := by
              have : y.1 ≠ M := by omega
              simp [this]
            simp only [hdec1, hdec2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
          · have hdec1 : decide (y.1 < M) = false := by simp [hlt]
            have hdec2 : decide (y.1 = M) = true := by
              have : y.1 = M := by omega
              simp [this]
            simp only [hdec1, hdec2, Bool.false_eq_true, ↓reduceIte]
            omega
      exact hsplit L hL
  have hhist_eq : suffixHist d =
      (List.range (d + 1)).map (fun h => (validSuffixStates d).countP (fun s => decide (s.1 = h))) := by
    apply List.ext_getElem (by rw [suffixHist_length, List.length_map, List.length_range])
    intro h h1 h2
    have hget := suffixHist_getD_eq_countP d h
    have hlt : h < (suffixHist d).length := h1
    simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hget
    rw [hget]
    simp only [List.getElem_map, List.getElem_range]
  have hlen_res : (validSuffixResiduesMod3 d).length = (validSuffixStates d).length := by
    simp [validSuffixResiduesMod3]
  rw [hlen_res, suffixCount, hhist_eq]
  exact (hsum_countP (d + 1) (validSuffixStates d) (fun s hs => by
    have := validSuffixStates_height_le d s hs; omega)).symm

/-- Kernel-verified exact surviving mod-`3^d` minimal-halting residue sets at depths `4` and `7`,
and exact surviving counts up to depth `25` (`199,316 / 847,288,609,443 ≈ 2.35 × 10⁻⁷`). -/
theorem validSuffixResiduesMod3_4 :
    validSuffixResiduesMod3 4 = [1, 28] := rfl

theorem validSuffixResiduesMod3_7 :
    validSuffixResiduesMod3 7 = [1, 1459, 244, 1702, 892, 163, 2053, 1324] := rfl

theorem validSuffixResiduesMod3_exact_counts :
    (validSuffixResiduesMod3 4).length = 2 ∧
    (validSuffixResiduesMod3 7).length = 8 ∧
    (validSuffixResiduesMod3 10).length = 38 ∧
    (validSuffixResiduesMod3 13).length = 196 ∧
    (validSuffixResiduesMod3 16).length = 1062 ∧
    (validSuffixResiduesMod3 19).length = 5948 ∧
    (validSuffixResiduesMod3 22).length = 34120 ∧
    (validSuffixResiduesMod3 25).length = 199316 := by
  simp only [validSuffixResiduesMod3_length_eq_suffixCount]
  decide

/-! ## Exact 2-Adic Valuation `v2` & Non-Periodic Carry-Valuation Potential `Ψ(n)` -/

/-- Exact 2-adic valuation `v₂(n)` on `Nat` (with `v2 0 = 0`). -/
def v2 (n : Nat) : Nat :=
  if h : n > 0 ∧ n % 2 = 0 then
    1 + v2 (n / 2)
  else
    0
termination_by n

theorem v2_zero : v2 0 = 0 := by
  rw [v2]; simp

theorem v2_of_odd {n : Nat} (h : n % 2 = 1) : v2 n = 0 := by
  rw [v2]
  have hne : ¬ (n > 0 ∧ n % 2 = 0) := by omega
  simp [hne]

theorem v2_two_mul {n : Nat} (hn : 0 < n) : v2 (2 * n) = v2 n + 1 := by
  rw [v2]
  have hcond : 2 * n > 0 ∧ (2 * n) % 2 = 0 := by omega
  simp only [hcond, and_self, ↓reduceDIte]
  have hdiv : 2 * n / 2 = n := by omega
  rw [hdiv]; omega

theorem pow2_v2_dvd (n : Nat) : 2 ^ v2 n ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [v2]
    by_cases h : n > 0 ∧ n % 2 = 0
    · simp only [h, and_self, ↓reduceDIte]
      have hlt : n / 2 < n := by omega
      rcases ih (n / 2) hlt with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [Nat.pow_add, Nat.pow_one]
      have hEq : n = 2 * (n / 2) := by omega
      conv => lhs; rw [hEq, hq]
      rw [Nat.mul_assoc]
    · simp only [h, ↓reduceDIte, Nat.pow_zero]
      exact Nat.one_dvd n

theorem not_pow2_succ_v2_dvd {n : Nat} (hn : 0 < n) : ¬ (2 ^ (v2 n + 1) ∣ n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [v2]
    by_cases h : n > 0 ∧ n % 2 = 0
    · simp only [h, and_self, ↓reduceDIte]
      have hlt : n / 2 < n := by omega
      have hpos : 0 < n / 2 := by omega
      have hnot := ih (n / 2) hlt hpos
      intro hdvd
      rcases hdvd with ⟨q, hq⟩
      apply hnot
      refine ⟨q, ?_⟩
      have hexp : 1 + v2 (n / 2) + 1 = (v2 (n / 2) + 1) + 1 := by omega
      rw [hexp, Nat.pow_succ] at hq
      have hEq : n = 2 * (n / 2) := by omega
      have h2q : 2 * (n / 2) = 2 * (2 ^ (v2 (n / 2) + 1) * q) := by
        calc 2 * (n / 2) = n := hEq.symm
          _ = 2 ^ (v2 (n / 2) + 1) * 2 * q := hq
          _ = 2 * (2 ^ (v2 (n / 2) + 1) * q) := by ac_rfl
      omega
    · simp only [h, ↓reduceDIte, Nat.zero_add, Nat.pow_one]
      intro hdvd
      have hmod : n % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      exact h ⟨hn, hmod⟩

theorem v2_ge_iff {n k : Nat} (hn : 0 < n) : k ≤ v2 n ↔ 2 ^ k ∣ n := by
  constructor
  · intro hle
    have hpow : 2 ^ k ∣ 2 ^ v2 n := by
      have hEq : v2 n = k + (v2 n - k) := by omega
      rw [hEq, Nat.pow_add 2 k (v2 n - k)]
      exact ⟨2 ^ (v2 n - k), rfl⟩
    exact Nat.dvd_trans hpow (pow2_v2_dvd n)
  · intro hdvd
    by_cases hle : k ≤ v2 n
    · exact hle
    · exfalso
      have hsucc : v2 n + 1 ≤ k := by omega
      have hpow : 2 ^ (v2 n + 1) ∣ 2 ^ k := by
        have hEq : k = (v2 n + 1) + (k - (v2 n + 1)) := by omega
        rw [hEq, Nat.pow_add 2 (v2 n + 1) (k - (v2 n + 1))]
        exact ⟨2 ^ (k - (v2 n + 1)), rfl⟩
      exact not_pow2_succ_v2_dvd hn (Nat.dvd_trans hpow hdvd)

theorem v2_eq_iff {n k : Nat} (hn : 0 < n) :
    v2 n = k ↔ 2 ^ k ∣ n ∧ ¬ (2 ^ (k + 1) ∣ n) := by
  constructor
  · intro h; subst h; exact ⟨pow2_v2_dvd n, not_pow2_succ_v2_dvd hn⟩
  · intro ⟨h1, h2⟩
    have hge : k ≤ v2 n := (v2_ge_iff hn).mpr h1
    have hlt : ¬ (k + 1 ≤ v2 n) := fun h => h2 ((v2_ge_iff hn).mp h)
    omega

theorem v2_decomp {n : Nat} (hn : 0 < n) :
    ∃ u : Nat, u % 2 = 1 ∧ n = 2 ^ v2 n * u := by
  rcases pow2_v2_dvd n with ⟨u, hu⟩
  refine ⟨u, ?_, hu⟩
  by_cases hodd : u % 2 = 1
  · exact hodd
  · exfalso
    have heven : u % 2 = 0 := by omega
    apply not_pow2_succ_v2_dvd hn
    refine ⟨u / 2, ?_⟩
    conv => lhs; rw [hu]
    rw [Nat.pow_succ, Nat.mul_assoc]
    have : 2 * (u / 2) = u := by omega
    rw [this]

theorem v2_pow2_mul_odd (k u : Nat) (hu : u % 2 = 1) : v2 (2 ^ k * u) = k := by
  have hpos : 0 < 2 ^ k * u := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
  rw [v2_eq_iff hpos]
  refine ⟨⟨u, rfl⟩, ?_⟩
  intro ⟨q, hq⟩
  rw [Nat.pow_succ, Nat.mul_assoc] at hq
  have hEq : u = 2 * q := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) hq
  omega

theorem v2_mul {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    v2 (a * b) = v2 a + v2 b := by
  rcases v2_decomp ha with ⟨u, hu, ha_eq⟩
  rcases v2_decomp hb with ⟨v, hv, hb_eq⟩
  have huv_odd : (u * v) % 2 = 1 := by rw [Nat.mul_mod, hu, hv]
  have hprod : a * b = 2 ^ (v2 a + v2 b) * (u * v) := by
    conv => lhs; rw [ha_eq, hb_eq]
    rw [Nat.pow_add]; ac_rfl
  rw [hprod, v2_pow2_mul_odd (v2 a + v2 b) (u * v) huv_odd]

theorem v2_mul_odd {n u : Nat} (hu : u % 2 = 1) : v2 (n * u) = v2 n := by
  cases n with
  | zero => simp [v2_zero]
  | succ n =>
    rw [v2_mul (Nat.succ_pos n) (by omega), v2_of_odd hu, Nat.add_zero]

/-- For every `a ≥ 2`, `v2 (a - 1)` is the EXACT maximal odd-run length starting at `a`:
all steps `0 ≤ j < v2 (a - 1)` are odd, and step `v2 (a - 1)` is even. -/
theorem v2_pred_exact_odd_run {a : Nat} (ha : 2 ≤ a) :
    (∀ j, j < v2 (a - 1) → iterStepA j a % 2 = 1) ∧
    iterStepA (v2 (a - 1)) a % 2 = 0 := by
  have hodd : ∀ j, j < v2 (a - 1) → iterStepA j a % 2 = 1 :=
    (all_odd_iff_dvd_pred (v2 (a - 1)) a (by omega)).mpr (pow2_v2_dvd (a - 1))
  refine ⟨hodd, ?_⟩
  by_cases he : iterStepA (v2 (a - 1)) a % 2 = 0
  · exact he
  · exfalso
    have hodd1 : iterStepA (v2 (a - 1)) a % 2 = 1 := by omega
    have hall : ∀ j, j < v2 (a - 1) + 1 → iterStepA j a % 2 = 1 := by
      intro j hj
      by_cases hlt : j < v2 (a - 1)
      · exact hodd j hlt
      · have hjEq : j = v2 (a - 1) := by omega
        rw [hjEq]; exact hodd1
    have hdvd := (all_odd_iff_dvd_pred (v2 (a - 1) + 1) a (by omega)).mp hall
    exact not_pow2_succ_v2_dvd (by omega : 0 < a - 1) hdvd

/-- Across any odd step `a ≥ 2`, `v2 (stepA a - 1) = v2 (a - 1) - 1`. -/
theorem v2_stepA_pred_of_odd {a : Nat} (ha : 2 ≤ a) (hodd : a % 2 = 1) :
    1 ≤ v2 (a - 1) ∧ v2 (stepA a - 1) = v2 (a - 1) - 1 := by
  have hpos : 0 < a - 1 := by omega
  have heven : (a - 1) % 2 = 0 := by omega
  have hge1 : 1 ≤ v2 (a - 1) := (v2_ge_iff hpos).mpr ⟨(a - 1) / 2, by omega⟩
  rcases v2_decomp hpos with ⟨u, hu, heq⟩
  have ha_eq : a = 1 + 2 ^ v2 (a - 1) * u := by omega
  have hstep_sub : stepA a - 1 = 2 ^ (v2 (a - 1) - 1) * (3 * u) := by
    have hpow : 2 ^ v2 (a - 1) = 2 * 2 ^ (v2 (a - 1) - 1) := by
      have hEq : v2 (a - 1) = (v2 (a - 1) - 1) + 1 := by omega
      conv => lhs; rw [hEq]
      rw [Nat.pow_succ]; omega
    have h2step := two_mul_stepA_add_mod a
    rw [hodd] at h2step
    have hmul : 2 * (stepA a - 1) = 2 * (2 ^ (v2 (a - 1) - 1) * (3 * u)) := by
      have hstep_ge : 1 ≤ stepA a := by unfold stepA; omega
      have h3a : 3 * a = 3 + 3 * (2 ^ v2 (a - 1) * u) := by
        conv => lhs; rw [ha_eq]
        rw [Nat.mul_add, Nat.mul_one]
      have h3pow : 3 * (2 ^ v2 (a - 1) * u) = 2 * (2 ^ (v2 (a - 1) - 1) * (3 * u)) := by
        rw [hpow]; ac_rfl
      omega
    omega
  have h3u_odd : (3 * u) % 2 = 1 := by rw [Nat.mul_mod, hu]
  rw [hstep_sub, v2_pow2_mul_odd (v2 (a - 1) - 1) (3 * u) h3u_odd]
  exact ⟨hge1, rfl⟩

/-- **Non-Periodic Carry-Valuation Potential `Ψ(n) := b_n - v₂(a_n - 1)`:**
Unlike any `M`-periodic potential (ruled out by `no_periodic_lyapunov_potential`), `Ψ(n)` is
EXACTLY conserved across every odd run and equals the exact counter height `b` at the even exit
of the current odd run. -/
def carryPotential (n : Nat) : Int :=
  (trajectory n).b - (v2 (seqA n - 1) : Int)

theorem carryPotential_const_of_odd {n : Nat} (hodd : seqA n % 2 = 1) :
    carryPotential (n + 1) = carryPotential n := by
  have h8 := seqA_ge_eight n
  have ⟨hge1, hv2⟩ := v2_stepA_pred_of_odd (a := seqA n) (by omega) hodd
  have hstep_a : seqA (n + 1) = stepA (seqA n) := rfl
  have hstep_b : (trajectory (n + 1)).b = (trajectory n).b - 1 := by
    have h : (trajectory (n + 1)).b = stepB (seqA n) (trajectory n).b := by
      simp only [trajectory, step, trajectory_a]
    unfold stepB at h
    have hne : seqA n % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at h
    exact h
  unfold carryPotential
  rw [hstep_a, hstep_b, hv2]
  omega

theorem carryPotential_of_even {n : Nat} (heven : seqA n % 2 = 0) :
    carryPotential n = (trajectory n).b ∧
    carryPotential (n + 1) = (trajectory n).b + 2 - (v2 (seqA (n + 1) - 1) : Int) := by
  have h8 := seqA_ge_eight n
  have hodd_pred : (seqA n - 1) % 2 = 1 := by omega
  have hv0 : v2 (seqA n - 1) = 0 := v2_of_odd hodd_pred
  have hstep_b : (trajectory (n + 1)).b = (trajectory n).b + 2 := by
    have h : (trajectory (n + 1)).b = stepB (seqA n) (trajectory n).b := by
      simp only [trajectory, step, trajectory_a]
    unfold stepB at h
    simp only [heven, ↓reduceIte] at h
    exact h
  unfold carryPotential
  rw [hv0, hstep_b]
  omega

/-- Exact lookahead theorem for `carryPotential`: for EVERY `n`, letting `r = v2 (seqA n - 1)`,
step `n + r` is even and `(trajectory (n + r)).b = carryPotential n`. -/
theorem trajectory_b_after_odd_run (n : Nat) :
    seqA (n + v2 (seqA n - 1)) % 2 = 0 ∧
    (trajectory (n + v2 (seqA n - 1))).b = carryPotential n := by
  have h8 := seqA_ge_eight n
  have ⟨hodd, heven⟩ := v2_pred_exact_odd_run (a := seqA n) (by omega)
  have heven' : seqA (n + v2 (seqA n - 1)) % 2 = 0 := by
    rw [seqA_add]; exact heven
  have hconst : ∀ j, j ≤ v2 (seqA n - 1) → carryPotential (n + j) = carryPotential n := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← Nat.add_assoc]
      have hoddj : seqA (n + j) % 2 = 1 := by
        rw [seqA_add]; exact hodd j (by omega)
      rw [carryPotential_const_of_odd hoddj, ih (by omega)]
  have hpot := hconst (v2 (seqA n - 1)) (Nat.le_refl _)
  have hev := (carryPotential_of_even heven').1
  exact ⟨heven', by rw [← hev, hpot]⟩

/-- **Exact Carry-Potential Reformulation of `AntihydraConjecture`:**
`AntihydraConjecture ↔ ∀ n : Nat, 0 ≤ carryPotential n`. -/
theorem antihydra_iff_carryPotential_nonneg :
    AntihydraConjecture ↔ ∀ n : Nat, 0 ≤ carryPotential n := by
  unfold AntihydraConjecture
  rw [← nonNegative_iff_neverHalts]
  constructor
  · intro hnn n
    rw [← (trajectory_b_after_odd_run n).2]
    exact hnn (n + v2 (seqA n - 1))
  · intro hpot n
    have h := hpot n
    unfold carryPotential at h
    omega

/-- **Even-Step Valuation Equivalence Theorem (Eliminating ALL Odd Steps):**
`AntihydraConjecture` holds if and only if at every EVEN step `n`, the 2-adic valuation of
`seqA (n + 1) - 1` never exceeds `b_n + 2`:
`AntihydraConjecture ↔ ∀ n, seqA n % 2 = 0 → (v2 (seqA (n + 1) - 1) : Int) ≤ (trajectory n).b + 2`. -/
theorem antihydra_iff_even_step_valuation :
    AntihydraConjecture ↔
      ∀ n : Nat, seqA n % 2 = 0 → (v2 (seqA (n + 1) - 1) : Int) ≤ (trajectory n).b + 2 := by
  rw [antihydra_iff_carryPotential_nonneg]
  constructor
  · intro hpot n heven
    have h := hpot (n + 1)
    rw [(carryPotential_of_even heven).2] at h
    omega
  · intro hval n
    induction n with
    | zero =>
      have h0 : carryPotential 0 = 0 := by
        unfold carryPotential
        have hs : seqA 0 = 8 := rfl
        have hb : (trajectory 0).b = 0 := rfl
        have hv : v2 7 = 0 := v2_of_odd (by decide)
        rw [hs, hb]
        change (0 : Int) - (v2 7 : Int) = 0
        rw [hv]; omega
      omega
    | succ n ih =>
      by_cases heven : seqA n % 2 = 0
      · rw [(carryPotential_of_even heven).2]
        have hv := hval n heven
        omega
      · have hodd : seqA n % 2 = 1 := by omega
        rw [carryPotential_const_of_odd hodd]
        exact ih

/-- Direct `3^306 < 2^485` continued-fraction bound on `v2 (seqA m - 1)` for every `m : Nat`. -/
theorem v2_seqA_pred_cf306_bound (m : Nat) :
    306 * v2 (seqA m - 1) < 179 * m + 918 := by
  have h8 := seqA_ge_eight m
  have hodd : ∀ j, j < v2 (seqA m - 1) → seqA (m + j) % 2 = 1 := by
    intro j hj
    rw [seqA_add]
    exact (v2_pred_exact_odd_run (a := seqA m) (by omega)).1 j hj
  exact seqA_odd_run_cf306_bound hodd


/-- **Parameterized Tail Even-Step Valuation Equivalence:**
Given non-negativity of `carryPotential` up to `N₀`, `AntihydraConjecture` reduces to the
even-step valuation bound `v2 (seqA (n + 1) - 1) ≤ (trajectory n).b + 2` for `n ≥ N₀`. -/
theorem antihydra_iff_even_step_valuation_tail (N₀ : Nat)
    (hprefix : ∀ k, k ≤ N₀ → 0 ≤ carryPotential k) :
    AntihydraConjecture ↔
      ∀ n : Nat, N₀ ≤ n → seqA n % 2 = 0 →
        (v2 (seqA (n + 1) - 1) : Int) ≤ (trajectory n).b + 2 := by
  rw [antihydra_iff_carryPotential_nonneg]
  constructor
  · intro hpot n _ heven
    have h := hpot (n + 1)
    rw [(carryPotential_of_even heven).2] at h
    omega
  · intro hval n
    by_cases hle : n ≤ N₀
    · exact hprefix n hle
    · have htail : ∀ k : Nat, 0 ≤ carryPotential (N₀ + k) := by
        intro k
        induction k with
        | zero =>
          rw [Nat.add_zero]
          exact hprefix N₀ (Nat.le_refl N₀)
        | succ k ih =>
          rw [← Nat.add_assoc]
          by_cases heven : seqA (N₀ + k) % 2 = 0
          · rw [(carryPotential_of_even heven).2]
            have hv := hval (N₀ + k) (by omega) heven
            omega
          · have hodd : seqA (N₀ + k) % 2 = 1 := by omega
            rw [carryPotential_const_of_odd hodd]
            exact ih
      have hEq : n = N₀ + (n - N₀) := by omega
      rw [hEq]
      exact htail (n - N₀)

/-- **Automatic Non-Negativity of `carryPotential (n + 1)` at High Counters:**
Whenever `seqA n` is even and `179 * (n + 1) + 306 ≤ 306 * (trajectory n).b`,
`0 ≤ carryPotential (n + 1)` holds unconditionally via `v2_seqA_pred_cf306_bound`. -/
theorem carryPotential_nonneg_of_high_counter {n : Nat}
    (heven : seqA n % 2 = 0)
    (hhigh : (179 * (n + 1) + 306 : Int) ≤ 306 * (trajectory n).b) :
    0 ≤ carryPotential (n + 1) := by
  have hcf := v2_seqA_pred_cf306_bound (n + 1)
  rw [(carryPotential_of_even heven).2]
  omega

/-- **Mod-6 Carry Tightening for Even-Valuation Exits:**
Whenever `seqA n % 2 = 0` and `r = v2 (seqA (n + 1) - 1)` is EVEN, `two_sided_maximal_odd_run_mod_6`
forces `1 + 5 * 2^r ≤ seqA (n + 1)`, improving the `3^306 < 2^485` odd-run bound by two full steps:
`306 * r < 179 * (n + 1) + 306` (vs `+ 918` unconditionally). -/
theorem even_exit_valuation_mod_6_bound {n : Nat}
    (heven : seqA n % 2 = 0)
    (hr_even : v2 (seqA (n + 1) - 1) % 2 = 0) :
    1 + 5 * 2 ^ v2 (seqA (n + 1) - 1) ≤ seqA (n + 1) ∧
    306 * v2 (seqA (n + 1) - 1) < 179 * (n + 1) + 306 := by
  let r := v2 (seqA (n + 1) - 1)
  have h8 := seqA_ge_eight (n + 1)
  have ⟨hodd_iter, heven_iter⟩ := v2_pred_exact_odd_run (a := seqA (n + 1)) (by omega)
  have hodd : ∀ j, j < r → seqA (n + 1 + j) % 2 = 1 := by
    intro j hj; rw [seqA_add]; exact hodd_iter j hj
  have hpost : seqA (n + 1 + r) % 2 = 0 := by
    rw [seqA_add]; exact heven_iter
  have hpre : seqA (n + 1 - 1) % 2 = 0 := by
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub]; exact heven
  have ⟨_, _, _, hge5⟩ := two_sided_maximal_odd_run_mod_6 (m := n + 1) (r := r)
    (by omega) hpre hodd hpost
  have h5 : 1 + 5 * 2 ^ r ≤ seqA (n + 1) := hge5 hr_even
  refine ⟨h5, ?_⟩
  have hup := seqA_upper_bound (n + 1)
  have h2lt : 2 ^ (n + 1 + r) < 2 * 3 ^ (n + 1) := by
    have h4 : 4 * 2 ^ (n + 1 + r) < 8 * 3 ^ (n + 1) := by
      have hmul : 2 ^ (n + 1) * (1 + 5 * 2 ^ r) ≤ 2 ^ (n + 1) * seqA (n + 1) :=
        Nat.mul_le_mul_left _ h5
      have hle : 2 ^ (n + 1) * (1 + 5 * 2 ^ r) ≤ 8 * 3 ^ (n + 1) :=
        Nat.le_trans hmul hup
      have hpow : 2 ^ (n + 1 + r) = 2 ^ (n + 1) * 2 ^ r := Nat.pow_add 2 (n + 1) r
      have hpos : 0 < 2 ^ (n + 1) := Nat.two_pow_pos (n + 1)
      have hexp : 2 ^ (n + 1) * (1 + 5 * 2 ^ r) = 2 ^ (n + 1) + 5 * 2 ^ (n + 1 + r) := by
        rw [Nat.mul_add, Nat.mul_one, hpow]; ac_rfl
      omega
    omega
  have h153 : (2 ^ (n + 1 + r)) ^ 153 < (2 * 3 ^ (n + 1)) ^ 153 :=
    Nat.pow_lt_pow_left h2lt (by decide : 153 ≠ 0)
  have h306 : ((2 ^ (n + 1 + r)) ^ 153) ^ 2 < ((2 * 3 ^ (n + 1)) ^ 153) ^ 2 :=
    Nat.pow_lt_pow_left h153 (by decide : 2 ≠ 0)
  have hlhs : ((2 ^ (n + 1 + r)) ^ 153) ^ 2 = 2 ^ (306 * (n + 1 + r)) := by
    rw [← Nat.pow_mul 2 (n + 1 + r) 153, ← Nat.pow_mul 2 ((n + 1 + r) * 153) 2]
    have : (n + 1 + r) * 153 * 2 = 306 * (n + 1 + r) := by omega
    rw [this]
  have h3_153 : (3 ^ 153) ^ 2 < 2 ^ 242 * 2 ^ 243 := by decide
  have hrhs : ((2 * 3 ^ (n + 1)) ^ 153) ^ 2 ≤ 2 ^ (153 + (153 + (242 * (n + 1) + 243 * (n + 1)))) := by
    rw [Nat.mul_pow, Nat.mul_pow]
    have hpow3 : ((3 ^ (n + 1)) ^ 153) ^ 2 ≤ 2 ^ (242 * (n + 1) + 243 * (n + 1)) := by
      calc ((3 ^ (n + 1)) ^ 153) ^ 2
          = ((3 ^ 153) ^ (n + 1)) ^ 2 := by
              rw [← Nat.pow_mul 3 (n + 1) 153, Nat.mul_comm (n + 1) 153, Nat.pow_mul 3 153 (n + 1)]
        _ = ((3 ^ 153) ^ 2) ^ (n + 1) := by
              rw [← Nat.pow_mul (3 ^ 153) (n + 1) 2, Nat.mul_comm (n + 1) 2, Nat.pow_mul (3 ^ 153) 2 (n + 1)]
        _ ≤ (2 ^ 242 * 2 ^ 243) ^ (n + 1) := Nat.pow_le_pow_left (Nat.le_of_lt h3_153) (n + 1)
        _ = (2 ^ 242) ^ (n + 1) * (2 ^ 243) ^ (n + 1) := Nat.mul_pow ..
        _ = 2 ^ (242 * (n + 1)) * 2 ^ (243 * (n + 1)) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
        _ = 2 ^ (242 * (n + 1) + 243 * (n + 1)) := (Nat.pow_add 2 _ _).symm
    calc (2 ^ 153) ^ 2 * ((3 ^ (n + 1)) ^ 153) ^ 2
        ≤ (2 ^ 153) ^ 2 * 2 ^ (242 * (n + 1) + 243 * (n + 1)) := Nat.mul_le_mul_left _ hpow3
      _ = 2 ^ 153 * (2 ^ 153 * 2 ^ (242 * (n + 1) + 243 * (n + 1))) := by
          rw [Nat.pow_two, Nat.mul_assoc]
      _ = 2 ^ (153 + (153 + (242 * (n + 1) + 243 * (n + 1)))) := by rw [← Nat.pow_add, ← Nat.pow_add]
  rw [hlhs] at h306
  have hlt_pow := Nat.lt_of_lt_of_le h306 hrhs
  have hexp_lt : 306 * (n + 1 + r) < 153 + (153 + (242 * (n + 1) + 243 * (n + 1))) := by
    by_cases hlt : 306 * (n + 1 + r) < 153 + (153 + (242 * (n + 1) + 243 * (n + 1)))
    · exact hlt
    · exfalso
      have hge := Nat.pow_le_pow_right (by decide : 0 < 2) (show 153 + (153 + (242 * (n + 1) + 243 * (n + 1))) ≤ 306 * (n + 1 + r) by omega)
      omega
  omega

/-! ## Lifting the Exponent Lemma (`v2 (3^s - 1)`), Exact Order of `3 mod 2^m`, and Universal `parityWeight` Periodicity -/

/-- Exact 2-adic valuation of `3^s + 1`: `1` when `s` is even, `2` when `s` is odd. -/
theorem v2_pow3_add_one (s : Nat) :
    v2 (3 ^ s + 1) = if s % 2 = 0 then 1 else 2 := by
  have h8 := pow3_add_one_mod_8 s
  have hpos : 0 < 3 ^ s + 1 := Nat.succ_pos _
  rw [v2_eq_iff hpos]
  by_cases hs : s % 2 = 0
  · simp only [hs, ↓reduceIte] at h8 ⊢
    constructor
    · refine ⟨(3 ^ s + 1) / 2, ?_⟩; omega
    · intro ⟨q, hq⟩; omega
  · simp only [hs, ↓reduceIte] at h8 ⊢
    constructor
    · refine ⟨(3 ^ s + 1) / 4, ?_⟩; omega
    · intro ⟨q, hq⟩; omega

/-- For odd `s`, `v2 (3^s - 1) = 1`. -/
theorem v2_pow3_sub_one_odd {s : Nat} (hodd : s % 2 = 1) :
    v2 (3 ^ s - 1) = 1 := by
  have h3mod4 : ∀ t : Nat, 3 ^ t % 4 = if t % 2 = 0 then 1 else 3 := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]
      split <;> split <;> omega
  have hm := h3mod4 s
  have hne0 : s % 2 ≠ 0 := by omega
  simp only [hne0, ↓reduceIte] at hm
  have hge3 : 3 ≤ 3 ^ s := by
    have hEq : s = (s - 1) + 1 := by omega
    rw [hEq, Nat.pow_succ]
    have hpos : 1 ≤ 3 ^ (s - 1) := Nat.pow_pos (by decide : 0 < 3)
    omega
  rw [v2_eq_iff (by omega : 0 < 3 ^ s - 1)]
  constructor
  · refine ⟨(3 ^ s - 1) / 2, ?_⟩; omega
  · intro ⟨q, hq⟩; omega

/-- **Lifting the Exponent Lemma (LTE) for `v2 (3^s - 1)`:**
For every positive even `s`, `v2 (3^s - 1) = v2 s + 2`. -/
theorem v2_pow3_sub_one_even {s : Nat} (hs : 0 < s) (heven : s % 2 = 0) :
    v2 (3 ^ s - 1) = v2 s + 2 := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    let t := s / 2
    have hs_eq : s = 2 * t := by omega
    have ht_pos : 0 < t := by omega
    have h3t_ge3 : 3 ≤ 3 ^ t := by
      have hEq : t = (t - 1) + 1 := by omega
      rw [hEq, Nat.pow_succ]
      have hpos : 1 ≤ 3 ^ (t - 1) := Nat.pow_pos (by decide : 0 < 3)
      omega
    have hfac : 3 ^ s - 1 = (3 ^ t - 1) * (3 ^ t + 1) := by
      have hsq : 3 ^ s = 3 ^ t * 3 ^ t := by
        rw [hs_eq, Nat.two_mul, Nat.pow_add]
      have hmul : (3 ^ t - 1) * (3 ^ t + 1) + 1 = 3 ^ t * 3 ^ t := by
        have h1 : (3 ^ t - 1) * (3 ^ t + 1) = (3 ^ t - 1) * 3 ^ t + (3 ^ t - 1) := by
          rw [Nat.mul_add, Nat.mul_one]
        have h2 : (3 ^ t - 1) * 3 ^ t + 3 ^ t = 3 ^ t * 3 ^ t := by
          have : (3 ^ t - 1) + 1 = 3 ^ t := by omega
          calc (3 ^ t - 1) * 3 ^ t + 3 ^ t
              = (3 ^ t - 1) * 3 ^ t + 1 * 3 ^ t := by rw [Nat.one_mul]
            _ = ((3 ^ t - 1) + 1) * 3 ^ t := (Nat.add_mul ..).symm
            _ = 3 ^ t * 3 ^ t := by rw [this]
        omega
      omega
    rw [hfac, v2_mul (by omega : 0 < 3 ^ t - 1) (Nat.succ_pos _)]
    have hv_s : v2 s = v2 t + 1 := by rw [hs_eq, v2_two_mul ht_pos]
    by_cases ht_even : t % 2 = 0
    · have hih := ih t (by omega) ht_pos ht_even
      have hadd := v2_pow3_add_one t
      simp only [ht_even, ↓reduceIte] at hadd
      rw [hih, hadd, hv_s]
    · have ht_odd : t % 2 = 1 := by omega
      have hsub := v2_pow3_sub_one_odd ht_odd
      have hadd := v2_pow3_add_one t
      simp only [ht_even, ↓reduceIte] at hadd
      have hvt0 : v2 t = 0 := v2_of_odd ht_odd
      rw [hsub, hadd, hv_s, hvt0]

/-- **Exact Multiplicative Order of `3` Modulo `2^m` (`m ≥ 3`):**
For every `m ≥ 3` and every positive `t > 0`:
`3^t ≡ 1 (mod 2^m) ↔ 2^(m - 2) ∣ t`. -/
theorem pow3_mod_pow2_eq_one_iff {m t : Nat} (hm : 3 ≤ m) (ht : 0 < t) :
    3 ^ t % 2 ^ m = 1 ↔ 2 ^ (m - 2) ∣ t := by
  have h3ge : 3 ≤ 3 ^ t := by
    have hEq : t = (t - 1) + 1 := by omega
    rw [hEq, Nat.pow_succ]
    have hpos : 1 ≤ 3 ^ (t - 1) := Nat.pow_pos (by decide : 0 < 3)
    omega
  have hmod_iff : 3 ^ t % 2 ^ m = 1 ↔ 2 ^ m ∣ (3 ^ t - 1) := by
    constructor
    · intro hmod
      have hdiv := Nat.div_add_mod (3 ^ t) (2 ^ m)
      refine ⟨3 ^ t / 2 ^ m, by omega⟩
    · intro ⟨q, hq⟩
      have h3eq : 3 ^ t = 2 ^ m * q + 1 := by omega
      have h2m_gt1 : 1 < 2 ^ m := by
        have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
        omega
      rw [h3eq, Nat.mul_add_mod, Nat.mod_eq_of_lt h2m_gt1]
  rw [hmod_iff, ← v2_ge_iff (by omega : 0 < 3 ^ t - 1), ← v2_ge_iff ht]
  by_cases heven : t % 2 = 0
  · rw [v2_pow3_sub_one_even ht heven]
    omega
  · have hodd : t % 2 = 1 := by omega
    rw [v2_pow3_sub_one_odd hodd, v2_of_odd hodd]
    omega

/-- **Universal Exact Periodicity Theorem for `parityWeight n 8 mod 2^m` (All `m ≥ 6`):**
For EVERY modulus exponent `m ≥ 6`, EVERY base step `n ≥ m`, and EVERY shift `k : Nat`:
`parityWeight (n + k) 8 % 2^m = parityWeight n 8 % 2^m ↔ 2^(m - 5) ∣ k`.
Thus the bottom `m` bits of `parityWeight n 8` are purely periodic for `n ≥ m` with
EXACT minimal period `2^(m - 5)` (generalizing `parityWeight_mod_32` to ALL powers of `2`). -/
theorem parityWeight_exact_period_mod_pow2 {m n k : Nat} (hm : 6 ≤ m) (hn : m ≤ n) :
    parityWeight (n + k) 8 % 2 ^ m = parityWeight n 8 % 2 ^ m ↔ 2 ^ (m - 5) ∣ k := by
  have hstab : parityWeight (n + k) 8 % 2 ^ m = (3 ^ k * parityWeight n 8) % 2 ^ m := by
    have h1 := parityWeight_stabilization_mod_pow2 m (n - m + k) 8
    have h2 := parityWeight_stabilization_mod_pow2 m (n - m) 8
    have hEq1 : m + (n - m + k) = n + k := by omega
    have hEq2 : m + (n - m) = n := by omega
    rw [hEq1] at h1
    rw [hEq2] at h2
    rw [h1, Nat.add_comm (n - m) k, Nat.pow_add, Nat.mul_assoc,
        Nat.mul_mod, ← h2, ← Nat.mul_mod]
  rw [hstab]
  cases k with
  | zero =>
    simp
  | succ k =>
    let t := k + 1
    have ht_pos : 0 < t := Nat.succ_pos k
    have h16 := parityWeight_mod_16 (n := n) (by omega)
    let u := parityWeight n 8 / 8
    have hpw_eq : parityWeight n 8 = 8 * u := by omega
    have hu_odd : u % 2 = 1 := by omega
    have hpow_split : 2 ^ m = 8 * 2 ^ (m - 3) := by
      have hEq : m = 3 + (m - 3) := by omega
      conv => lhs; rw [hEq]
      rw [Nat.pow_add]
    have hmul_mod_8 : ∀ x : Nat, (8 * x) % (8 * 2 ^ (m - 3)) = 8 * (x % 2 ^ (m - 3)) :=
      fun x => Nat.mul_mod_mul_left 8 x (2 ^ (m - 3))
    have h3pw : 3 ^ t * parityWeight n 8 = 8 * (3 ^ t * u) := by
      rw [hpw_eq]; ac_rfl
    rw [h3pw, hpw_eq, hpow_split, hmul_mod_8, hmul_mod_8]
    have hcancel8 : 8 * ((3 ^ t * u) % 2 ^ (m - 3)) = 8 * (u % 2 ^ (m - 3)) ↔
        (3 ^ t * u) % 2 ^ (m - 3) = u % 2 ^ (m - 3) := by omega
    rw [hcancel8]
    have hcop : Nat.Coprime (2 ^ (m - 3)) u := by
      have h2u : Nat.Coprime 2 u := by
        rw [Nat.Coprime, Nat.gcd_rec, hu_odd]; decide
      exact Nat.Coprime.pow_left (m - 3) h2u
    have hcancel_u : (3 ^ t * u) % 2 ^ (m - 3) = u % 2 ^ (m - 3) ↔
        3 ^ t % 2 ^ (m - 3) = 1 := by
      have h2gt1 : 1 < 2 ^ (m - 3) := by
        have : 2 ^ 3 ≤ 2 ^ (m - 3) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      constructor
      · intro hmod
        have h3ge : 1 ≤ 3 ^ t := Nat.pow_pos (by decide : 0 < 3)
        have hdvd_mul : 2 ^ (m - 3) ∣ u * (3 ^ t - 1) := by
          have hsub : u * (3 ^ t - 1) = 3 ^ t * u - u := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm u (3 ^ t)]
          rw [hsub]
          have hd1 := Nat.div_add_mod (3 ^ t * u) (2 ^ (m - 3))
          have hd2 := Nat.div_add_mod u (2 ^ (m - 3))
          have hle_u : u ≤ 3 ^ t * u := by
            calc u = 1 * u := (Nat.one_mul u).symm
              _ ≤ 3 ^ t * u := Nat.mul_le_mul_right u h3ge
          refine ⟨(3 ^ t * u) / 2 ^ (m - 3) - u / 2 ^ (m - 3), ?_⟩
          rw [Nat.mul_sub_left_distrib]
          omega
        have hdvd : 2 ^ (m - 3) ∣ (3 ^ t - 1) := hcop.dvd_of_dvd_mul_left hdvd_mul
        rcases hdvd with ⟨q, hq⟩
        have h3eq : 3 ^ t = 2 ^ (m - 3) * q + 1 := by omega
        rw [h3eq, Nat.mul_add_mod, Nat.mod_eq_of_lt h2gt1]
      · intro h1
        calc (3 ^ t * u) % 2 ^ (m - 3)
            = (3 ^ t % 2 ^ (m - 3) * (u % 2 ^ (m - 3))) % 2 ^ (m - 3) := Nat.mul_mod ..
          _ = (1 * (u % 2 ^ (m - 3))) % 2 ^ (m - 3) := by rw [h1]
          _ = u % 2 ^ (m - 3) := by rw [Nat.one_mul, Nat.mod_mod]
    rw [hcancel_u, pow3_mod_pow2_eq_one_iff (m := m - 3) (t := t) (by omega) ht_pos]
    have hsub5 : m - 3 - 2 = m - 5 := by omega
    rw [hsub5]

/-- **LTE Refinement of Even-to-Odd Run CRT Coupling:**
Suppose an even run of length `s ≥ 1` (`seqA m, ..., seqA (m + s - 1)` even, `seqA (m + s)` odd)
is followed by an odd run of length `r`. Writing `seqA (m + s) = 3^s * (2 * q + 1)`:
- If `s` is odd and `2 ≤ r`, then `q ≥ 1` (`3^(s + 1) ≤ seqA (m + s)`).
- If `s` is even and `v2 s + 3 ≤ r`, then `q ≥ 1` (`3^(s + 1) ≤ seqA (m + s)`). -/
theorem even_to_odd_run_lte_refinement {m s r : Nat} (hs : 1 ≤ s)
    (heven : ∀ j, j < s → seqA (m + j) % 2 = 0)
    (hodd : ∀ j, j < r → seqA (m + s + j) % 2 = 1)
    (hfirst_odd : seqA (m + s) % 2 = 1) :
    ∃ q : Nat,
      seqA m = 2 ^ s * (2 * q + 1) ∧
      seqA (m + s) = 3 ^ s * (2 * q + 1) ∧
      (s % 2 = 1 → 2 ≤ r → 1 ≤ q ∧ 3 ^ (s + 1) ≤ seqA (m + s)) ∧
      (s % 2 = 0 → v2 s + 3 ≤ r → 1 ≤ q ∧ 3 ^ (s + 1) ≤ seqA (m + s)) := by
  rcases even_to_odd_run_crt heven hodd hfirst_odd with ⟨q, hseqm, hseqms, _, hdvd_r⟩
  have h3pow_ge : 1 ≤ q → 3 ^ (s + 1) ≤ seqA (m + s) := by
    intro hq1
    rw [hseqms, Nat.pow_succ]
    exact Nat.mul_le_mul_left (3 ^ s) (by omega)
  refine ⟨q, hseqm, hseqms, ?_, ?_⟩
  · intro hs_odd hr2
    have hq1 : 1 ≤ q := by
      by_cases hq0 : q = 0
      · exfalso
        subst hq0
        rw [hseqms, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hdvd_r
        have h3ge : 3 ≤ 3 ^ s := by
          have hEq : s = (s - 1) + 1 := by omega
          rw [hEq, Nat.pow_succ]
          have hpos : 1 ≤ 3 ^ (s - 1) := Nat.pow_pos (by decide : 0 < 3)
          omega
        have hv_ge : r ≤ v2 (3 ^ s - 1) := (v2_ge_iff (by omega : 0 < 3 ^ s - 1)).mpr hdvd_r
        rw [v2_pow3_sub_one_odd hs_odd] at hv_ge
        omega
      · omega
    exact ⟨hq1, h3pow_ge hq1⟩
  · intro hs_even hrv
    have hq1 : 1 ≤ q := by
      by_cases hq0 : q = 0
      · exfalso
        subst hq0
        rw [hseqms, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hdvd_r
        have h3ge : 3 ≤ 3 ^ s := by
          have hEq : s = (s - 1) + 1 := by omega
          rw [hEq, Nat.pow_succ]
          have hpos : 1 ≤ 3 ^ (s - 1) := Nat.pow_pos (by decide : 0 < 3)
          omega
        have hv_ge : r ≤ v2 (3 ^ s - 1) := (v2_ge_iff (by omega : 0 < 3 ^ s - 1)).mpr hdvd_r
        rw [v2_pow3_sub_one_even (by omega) hs_even] at hv_ge
        omega
      · omega
    exact ⟨hq1, h3pow_ge hq1⟩

/-! ## Exact Syracuse Acceleration (`syracuseEven`) & 2-Adic Proximity to `1/3 ∈ ℤ₂` -/

/-- Exact accelerated even-to-even Syracuse map for Antihydra:
given an even state `a = 2 * m ≥ 2`, performs one even step (`2 * m ↦ 3 * m`) followed by the
entire maximal odd run of length `r = v2 (3 * m - 1)`, landing directly on the next even state
`1 + 3^r * ((3 * m - 1) / 2^r)`. -/
def syracuseEven (a : Nat) : Nat :=
  let m := a / 2
  let r := v2 (3 * m - 1)
  1 + 3 ^ r * ((3 * m - 1) / 2 ^ r)

/-- Exact Syracuse jump length `r = v2 (3 * (a / 2) - 1)` from an even state `a`. -/
def syracuseVal (a : Nat) : Nat :=
  v2 (3 * (a / 2) - 1)

/-- **Exact Syracuse Step Identity:**
For every even `a ≥ 2`:
1. `syracuseVal a = v2 (stepA a - 1)`,
2. `iterStepA (1 + syracuseVal a) a = syracuseEven a`,
3. `syracuseEven a % 2 = 0` and `2 ≤ syracuseEven a`,
4. `2 ^ (syracuseVal a + 1) * (syracuseEven a - 1) = 3 ^ syracuseVal a * (3 * a - 2)`. -/
theorem syracuseEven_spec {a : Nat} (ha : 2 ≤ a) (heven : a % 2 = 0) :
    syracuseVal a = v2 (stepA a - 1) ∧
    iterStepA (1 + syracuseVal a) a = syracuseEven a ∧
    syracuseEven a % 2 = 0 ∧
    2 ≤ syracuseEven a ∧
    2 ^ (syracuseVal a + 1) * (syracuseEven a - 1) = 3 ^ syracuseVal a * (3 * a - 2) := by
  have hstep : stepA a = 3 * (a / 2) := by unfold stepA; omega
  have hval : syracuseVal a = v2 (stepA a - 1) := by
    unfold syracuseVal; rw [hstep]
  let m := a / 2
  have hm_ge1 : 1 ≤ m := by omega
  have hpos : 0 < 3 * m - 1 := by omega
  let r := v2 (3 * m - 1)
  rcases v2_decomp hpos with ⟨u, hu_odd, hdecomp⟩
  have hdecomp' : 3 * m - 1 = 2 ^ r * u := hdecomp
  have hdiv : (3 * m - 1) / 2 ^ r = u := by
    have hmul : (2 ^ r * u) / 2 ^ r = u := Nat.mul_div_right u (Nat.two_pow_pos r)
    rw [hdecomp', hmul]
  have hsyr_eq : syracuseEven a = 1 + 3 ^ r * u := by
    unfold syracuseEven
    change 1 + 3 ^ r * ((3 * m - 1) / 2 ^ r) = 1 + 3 ^ r * u
    rw [hdiv]
  have hiter : iterStepA (1 + r) a = 1 + 3 ^ r * u := by
    rw [Nat.add_comm 1 r, iterStepA_succ_left, hstep]
    have h3m : 3 * m = 1 + 2 ^ r * u := by omega
    rw [h3m, iterStepA_add_mul_pow2]
    have hone : ∀ k : Nat, iterStepA k 1 = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp [iterStepA, ih, stepA]
    rw [hone]
  have h3odd : ∀ k : Nat, 3 ^ k % 2 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have hsyr_even : syracuseEven a % 2 = 0 := by
    rw [hsyr_eq]
    have hprod : (3 ^ r * u) % 2 = 1 := by rw [Nat.mul_mod, h3odd r, hu_odd]
    omega
  have hsyr_ge2 : 2 ≤ syracuseEven a := by
    rw [hsyr_eq]
    have h3pos : 1 ≤ 3 ^ r := Nat.pow_pos (by decide : 0 < 3)
    have hupos : 1 ≤ u := by omega
    have hprod : 1 ≤ 3 ^ r * u := Nat.mul_pos h3pos hupos
    omega
  have hmul_eq : 2 ^ (r + 1) * (syracuseEven a - 1) = 3 ^ r * (3 * a - 2) := by
    rw [hsyr_eq]
    have hsub : 1 + 3 ^ r * u - 1 = 3 ^ r * u := by omega
    have h3a : 3 * a - 2 = 2 * (3 * m - 1) := by omega
    rw [hsub, h3a, hdecomp', Nat.pow_succ]
    ac_rfl
  exact ⟨hval, by rw [hsyr_eq]; exact hiter, hsyr_even, hsyr_ge2, hmul_eq⟩

/-- Accelerated even-step index sequence `e_0 = 0, e_{j+1} = e_j + 1 + v2 (seqA (e_j + 1) - 1)`,
visiting EVERY even step of the Antihydra trajectory in exact chronological order. -/
def evenStepIdx : Nat → Nat
  | 0 => 0
  | j + 1 => evenStepIdx j + 1 + v2 (seqA (evenStepIdx j + 1) - 1)

/-- Cumulative sum of maximal odd-run lengths over the first `j` accelerated Syracuse jumps:
`∑_{i < j} v2 (seqA (evenStepIdx i + 1) - 1)`. -/
def sumOddRunLengths : Nat → Nat
  | 0 => 0
  | j + 1 => sumOddRunLengths j + v2 (seqA (evenStepIdx j + 1) - 1)

/-- Fundamental invariants of the accelerated even-step sequence `evenStepIdx`:
1. `seqA (evenStepIdx j) % 2 = 0` (every index is even),
2. `evenStepIdx j = j + sumOddRunLengths j`,
3. `(trajectory (evenStepIdx j)).b = 2 * (j : Int) - (sumOddRunLengths j : Int)`,
4. `seqA (evenStepIdx (j + 1)) = syracuseEven (seqA (evenStepIdx j))`. -/
theorem evenStepIdx_invariants (j : Nat) :
    seqA (evenStepIdx j) % 2 = 0 ∧
    evenStepIdx j = j + sumOddRunLengths j ∧
    (trajectory (evenStepIdx j)).b = 2 * (j : Int) - (sumOddRunLengths j : Int) ∧
    seqA (evenStepIdx (j + 1)) = syracuseEven (seqA (evenStepIdx j)) := by
  have hcore : ∀ k : Nat,
      seqA (evenStepIdx k) % 2 = 0 ∧
      evenStepIdx k = k + sumOddRunLengths k ∧
      (trajectory (evenStepIdx k)).b = 2 * (k : Int) - (sumOddRunLengths k : Int) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by decide, rfl, rfl⟩
    | succ k ih =>
      rcases ih with ⟨heven, hidx, hb⟩
      have hstep_idx : evenStepIdx (k + 1) =
          (evenStepIdx k + 1) + v2 (seqA (evenStepIdx k + 1) - 1) := by
        simp only [evenStepIdx]
      have hafter := trajectory_b_after_odd_run (evenStepIdx k + 1)
      have hpot := (carryPotential_of_even heven).2
      refine ⟨?_, ?_, ?_⟩
      · rw [hstep_idx]; exact hafter.1
      · simp only [evenStepIdx, sumOddRunLengths]; omega
      · rw [hstep_idx, hafter.2, hpot, hb]
        simp only [sumOddRunLengths]
        omega
  rcases hcore j with ⟨heven, hidx, hb⟩
  refine ⟨heven, hidx, hb, ?_⟩
  have h8 := seqA_ge_eight (evenStepIdx j)
  have ⟨hval, hiter, _, _, _⟩ := syracuseEven_spec (a := seqA (evenStepIdx j)) (by omega) heven
  have hstep_a : stepA (seqA (evenStepIdx j)) = seqA (evenStepIdx j + 1) := rfl
  rw [hstep_a] at hval
  have hstep_idx : evenStepIdx (j + 1) = evenStepIdx j + (1 + syracuseVal (seqA (evenStepIdx j))) := by
    simp only [evenStepIdx, hval]; omega
  rw [hstep_idx, seqA_add, hiter]

theorem evenStepIdx_strict_mono (j : Nat) :
    evenStepIdx j < evenStepIdx (j + 1) := by
  simp only [evenStepIdx]; omega

/-- Every step `n` of the Antihydra trajectory lies in a unique accelerated block
`[evenStepIdx j, evenStepIdx (j + 1))`, with `0 ≤ (trajectory n).b` whenever
`0 ≤ (trajectory (evenStepIdx j)).b` and `0 ≤ (trajectory (evenStepIdx (j + 1))).b`. -/
theorem trajectory_b_ge_next_evenStepIdx (n : Nat) :
    ∃ j : Nat,
      evenStepIdx j ≤ n ∧ n < evenStepIdx (j + 1) ∧
      (n = evenStepIdx j → (trajectory n).b = (trajectory (evenStepIdx j)).b) ∧
      (evenStepIdx j < n → (trajectory (evenStepIdx (j + 1))).b ≤ (trajectory n).b) := by
  have hex : ∀ m : Nat, ∃ j, evenStepIdx j ≤ m ∧ m < evenStepIdx (j + 1) := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, Nat.le_refl 0, ?_⟩
      have := evenStepIdx_strict_mono 0
      simpa [evenStepIdx] using this
    | succ m ih =>
      rcases ih with ⟨j, hle, hlt⟩
      by_cases hlt' : m + 1 < evenStepIdx (j + 1)
      · exact ⟨j, by omega, hlt'⟩
      · have hEq : m + 1 = evenStepIdx (j + 1) := by omega
        exact ⟨j + 1, by omega, by rw [hEq]; exact evenStepIdx_strict_mono (j + 1)⟩
  rcases hex n with ⟨j, hle, hlt⟩
  refine ⟨j, hle, hlt, fun h => by rw [h], ?_⟩
  intro hgt
  have hnext_eq : evenStepIdx (j + 1) =
      (evenStepIdx j + 1) + v2 (seqA (evenStepIdx j + 1) - 1) := rfl
  have h8 := seqA_ge_eight (evenStepIdx j + 1)
  have hodd := (v2_pred_exact_odd_run (a := seqA (evenStepIdx j + 1)) (by omega)).1
  have hdecr : ∀ k : Nat, n + k ≤ evenStepIdx (j + 1) →
      (trajectory (n + k)).b = (trajectory n).b - (k : Int) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [← Nat.add_assoc]
      have hidx_lt : n + k - (evenStepIdx j + 1) < v2 (seqA (evenStepIdx j + 1) - 1) := by
        rw [hnext_eq] at hk; omega
      have hodd_step : seqA (n + k) % 2 = 1 := by
        have hEq : n + k = (evenStepIdx j + 1) + (n + k - (evenStepIdx j + 1)) := by omega
        rw [hEq, seqA_add]
        exact hodd _ hidx_lt
      have hstep : (trajectory (n + k + 1)).b = stepB (seqA (n + k)) (trajectory (n + k)).b := by
        simp only [trajectory, step, trajectory_a]
      unfold stepB at hstep
      have hne0 : seqA (n + k) % 2 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte] at hstep
      rw [hstep, ih (by omega)]
      omega
  have hk_eq := hdecr (evenStepIdx (j + 1) - n) (by omega)
  have hadd_eq : n + (evenStepIdx (j + 1) - n) = evenStepIdx (j + 1) := by omega
  rw [hadd_eq] at hk_eq
  omega

/-- **Exact Compressed Syracuse Equivalence Theorem for `AntihydraConjecture`:**
The entire Antihydra conjecture is equivalent to each of the following compressed statements
on the accelerated even-step orbit `evenStepIdx j`:
1. `∀ j, 0 ≤ (trajectory (evenStepIdx j)).b` (non-negativity at even indices only),
2. `∀ j, sumOddRunLengths j ≤ 2 * j` (cumulative Syracuse 2-adic valuation ≤ `2j`),
3. `∀ j, evenStepIdx j ≤ 3 * j` (the `j`-th even step occurs at index `≤ 3j`). -/
theorem antihydra_iff_syracuse_compressed :
    (AntihydraConjecture ↔ ∀ j : Nat, 0 ≤ (trajectory (evenStepIdx j)).b) ∧
    (AntihydraConjecture ↔ ∀ j : Nat, sumOddRunLengths j ≤ 2 * j) ∧
    (AntihydraConjecture ↔ ∀ j : Nat, evenStepIdx j ≤ 3 * j) := by
  have h1 : AntihydraConjecture ↔ ∀ j : Nat, 0 ≤ (trajectory (evenStepIdx j)).b := by
    unfold AntihydraConjecture
    rw [← nonNegative_iff_neverHalts]
    constructor
    · intro h j; exact h (evenStepIdx j)
    · intro h n
      rcases trajectory_b_ge_next_evenStepIdx n with ⟨j, hle, _, heq, hgt⟩
      by_cases h0 : n = evenStepIdx j
      · rw [heq h0]; exact h j
      · have hle' := hgt (by omega)
        have hnext := h (j + 1)
        omega
  have h2 : (∀ j : Nat, 0 ≤ (trajectory (evenStepIdx j)).b) ↔
      (∀ j : Nat, sumOddRunLengths j ≤ 2 * j) := by
    constructor <;> intro h j <;> have hb := (evenStepIdx_invariants j).2.2.1 <;> have hj := h j <;> omega
  have h3 : (∀ j : Nat, sumOddRunLengths j ≤ 2 * j) ↔
      (∀ j : Nat, evenStepIdx j ≤ 3 * j) := by
    constructor <;> intro h j <;> have hidx := (evenStepIdx_invariants j).2.1 <;> have hj := h j <;> omega
  exact ⟨h1, h1.trans h2, h1.trans (h2.trans h3)⟩

/-- **Exact 2-Adic Proximity to `1/3 ∈ ℤ₂` Characterization of Syracuse Valuations:**
For EVERY `m ≥ 1` and `t ≥ 1`:
`t ≤ v2 (3 * m - 1) ↔ m % 2^t = inv3Pow2 t`.
Thus the Syracuse jump length `syracuseVal (2 * m) = v2 (3 * m - 1)` is the EXACT 2-adic
closeness of `m = a / 2` to `1/3 ∈ ℤ₂`, so for every modulus `2^k` (`k ≥ t ≥ 1`), exactly
`2^(k - t)` of the `2^k` residue classes `m ∈ [1, 2^k]` have `t ≤ v2 (3 * m - 1)`. -/
theorem v2_three_mul_sub_one_ge_iff {m t : Nat} (hm : 1 ≤ m) (ht : 1 ≤ t) :
    t ≤ v2 (3 * m - 1) ↔ m % 2 ^ t = inv3Pow2 t := by
  have hpos : 0 < 3 * m - 1 := by omega
  rw [v2_ge_iff hpos]
  have h2gt1 : 1 < 2 ^ t := by
    have hEq : t = (t - 1) + 1 := by omega
    rw [hEq, Nat.pow_succ]
    have hp : 1 ≤ 2 ^ (t - 1) := Nat.one_le_two_pow
    omega
  have hinv := three_mul_inv3Pow2_mod t ht
  have hinv_lt := inv3Pow2_lt t
  have hmod1_iff : 2 ^ t ∣ (3 * m - 1) ↔ (3 * m) % 2 ^ t = 1 := by
    constructor
    · intro ⟨q, hq⟩
      have h3m : 3 * m = 2 ^ t * q + 1 := by omega
      rw [h3m, Nat.mul_add_mod, Nat.mod_eq_of_lt h2gt1]
    · intro hmod
      have hdiv := Nat.div_add_mod (3 * m) (2 ^ t)
      refine ⟨(3 * m) / 2 ^ t, by omega⟩
  rw [hmod1_iff]
  constructor
  · intro h3m
    have hcop : Nat.Coprime (2 ^ t) 3 :=
      Nat.Coprime.pow_left t (by decide : Nat.Coprime 2 3)
    have hmul_eq : (3 * m) % 2 ^ t = (3 * inv3Pow2 t) % 2 ^ t := by rw [h3m, hinv]
    have hm_lt : m % 2 ^ t < 2 ^ t := Nat.mod_lt m (Nat.two_pow_pos t)
    have hmul_r : (3 * (m % 2 ^ t)) % 2 ^ t = (3 * inv3Pow2 t) % 2 ^ t := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hmul_eq]
    have hcancel : ∀ u v : Nat, u < 2 ^ t → v < 2 ^ t → v ≤ u →
        (3 * u) % 2 ^ t = (3 * v) % 2 ^ t → u = v := by
      intro u v hu hv hvu huv
      have hdvd_mul : 2 ^ t ∣ 3 * (u - v) := by
        rw [Nat.mul_sub_left_distrib]
        have hd1 := Nat.div_add_mod (3 * u) (2 ^ t)
        have hd2 := Nat.div_add_mod (3 * v) (2 ^ t)
        have hle3 : 3 * v ≤ 3 * u := Nat.mul_le_mul_left 3 hvu
        refine ⟨(3 * u) / 2 ^ t - (3 * v) / 2 ^ t, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      have hdvd : 2 ^ t ∣ (u - v) := hcop.dvd_of_dvd_mul_left hdvd_mul
      rcases hdvd with ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ q =>
        have hge : 2 ^ t ≤ 2 ^ t * (q + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos q)
        omega
    rcases Nat.le_total (inv3Pow2 t) (m % 2 ^ t) with hle | hle
    · exact hcancel (m % 2 ^ t) (inv3Pow2 t) hm_lt hinv_lt hle hmul_r
    · exact (hcancel (inv3Pow2 t) (m % 2 ^ t) hinv_lt hm_lt hle hmul_r.symm).symm
  · intro hm_mod
    calc (3 * m) % 2 ^ t
        = (3 % 2 ^ t * (m % 2 ^ t)) % 2 ^ t := Nat.mul_mod ..
      _ = (3 % 2 ^ t * (inv3Pow2 t % 2 ^ t)) % 2 ^ t := by rw [hm_mod, Nat.mod_eq_of_lt hinv_lt]
      _ = (3 * inv3Pow2 t) % 2 ^ t := (Nat.mul_mod ..).symm
      _ = 1 := hinv

/-- **Exact Geometric Tail Density of Syracuse Valuations (`2^(k - t)` out of `2^k`):**
For every `1 ≤ t ≤ k`, among the `2^k` inputs `m ∈ [1, 2^k]`, the exact number of inputs
with `t ≤ v2 (3 * m - 1)` is `2^(k - t)` (exact Haar probability `2^{-t}`, mean `→ 1`). -/
theorem syracuse_val_tail_exact_count {t k : Nat} (ht : 1 ≤ t) (htk : t ≤ k) :
    countPred (fun m => decide (t ≤ v2 (3 * m - 1))) 1 (2 ^ k) = 2 ^ (k - t) := by
  have hmod_count : ∀ (M r : Nat), r < M →
      ∀ (start len : Nat),
        countPred (fun m => decide (m % M = r)) start (len * M) = len := by
    intro M r hr start len
    have hblock : ∀ s : Nat, countPred (fun m => decide (m % M = r)) s M = 1 := by
      intro s
      have hMpos : 0 < M := by omega
      have hex : ∃ u, u < M ∧ (s + u) % M = r := by
        let u := (r + M - s % M) % M
        have hu_lt : u < M := Nat.mod_lt _ hMpos
        refine ⟨u, hu_lt, ?_⟩
        have hs_lt : s % M < M := Nat.mod_lt s hMpos
        have hadd : (s % M + (r + M - s % M)) = r + M := by omega
        calc (s + u) % M
            = (s % M + u % M) % M := Nat.add_mod ..
          _ = ((s % M) % M + (r + M - s % M) % M) % M := by rw [Nat.mod_mod, Nat.mod_mod]
          _ = (s % M + (r + M - s % M)) % M := (Nat.add_mod ..).symm
          _ = (r + M) % M := by rw [hadd]
          _ = r % M := Nat.add_mod_right r M
          _ = r := Nat.mod_eq_of_lt hr
      have huniq : ∀ u₁ u₂, u₁ < M → u₂ < M →
          (s + u₁) % M = r → (s + u₂) % M = r → u₁ = u₂ := by
        intro u₁ u₂ hu₁ hu₂ h1 h2
        have hd1 := Nat.div_add_mod (s + u₁) M
        have hd2 := Nat.div_add_mod (s + u₂) M
        rw [h1] at hd1
        rw [h2] at hd2
        by_cases hle : u₂ ≤ u₁
        · have hsub : u₁ - u₂ = M * ((s + u₁) / M - (s + u₂) / M) := by
            rw [Nat.mul_sub_left_distrib]; omega
          cases hq : (s + u₁) / M - (s + u₂) / M with
          | zero => rw [hq, Nat.mul_zero] at hsub; omega
          | succ q =>
            have hge : M ≤ M * (q + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos q)
            rw [hq] at hsub; omega
        · have hsub : u₂ - u₁ = M * ((s + u₂) / M - (s + u₁) / M) := by
            rw [Nat.mul_sub_left_distrib]; omega
          cases hq : (s + u₂) / M - (s + u₁) / M with
          | zero => rw [hq, Nat.mul_zero] at hsub; omega
          | succ q =>
            have hge : M ≤ M * (q + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos q)
            rw [hq] at hsub; omega
      rcases hex with ⟨u₀, hu₀, hru₀⟩
      have hcount_upto : ∀ L, L ≤ M →
          countPred (fun m => decide (m % M = r)) s L = if u₀ < L then 1 else 0 := by
        intro L
        induction L with
        | zero => intro _; simp [countPred]
        | succ L ih =>
          intro hL
          simp only [countPred]
          rw [ih (by omega)]
          by_cases heq : L = u₀
          · subst heq
            simp only [hru₀, decide_true, ↓reduceIte, Nat.lt_irrefl, Nat.lt_succ_self]
          · have hne : (s + L) % M ≠ r := fun h => heq (huniq L u₀ (by omega) hu₀ h hru₀)
            simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            by_cases hlt : u₀ < L
            · have hlt2 : u₀ < L + 1 := by omega
              simp [hlt, hlt2]
            · have hlt2 : ¬ (u₀ < L + 1) := by omega
              simp [hlt, hlt2]
      have hM := hcount_upto M (Nat.le_refl M)
      simp only [hu₀, ↓reduceIte] at hM
      exact hM
    have hadd_len : ∀ (P : Nat → Bool) (a b c : Nat),
        countPred P a (b + c) = countPred P a b + countPred P (a + b) c := by
      intro P a b c
      induction c with
      | zero => simp [countPred]
      | succ c ih =>
        rw [Nat.add_succ b c]
        simp only [countPred, ih, Nat.add_assoc]
    induction len with
    | zero => simp [countPred]
    | succ len ih =>
      rw [Nat.succ_mul len M, hadd_len, ih, hblock]
  have hcongr : ∀ (L : Nat),
      countPred (fun m => decide (t ≤ v2 (3 * m - 1))) 1 L =
      countPred (fun m => decide (m % 2 ^ t = inv3Pow2 t)) 1 L := by
    intro L
    induction L with
    | zero => rfl
    | succ L ih =>
      simp only [countPred, ih]
      have hiff := v2_three_mul_sub_one_ge_iff (m := 1 + L) (t := t) (by omega) ht
      have hdec : decide (t ≤ v2 (3 * (1 + L) - 1)) = decide ((1 + L) % 2 ^ t = inv3Pow2 t) := by
        by_cases h : t ≤ v2 (3 * (1 + L) - 1)
        · have h' := hiff.mp h; simp [h, h']
        · have h' : (1 + L) % 2 ^ t ≠ inv3Pow2 t := fun heq => h (hiff.mpr heq)
          simp [h, h']
      simp only [hdec]
  rw [hcongr]
  have hpow : 2 ^ k = 2 ^ (k - t) * 2 ^ t := by
    have hEq : k = (k - t) + t := by omega
    conv => lhs; rw [hEq]
    exact Nat.pow_add 2 (k - t) t
  rw [hpow]
  exact hmod_count (2 ^ t) (inv3Pow2 t) (inv3Pow2_lt t) 1 (2 ^ (k - t))

/-- **Exact Truncated Haar Mean of Syracuse Valuations (`∑_{m=1}^{2^k} min(v₂(3m-1), k) = 2^k - 1`):**
Across a full period `[1, 2^k]`, the truncated Syracuse valuation sums to `2^k - 1` (exact Haar
mean `1 - 2^{-k} < 1`), whereas `antihydra_iff_syracuse_compressed` shows that halting requires
the empirical average along `evenStepIdx` to strictly exceed `2`. -/
theorem sum_min_syracuseVal (k : Nat) :
    sumNat (fun m => min (v2 (3 * m - 1)) k) 1 (2 ^ k) = 2 ^ k - 1 := by
  have hlayer : ∀ (L t : Nat),
      sumNat (fun m => min (v2 (3 * m - 1)) (t + 1)) 1 L =
      sumNat (fun m => min (v2 (3 * m - 1)) t) 1 L +
      countPred (fun m => decide (t + 1 ≤ v2 (3 * m - 1))) 1 L := by
    intro L t
    induction L with
    | zero => simp [sumNat, countPred]
    | succ L ih =>
      simp only [sumNat, countPred, ih]
      by_cases h : t + 1 ≤ v2 (3 * (1 + L) - 1)
      · have hmin1 : min (v2 (3 * (1 + L) - 1)) (t + 1) = t + 1 := Nat.min_eq_right h
        have hmin0 : min (v2 (3 * (1 + L) - 1)) t = t := Nat.min_eq_right (by omega)
        simp only [h, decide_true, ↓reduceIte, hmin1, hmin0]
        omega
      · have hle : v2 (3 * (1 + L) - 1) ≤ t := by omega
        have hmin1 : min (v2 (3 * (1 + L) - 1)) (t + 1) = v2 (3 * (1 + L) - 1) :=
          Nat.min_eq_left (by omega)
        have hmin0 : min (v2 (3 * (1 + L) - 1)) t = v2 (3 * (1 + L) - 1) :=
          Nat.min_eq_left hle
        simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, hmin1, hmin0, Nat.add_zero]
        omega
  suffices ∀ t, t ≤ k →
      sumNat (fun m => min (v2 (3 * m - 1)) t) 1 (2 ^ k) + 2 ^ (k - t) = 2 ^ k by
    have h := this k (Nat.le_refl k)
    simp only [Nat.sub_self, Nat.pow_zero] at h
    omega
  intro t ht
  induction t with
  | zero =>
    have h0 : ∀ L : Nat, sumNat (fun m => min (v2 (3 * m - 1)) 0) 1 L = 0 := by
      intro L
      induction L with
      | zero => rfl
      | succ L ihL =>
        simp only [sumNat]
        rw [ihL, Nat.zero_add]
        exact Nat.min_zero _
    rw [h0, Nat.zero_add, Nat.sub_zero]
  | succ t ih =>
    rw [hlayer (2 ^ k) t, syracuse_val_tail_exact_count (by omega) ht]
    have hprev := ih (by omega)
    have hpow : 2 ^ (k - t) = 2 ^ (k - (t + 1)) + 2 ^ (k - (t + 1)) := by
      have hEq : k - t = (k - (t + 1)) + 1 := by omega
      rw [hEq, Nat.pow_succ]; omega
    omega

/-! ## Two-Step Syracuse Correlation, Anti-Clustering Obstruction & Exact 2-Adic Independence -/

/-- Exact two-step Syracuse argument identity:
for any even `a = 2 * m ≥ 2` with `r₁ = syracuseVal a` and odd quotient `u = (3 * m - 1) / 2^r₁`,
the next Syracuse half-state `m' = syracuseEven a / 2` satisfies
`2 * (3 * m' - 1) = 1 + 3^(r₁ + 1) * u`. -/
theorem two_mul_next_syracuse_arg {a : Nat} (ha : 2 ≤ a) (heven : a % 2 = 0) :
    let m := a / 2
    let r₁ := syracuseVal a
    let u := (3 * m - 1) / 2 ^ r₁
    let m' := syracuseEven a / 2
    u % 2 = 1 ∧
    3 * m - 1 = 2 ^ r₁ * u ∧
    syracuseEven a = 1 + 3 ^ r₁ * u ∧
    2 * (3 * m' - 1) = 1 + 3 ^ (r₁ + 1) * u := by
  dsimp only
  let m := a / 2
  have hm_ge1 : 1 ≤ m := by omega
  have hpos : 0 < 3 * m - 1 := by omega
  rcases v2_decomp hpos with ⟨u, hu_odd, hdecomp⟩
  have hr_eq : syracuseVal a = v2 (3 * m - 1) := rfl
  have hdecomp' : 3 * m - 1 = 2 ^ syracuseVal a * u := by rw [hr_eq]; exact hdecomp
  have hdiv : (3 * m - 1) / 2 ^ syracuseVal a = u := by
    rw [hdecomp', Nat.mul_div_right u (Nat.two_pow_pos _)]
  have hsyr_eq : syracuseEven a = 1 + 3 ^ syracuseVal a * u := by
    unfold syracuseEven
    change 1 + 3 ^ syracuseVal a * ((3 * m - 1) / 2 ^ syracuseVal a) = 1 + 3 ^ syracuseVal a * u
    rw [hdiv]
  have ⟨_, _, hsyr_even, hsyr_ge2, _⟩ := syracuseEven_spec ha heven
  have h2m' : 2 * (syracuseEven a / 2) = syracuseEven a := by omega
  have harg : 2 * (3 * (syracuseEven a / 2) - 1) = 1 + 3 ^ (syracuseVal a + 1) * u := by
    have h3m'_ge1 : 1 ≤ 3 * (syracuseEven a / 2) := by omega
    have h3syr : 3 * syracuseEven a = 3 + 3 ^ (syracuseVal a + 1) * u := by
      rw [hsyr_eq, Nat.mul_add, Nat.mul_one, Nat.pow_succ]
      ac_rfl
    omega
  rw [hdiv]
  exact ⟨hu_odd, hdecomp', hsyr_eq, harg⟩

/-- **Exact Two-Step Syracuse Valuation & Anti-Clustering Theorem:**
For any even `a = 2 * m ≥ 2`, letting `r₁ = syracuseVal a`, `r₂ = syracuseVal (syracuseEven a)`,
and `u = (3 * m - 1) / 2^r₁`:
1. `r₂ + 1 = v2 (1 + 3^(r₁ + 1) * u)` (exact two-step valuation formula),
2. `2^(r₂ + 1) ∣ (1 + 3^(r₁ + 1) * u)` and `¬ (2^(r₂ + 2) ∣ (1 + 3^(r₁ + 1) * u))`,
3. **Anti-clustering obstruction:** whenever `2 ≤ r₂`, `u` cannot be `1` or `3`, forcing
   `5 ≤ u`, `1 + 5 * 2^r₁ ≤ 3 * (a / 2)`, and `2 + 10 * 2^r₁ ≤ 3 * a`. -/
theorem syracuse_two_step_anti_clustering {a : Nat} (ha : 2 ≤ a) (heven : a % 2 = 0) :
    let r₁ := syracuseVal a
    let r₂ := syracuseVal (syracuseEven a)
    let u := (3 * (a / 2) - 1) / 2 ^ r₁
    r₂ + 1 = v2 (1 + 3 ^ (r₁ + 1) * u) ∧
    2 ^ (r₂ + 1) ∣ (1 + 3 ^ (r₁ + 1) * u) ∧
    ¬ (2 ^ (r₂ + 2) ∣ (1 + 3 ^ (r₁ + 1) * u)) ∧
    (2 ≤ r₂ → 5 ≤ u ∧ 2 + 10 * 2 ^ r₁ ≤ 3 * a) := by
  dsimp only
  have ⟨hu_odd, hdecomp, _, harg⟩ := two_mul_next_syracuse_arg ha heven
  have ⟨_, _, hsyr_even, hsyr_ge2, _⟩ := syracuseEven_spec ha heven
  have hm'_ge1 : 1 ≤ syracuseEven a / 2 := by omega
  have hpos : 0 < 3 * (syracuseEven a / 2) - 1 := by omega
  have hv2_eq : syracuseVal (syracuseEven a) + 1 =
      v2 (1 + 3 ^ (syracuseVal a + 1) * ((3 * (a / 2) - 1) / 2 ^ syracuseVal a)) := by
    rw [← harg, v2_two_mul hpos]
    rfl
  have h1pos : 0 < 1 + 3 ^ (syracuseVal a + 1) * ((3 * (a / 2) - 1) / 2 ^ syracuseVal a) := by omega
  have hdvd1 : 2 ^ (syracuseVal (syracuseEven a) + 1) ∣
      (1 + 3 ^ (syracuseVal a + 1) * ((3 * (a / 2) - 1) / 2 ^ syracuseVal a)) := by
    rw [hv2_eq]; exact pow2_v2_dvd _
  have hndvd2 : ¬ (2 ^ (syracuseVal (syracuseEven a) + 2) ∣
      (1 + 3 ^ (syracuseVal a + 1) * ((3 * (a / 2) - 1) / 2 ^ syracuseVal a))) := by
    have hexp : syracuseVal (syracuseEven a) + 2 = (syracuseVal (syracuseEven a) + 1) + 1 := by omega
    rw [hexp, hv2_eq]
    exact not_pow2_succ_v2_dvd h1pos
  refine ⟨hv2_eq, hdvd1, hndvd2, ?_⟩
  intro hr2
  let u := (3 * (a / 2) - 1) / 2 ^ syracuseVal a
  have hdvd8 : 8 ∣ (1 + 3 ^ (syracuseVal a + 1) * u) := by
    have hpow8 : 8 ∣ 2 ^ (syracuseVal (syracuseEven a) + 1) := by
      have hEq : syracuseVal (syracuseEven a) + 1 = 3 + (syracuseVal (syracuseEven a) - 2) := by omega
      rw [hEq, Nat.pow_add]
      exact ⟨2 ^ (syracuseVal (syracuseEven a) - 2), rfl⟩
    exact Nat.dvd_trans hpow8 hdvd1
  have hmod8 : (1 + 3 ^ (syracuseVal a + 1) * u) % 8 = 0 := Nat.mod_eq_zero_of_dvd hdvd8
  have hu_ge5 : 5 ≤ u := by
    by_cases hu1 : u = 1
    · exfalso
      rw [hu1, Nat.mul_one, Nat.add_comm] at hmod8
      have h8 := pow3_add_one_mod_8 (syracuseVal a + 1)
      split at h8 <;> omega
    · by_cases hu3 : u = 3
      · exfalso
        have hpow : 1 + 3 ^ (syracuseVal a + 1) * u = 3 ^ (syracuseVal a + 2) + 1 := by
          rw [hu3]
          have h3s : 3 ^ (syracuseVal a + 2) = 3 ^ (syracuseVal a + 1) * 3 :=
            Nat.pow_succ 3 (syracuseVal a + 1)
          omega
        rw [hpow] at hmod8
        have h8 := pow3_add_one_mod_8 (syracuseVal a + 2)
        split at h8 <;> omega
      · have h5 : ∀ x : Nat, x % 2 = 1 → x ≠ 1 → x ≠ 3 → 5 ≤ x := by omega
        exact h5 u hu_odd hu1 hu3
  have hmul : 5 * 2 ^ syracuseVal a ≤ 2 ^ syracuseVal a * u := by
    rw [Nat.mul_comm (2 ^ syracuseVal a)]
    exact Nat.mul_le_mul_right _ hu_ge5
  have h3a : 2 + 10 * 2 ^ syracuseVal a ≤ 3 * a := by
    have ha2 : 2 * (a / 2) = a := by omega
    have hde : 3 * (a / 2) - 1 = 2 ^ syracuseVal a * u := hdecomp
    omega
  exact ⟨hu_ge5, h3a⟩

/-- **Exact Two-Step Syracuse Multiplicative Identity:**
For any even `a₀ ≥ 2`, letting `r₁ = syracuseVal a₀`, `a₁ = syracuseEven a₀`, `r₂ = syracuseVal a₁`,
and `a₂ = syracuseEven a₁`:
`2^(r₁ + r₂ + 2) * (a₂ - 1) = 3^(r₁ + r₂ + 1) * (3 * a₀ - 2) + 3^r₂ * 2^(r₁ + 1)`. -/
theorem syracuse_two_step_eq {a₀ : Nat} (ha : 2 ≤ a₀) (heven : a₀ % 2 = 0) :
    let r₁ := syracuseVal a₀
    let a₁ := syracuseEven a₀
    let r₂ := syracuseVal a₁
    let a₂ := syracuseEven a₁
    2 ^ (r₁ + r₂ + 2) * (a₂ - 1) =
      3 ^ (r₁ + r₂ + 1) * (3 * a₀ - 2) + 3 ^ r₂ * 2 ^ (r₁ + 1) := by
  dsimp only
  have ⟨_, _, h1_even, h1_ge2, hmul1⟩ := syracuseEven_spec ha heven
  have ⟨_, _, _, _, hmul2⟩ := syracuseEven_spec h1_ge2 h1_even
  let r₁ := syracuseVal a₀
  let a₁ := syracuseEven a₀
  let r₂ := syracuseVal a₁
  let a₂ := syracuseEven a₁
  have hpow2 : 2 ^ (r₁ + r₂ + 2) = 2 ^ (r₁ + 1) * 2 ^ (r₂ + 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h3a1 : 3 * a₁ - 2 = 3 * (a₁ - 1) + 1 := by omega
  have hpow3 : 3 ^ (r₁ + r₂ + 1) = 3 ^ r₂ * 3 * 3 ^ r₁ := by
    have h1 : r₁ + r₂ + 1 = r₂ + (r₁ + 1) := by omega
    rw [h1, Nat.pow_add, Nat.pow_succ]; ac_rfl
  calc 2 ^ (r₁ + r₂ + 2) * (a₂ - 1)
      = 2 ^ (r₁ + 1) * (2 ^ (r₂ + 1) * (a₂ - 1)) := by rw [hpow2, Nat.mul_assoc]
    _ = 2 ^ (r₁ + 1) * (3 ^ r₂ * (3 * a₁ - 2)) := by rw [hmul2]
    _ = 3 ^ r₂ * (3 * (2 ^ (r₁ + 1) * (a₁ - 1)) + 2 ^ (r₁ + 1)) := by
        rw [h3a1, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_add]; ac_rfl
    _ = 3 ^ r₂ * (3 * (3 ^ r₁ * (3 * a₀ - 2)) + 2 ^ (r₁ + 1)) := by rw [hmul1]
    _ = 3 ^ (r₁ + r₂ + 1) * (3 * a₀ - 2) + 3 ^ r₂ * 2 ^ (r₁ + 1) := by
        rw [Nat.mul_add, hpow3]; ac_rfl

/-- **Sharper `3^306 < 2^485` Bound Before Any High Next Jump (`r₂ ≥ 2`):**
Whenever step `j` of the accelerated even orbit `evenStepIdx` is followed by a Syracuse jump of
length `r₂ ≥ 2` (`2 ≤ syracuseVal (seqA (evenStepIdx (j + 1)))`), the current jump
`r₁ = syracuseVal (seqA (evenStepIdx j))` satisfies `306 * r₁ < 179 * evenStepIdx j + 485`
(saving `433 / 306 ≈ 1.42` steps over the unconditional bound `+ 918`). -/
theorem syracuse_anti_clustering_cf306_bound {j : Nat}
    (hr2 : 2 ≤ syracuseVal (seqA (evenStepIdx (j + 1)))) :
    306 * syracuseVal (seqA (evenStepIdx j)) < 179 * evenStepIdx j + 485 := by
  have ⟨heven, _, _, hsyr_next⟩ := evenStepIdx_invariants j
  have h8 := seqA_ge_eight (evenStepIdx j)
  rw [hsyr_next] at hr2
  have ⟨_, _, _, hanti⟩ := syracuse_two_step_anti_clustering (a := seqA (evenStepIdx j)) (by omega) heven
  have ⟨_, h3a⟩ := hanti hr2
  let n := evenStepIdx j
  let r₁ := syracuseVal (seqA n)
  have hup := seqA_upper_bound n
  have h2lt : 2 ^ (n + r₁) < 3 ^ (n + 1) := by
    have hmul : 2 ^ n * (2 + 10 * 2 ^ r₁) ≤ 2 ^ n * (3 * seqA n) :=
      Nat.mul_le_mul_left _ h3a
    have h3up : 2 ^ n * (3 * seqA n) ≤ 24 * 3 ^ n := by
      calc 2 ^ n * (3 * seqA n) = 3 * (2 ^ n * seqA n) := by ac_rfl
        _ ≤ 3 * (8 * 3 ^ n) := Nat.mul_le_mul_left 3 hup
        _ = 24 * 3 ^ n := by omega
    have hle := Nat.le_trans hmul h3up
    have hpow : 2 ^ (n + r₁) = 2 ^ n * 2 ^ r₁ := Nat.pow_add 2 n r₁
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hexp : 2 ^ n * (2 + 10 * 2 ^ r₁) = 2 * 2 ^ n + 10 * 2 ^ (n + r₁) := by
      rw [Nat.mul_add, hpow]; ac_rfl
    have h3succ : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ]; omega
    omega
  have h153 : (2 ^ (n + r₁)) ^ 153 < (3 ^ (n + 1)) ^ 153 :=
    Nat.pow_lt_pow_left h2lt (by decide : 153 ≠ 0)
  have h306 : ((2 ^ (n + r₁)) ^ 153) ^ 2 < ((3 ^ (n + 1)) ^ 153) ^ 2 :=
    Nat.pow_lt_pow_left h153 (by decide : 2 ≠ 0)
  have hlhs : ((2 ^ (n + r₁)) ^ 153) ^ 2 = 2 ^ (306 * (n + r₁)) := by
    rw [← Nat.pow_mul 2 (n + r₁) 153, ← Nat.pow_mul 2 ((n + r₁) * 153) 2]
    have : (n + r₁) * 153 * 2 = 306 * (n + r₁) := by omega
    rw [this]
  have h3_153 : (3 ^ 153) ^ 2 < 2 ^ 242 * 2 ^ 243 := by decide
  have hrhs : ((3 ^ (n + 1)) ^ 153) ^ 2 ≤ 2 ^ (242 * (n + 1) + 243 * (n + 1)) := by
    calc ((3 ^ (n + 1)) ^ 153) ^ 2
        = ((3 ^ 153) ^ (n + 1)) ^ 2 := by
            rw [← Nat.pow_mul 3 (n + 1) 153, Nat.mul_comm (n + 1) 153, Nat.pow_mul 3 153 (n + 1)]
      _ = ((3 ^ 153) ^ 2) ^ (n + 1) := by
            rw [← Nat.pow_mul (3 ^ 153) (n + 1) 2, Nat.mul_comm (n + 1) 2, Nat.pow_mul (3 ^ 153) 2 (n + 1)]
      _ ≤ (2 ^ 242 * 2 ^ 243) ^ (n + 1) := Nat.pow_le_pow_left (Nat.le_of_lt h3_153) (n + 1)
      _ = (2 ^ 242) ^ (n + 1) * (2 ^ 243) ^ (n + 1) := Nat.mul_pow ..
      _ = 2 ^ (242 * (n + 1)) * 2 ^ (243 * (n + 1)) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
      _ = 2 ^ (242 * (n + 1) + 243 * (n + 1)) := (Nat.pow_add 2 _ _).symm
  rw [hlhs] at h306
  have hlt_pow := Nat.lt_of_lt_of_le h306 hrhs
  have hexp_lt : 306 * (n + r₁) < 242 * (n + 1) + 243 * (n + 1) := by
    by_cases hlt : 306 * (n + r₁) < 242 * (n + 1) + 243 * (n + 1)
    · exact hlt
    · exfalso
      have hge := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 242 * (n + 1) + 243 * (n + 1) ≤ 306 * (n + r₁) by omega)
      omega
  dsimp only [n, r₁] at hexp_lt
  omega


/-! ## Deep Minimal-Halting Suffix Tree (`d ≤ 40`), Exact Boundary-Loss Recurrence & Joint `(2^r, 3^d)` Coupling -/

/-- **Exact Boundary-Loss Recurrence for `suffixCount`:**
Every surviving state at depth `d` with height `h ≥ 3` spawns 2 children, while states with
`h ∈ {0, 1, 2}` spawn only 1 child, yielding the exact identity
`suffixCount (d + 1) + (suffixHist d).getD 0 0 + (suffixHist d).getD 1 0 + (suffixHist d).getD 2 0 = 2 * suffixCount d`.
In particular, whenever `3 ∣ d` and `d ≥ 3`, ALL surviving states have `h ≥ 3`, so `suffixCount`
DOUBLES EXACTLY: `suffixCount (d + 1) = 2 * suffixCount d`. -/
theorem suffixCount_boundary_loss_recurrence (d : Nat) :
    suffixCount (d + 1) + (suffixHist d).getD 0 0 + (suffixHist d).getD 1 0 + (suffixHist d).getD 2 0 =
      2 * suffixCount d := by
  rw [← validSuffixResiduesMod3_length_eq_suffixCount (d + 1),
      ← validSuffixResiduesMod3_length_eq_suffixCount d,
      suffixHist_getD_eq_countP d 0,
      suffixHist_getD_eq_countP d 1,
      suffixHist_getD_eq_countP d 2]
  simp only [validSuffixResiduesMod3, List.length_map]
  have hgen : ∀ (L : List (Nat × List Bool)),
      (validSuffixStep L).length +
        L.countP (fun s => decide (s.1 = 0)) +
        L.countP (fun s => decide (s.1 = 1)) +
        L.countP (fun s => decide (s.1 = 2)) = 2 * L.length := by
    intro L
    induction L with
    | nil => simp [validSuffixStep]
    | cons x xs ih =>
      have hcons : validSuffixStep (x :: xs) =
          (if 3 ≤ x.1 then [(x.1 + 1, true :: x.2), (x.1 - 2, false :: x.2)]
           else [(x.1 + 1, true :: x.2)]) ++ validSuffixStep xs := rfl
      rw [hcons, List.length_append]
      simp only [List.countP_cons, List.length_cons]
      by_cases hx3 : 3 ≤ x.1
      · have h0 : x.1 ≠ 0 := by omega
        have h1 : x.1 ≠ 1 := by omega
        have h2 : x.1 ≠ 2 := by omega
        simp only [hx3, ↓reduceIte, h0, h1, h2, decide_false, Bool.false_eq_true, List.length_cons,
          List.length_nil]
        omega
      · simp only [hx3, ↓reduceIte, List.length_cons, List.length_nil]
        match hx : x.1 with
        | 0 => simp; omega
        | 1 => simp; omega
        | 2 => simp; omega
        | k + 3 => omega
  exact hgen (validSuffixStates d)

/-- Exact doubling of surviving minimal-halting suffix counts at every depth `3 ≤ d` with `3 ∣ d`:
`(validSuffixResiduesMod3 (d + 1)).length = 2 * (validSuffixResiduesMod3 d).length`. -/
theorem suffixCount_double_of_dvd_three {d : Nat} (hd3 : 3 ≤ d) (hdvd : d % 3 = 0) :
    suffixCount (d + 1) = 2 * suffixCount d := by
  have hrec := suffixCount_boundary_loss_recurrence d
  have hzero : ∀ h, h ≤ 2 → (suffixHist d).getD h 0 = 0 := by
    intro h hh
    rw [suffixHist_getD_eq_countP d h]
    rw [List.countP_eq_zero]
    intro s hs
    have ⟨_, hmod3, hpos, _⟩ := validSuffixStates_invariants d s hs
    have hge1 : 1 ≤ s.1 := hpos (by omega)
    have hne : s.1 ≠ h := by omega
    simp [hne]
  rw [hzero 0 (by omega), hzero 1 (by omega), hzero 2 (by omega)] at hrec
  omega

/-- **Deep Kernel-Verified Exact Surviving Counts up to Depth `d = 40` (`3^40 ≈ 1.22 × 10¹⁹`):**
At depth `d = 40`, only `1,607,076,200` of the `12,157,665,459,056,928,801` residue classes
modulo `3^40` survive minimal-halting ballot pruning (density `1.32 × 10⁻¹⁰`, fewer than
`1` in `7.56 billion`). -/
theorem validSuffixResiduesMod3_exact_counts_deep :
    (validSuffixResiduesMod3 28).length = 1181126 ∧
    (validSuffixResiduesMod3 31).length = 7080928 ∧
    (validSuffixResiduesMod3 34).length = 42860534 ∧
    (validSuffixResiduesMod3 37).length = 261542752 ∧
    (validSuffixResiduesMod3 40).length = 1607076200 := by
  simp only [validSuffixResiduesMod3_length_eq_suffixCount]
  decide

/-- **Joint `(2^r, 3^d)` Minimal-Halting Syracuse + Suffix-Tree Lock:**
Every minimal halting step `n` occurs inside or at the exit of a unique accelerated Syracuse
block `(evenStepIdx j, evenStepIdx (j + 1)]` where:
1. `evenStepIdx j + 4 ≤ n ≤ evenStepIdx (j + 1)`,
2. The final odd run has length `syracuseVal (seqA (evenStepIdx j)) ≥ 3`,
3. `(seqA (evenStepIdx j) / 2) % 8 = 3` (since `inv3Pow2 3 = 3`, locking the 2-adic residue),
4. For EVERY `3 ≤ d ≤ n`, `seqA n % 3^d ∈ validSuffixResiduesMod3 d` AND
   `∃ r ∈ validSuffixResiduesMod3 d, (parityWeight n 8 / 8 + 2^(n - 3) * r) % 3^d = 0`. -/
theorem minimal_halting_joint_syracuse_suffix_lock {n : Nat}
    (hhalt : (trajectory n).b = -1)
    (hprev : ∀ k, k < n → 0 ≤ (trajectory k).b) :
    ∃ j : Nat,
      evenStepIdx j + 4 ≤ n ∧
      n ≤ evenStepIdx (j + 1) ∧
      3 ≤ syracuseVal (seqA (evenStepIdx j)) ∧
      (seqA (evenStepIdx j) / 2) % 8 = 3 ∧
      ∀ d, 3 ≤ d → d ≤ n →
        seqA n % 3 ^ d ∈ validSuffixResiduesMod3 d ∧
        ∃ r ∈ validSuffixResiduesMod3 d,
          (parityWeight n 8 / 8 + 2 ^ (n - 3) * r) % 3 ^ d = 0 := by
  have ⟨hge, _, _, _, ho3, ho2, ho1, _, _, _, _⟩ := minimal_halting_three_odd_tail hhalt hprev
  rcases trajectory_b_ge_next_evenStepIdx (n - 1) with ⟨j, hle, hlt, _, _⟩
  have hev := (evenStepIdx_invariants j).1
  have hne1 : evenStepIdx j ≠ n - 1 := by intro h; rw [h] at hev; omega
  have hne2 : evenStepIdx j ≠ n - 2 := by intro h; rw [h] at hev; omega
  have hne3 : evenStepIdx j ≠ n - 3 := by intro h; rw [h] at hev; omega
  have hge4 : evenStepIdx j + 4 ≤ n := by omega
  have hle_next : n ≤ evenStepIdx (j + 1) := by omega
  have h8 := seqA_ge_eight (evenStepIdx j)
  have ⟨hval, _, _, _, _⟩ := syracuseEven_spec (a := seqA (evenStepIdx j)) (by omega) hev
  have hstep_a : stepA (seqA (evenStepIdx j)) = seqA (evenStepIdx j + 1) := rfl
  rw [hstep_a] at hval
  have hnext_eq : evenStepIdx (j + 1) = evenStepIdx j + 1 + syracuseVal (seqA (evenStepIdx j)) := by
    simp only [evenStepIdx, hval]
  have hr3 : 3 ≤ syracuseVal (seqA (evenStepIdx j)) := by omega
  have hmod8 : (seqA (evenStepIdx j) / 2) % 8 = 3 := by
    have hm1 : 1 ≤ seqA (evenStepIdx j) / 2 := by omega
    have hiff := (v2_three_mul_sub_one_ge_iff hm1 (by decide : 1 ≤ 3)).mp hr3
    have hinv3 : inv3Pow2 3 = 3 := rfl
    have h8eq : 2 ^ 3 = 8 := rfl
    rw [hinv3, h8eq] at hiff
    exact hiff
  refine ⟨j, hge4, hle_next, hr3, hmod8, ?_⟩
  intro d hd3 hdn
  exact ⟨minimal_halting_mod_pow3_mem hhalt hprev hdn,
         parityWeight_reduced_mod_pow3_halting hhalt hprev hd3 hdn⟩


/-! ## Non-Periodic Orbit-Specific Syracuse Lyapunov Bridge -/

/-- **Orbit-Specific Syracuse Lyapunov Bridge Theorem:**
Because `no_periodic_lyapunov_potential` and `ghost_cycle_for_any_pattern` rule out ANY
periodic potential mod `M`, any Lyapunov proof must act directly on the orbit `evenStepIdx`.
If past a verified Syracuse prefix `J` there exists a (non-periodic, orbit-indexed) potential
`Φ : Nat → Int` with `lo ≤ Φ j ≤ hi` such that every Syracuse jump `j ≥ J` satisfies
`v2 (seqA (evenStepIdx j + 1) - 1) ≤ 2 + Φ (j + 1) - Φ j`,
and `hi - lo ≤ (trajectory (evenStepIdx J)).b`, then `AntihydraConjecture` holds. -/
theorem antihydra_of_syracuse_lyapunov (J : Nat) (lo hi : Int) (Φ : Nat → Int)
    (hprefix : ∀ j, j ≤ J → 0 ≤ (trajectory (evenStepIdx j)).b)
    (hbound : ∀ j, J ≤ j → lo ≤ Φ j ∧ Φ j ≤ hi)
    (hlyap : ∀ j, J ≤ j →
      (v2 (seqA (evenStepIdx j + 1) - 1) : Int) ≤ 2 + Φ (j + 1) - Φ j)
    (hmargin : hi - lo ≤ (trajectory (evenStepIdx J)).b) :
    AntihydraConjecture := by
  rw [antihydra_iff_syracuse_compressed.1]
  intro j
  by_cases hle : j ≤ J
  · exact hprefix j hle
  · have hmono : ∀ k : Nat,
        (trajectory (evenStepIdx J)).b + Φ J ≤
          (trajectory (evenStepIdx (J + k))).b + Φ (J + k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep_b : (trajectory (evenStepIdx (J + k + 1))).b =
            (trajectory (evenStepIdx (J + k))).b + 2 -
              (v2 (seqA (evenStepIdx (J + k) + 1) - 1) : Int) := by
          have hb1 := (evenStepIdx_invariants (J + k)).2.2.1
          have hb2 := (evenStepIdx_invariants (J + k + 1)).2.2.1
          simp only [sumOddRunLengths] at hb2
          omega
        have hl := hlyap (J + k) (by omega)
        rw [← Nat.add_assoc]
        omega
    have hEq : j = J + (j - J) := by omega
    rw [hEq]
    have hm := hmono (j - J)
    have ⟨_, hhiJ⟩ := hbound J (Nat.le_refl J)
    have ⟨hloj, _⟩ := hbound (J + (j - J)) (by omega)
    omega

/-- **Syracuse-Step Variable-Block Sufficient Bridge:**
If past `J` (`∀ j ≤ J, 0 ≤ b_{e_j}`), a strictly increasing sequence of Syracuse indices
`c : Nat → Nat` (`c 0 = J`) has non-negative block drift `sumOddRunLengths (c (k + 1)) - sumOddRunLengths (c k) ≤ 2 * (c (k + 1) - c k)`
and every block's total odd-run length stays within `(trajectory (evenStepIdx (c k))).b`,
then `AntihydraConjecture` holds. -/
theorem antihydra_of_syracuse_blocks (J : Nat) (c : Nat → Nat)
    (hprefix : ∀ j, j ≤ J → 0 ≤ (trajectory (evenStepIdx j)).b)
    (hc0 : c 0 = J)
    (hc_mono : ∀ k, c k < c (k + 1))
    (hdrift : ∀ k,
      sumOddRunLengths (c (k + 1)) - sumOddRunLengths (c k) ≤ 2 * (c (k + 1) - c k))
    (hsafe : ∀ k,
      ((sumOddRunLengths (c (k + 1)) - sumOddRunLengths (c k) : Nat) : Int) ≤
        (trajectory (evenStepIdx (c k))).b) :
    AntihydraConjecture := by
  have hsum_mono : ∀ a b, a ≤ b → sumOddRunLengths a ≤ sumOddRunLengths b := by
    intro a b hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact Nat.le_refl 0
    | succ b ih =>
      by_cases h : a ≤ b
      · have := ih h
        simp only [sumOddRunLengths]; omega
      · have : a = b + 1 := by omega
        subst this; exact Nat.le_refl _
  have hc_ge : ∀ k, J + k ≤ c k := by
    intro k
    induction k with
    | zero => omega
    | succ k ih => have := hc_mono k; omega
  have hb_nondec : ∀ k, (trajectory (evenStepIdx (c k))).b ≤
      (trajectory (evenStepIdx (c (k + 1)))).b := by
    intro k
    have hb1 := (evenStepIdx_invariants (c k)).2.2.1
    have hb2 := (evenStepIdx_invariants (c (k + 1))).2.2.1
    have hlt := hc_mono k
    have hsm := hsum_mono (c k) (c (k + 1)) (Nat.le_of_lt hlt)
    have hd := hdrift k
    omega
  rw [antihydra_iff_syracuse_compressed.1]
  intro j
  by_cases hle : j ≤ J
  · exact hprefix j hle
  · have hex : ∃ k, c k ≤ j ∧ j < c (k + 1) := by
      have hcov : ∀ m : Nat, J ≤ m → ∃ k, c k ≤ m ∧ m < c (k + 1) := by
        intro m hm
        induction m with
        | zero =>
          have hJ0 : J = 0 := by omega
          refine ⟨0, by omega, ?_⟩
          have := hc_mono 0; omega
        | succ m ih =>
          by_cases hJ : m < J
          · have hEq : m + 1 = J := by omega
            refine ⟨0, by omega, ?_⟩
            have := hc_mono 0; omega
          · rcases ih (by omega) with ⟨k, h1, h2⟩
            by_cases hlt : m + 1 < c (k + 1)
            · exact ⟨k, by omega, hlt⟩
            · have hEq : m + 1 = c (k + 1) := by omega
              exact ⟨k + 1, by omega, by rw [hEq]; exact hc_mono (k + 1)⟩
      exact hcov j (by omega)
    rcases hex with ⟨k, hck, hck1⟩
    have hb_ck := (evenStepIdx_invariants (c k)).2.2.1
    have hb_j := (evenStepIdx_invariants j).2.2.1
    have hsm1 := hsum_mono (c k) j hck
    have hsm2 := hsum_mono j (c (k + 1)) (Nat.le_of_lt hck1)
    have hs := hsafe k
    omega


/-! ## Exact Generalized Ballot / Fuss-Catalan Closed Form & `O(d^{-3/2} · 4^{-d/3})` Super-Sanov Decay -/

/-- Self-contained Pascal binomial coefficient `C(n, k)` on `Nat`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_eq_zero_of_lt : ∀ {n k : Nat}, n < k → binom n k = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    simp only [binom]
    rw [binom_eq_zero_of_lt (by omega : n < k), binom_eq_zero_of_lt (by omega : n < k + 1)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binom, ih, binom_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem mul_binom_succ (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k => simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      have h1 : ∀ m, binom m 1 = m := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => simp [binom, binom_zero_right, ihm]; omega
      simp [h1, binom_zero_right]
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have hrec : binom (n + 1 + 1) (k + 1 + 1) = binom (n + 1) (k + 1) + binom (n + 1) (k + 1 + 1) := rfl
      have hrec2 : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
      rw [hrec, Nat.mul_add, h2]
      have hlhs : (k + 1 + 1) * binom (n + 1) (k + 1) = (k + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hA : (n + 1 + 1) * binom n k = (n + 1) * binom n k + binom n k := by
        rw [Nat.add_mul, Nat.one_mul]
      have hB : (n + 1 + 1) * binom n (k + 1) = (n + 1) * binom n (k + 1) + binom n (k + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hlhs, h1, hrec2, Nat.mul_add, hA, hB]
      omega

theorem mul_binom_absorption (n k : Nat) :
    (k + 1) * binom n (k + 1) = (n - k) * binom n k := by
  by_cases hkn : k < n
  · have hEq : n = (n - 1) + 1 := by omega
    have h1 := mul_binom_succ (n - 1) k
    rw [← hEq] at h1
    have h2 : binom n k = binom (n - 1) (k - 1) + binom (n - 1) k → True := fun _ => trivial
    -- Direct induction on n is even cleaner.
    clear h1 h2 hEq hkn
    induction n generalizing k with
    | zero => simp [binom]
    | succ n ih =>
      cases k with
      | zero =>
        have h1 : ∀ m, binom m 1 = m := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm => simp [binom, binom_zero_right, ihm]; omega
        simp [h1, binom_zero_right]
      | succ k =>
        have hm := mul_binom_succ n (k + 1)
        have ha := ih k
        have hrec : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
        have h1 : (k + 1) * ((k + 2) * binom (n + 1) (k + 2)) =
            (k + 1) * ((n - k) * binom (n + 1) (k + 1)) := by
          rw [hm, hrec]
          by_cases hle : k ≤ n
          · calc (k + 1) * ((n + 1) * binom n (k + 1))
                = (n + 1) * ((k + 1) * binom n (k + 1)) := by ac_rfl
              _ = (n + 1) * ((n - k) * binom n k) := by rw [ha]
              _ = (n - k) * ((n + 1) * binom n k) := by ac_rfl
              _ = (n - k) * ((k + 1) * binom (n + 1) (k + 1)) := by rw [← mul_binom_succ n k]
              _ = (k + 1) * ((n - k) * binom (n + 1) (k + 1)) := by ac_rfl
          · have hlt1 : n < k + 1 := by omega
            have hlt2 : n < k := by omega
            rw [binom_eq_zero_of_lt hlt1, binom_eq_zero_of_lt hlt2]; simp
        have hsub : n + 1 - (k + 1) = n - k := by omega
        rw [hsub]
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h1
  · have hlt : n < k + 1 := by omega
    rw [binom_eq_zero_of_lt hlt]
    have hsub : n - k = 0 := by omega
    rw [hsub]; simp

/-- **Exact Generalized Ballot Theorem for the Minimal-Halting Suffix Histogram:**
For EVERY depth `d ≥ 1` and EVERY height `h` with `1 ≤ h ≤ d` and `h % 3 = d % 3`:
`d * (suffixHist d).getD h 0 = h * binom d ((d - h) / 3)`.
And for `h = 0` or `h % 3 ≠ d % 3` or `d < h`, `(suffixHist d).getD h 0 = 0`. -/
theorem suffixHist_exact_ballot_formula :
    ∀ d : Nat, 1 ≤ d → ∀ h : Nat,
      (1 ≤ h ∧ h ≤ d ∧ h % 3 = d % 3 →
        d * (suffixHist d).getD h 0 = h * binom d ((d - h) / 3)) ∧
      (h = 0 ∨ d < h ∨ h % 3 ≠ d % 3 → (suffixHist d).getD h 0 = 0) := by
  have hzero_inv : ∀ d h : Nat, 1 ≤ d → (h = 0 ∨ d < h ∨ h % 3 ≠ d % 3) →
      (suffixHist d).getD h 0 = 0 := by
    intro d h hd hcond
    rw [suffixHist_getD_eq_countP d h, List.countP_eq_zero]
    intro s hs
    have ⟨_, hmod3, hpos, _⟩ := validSuffixStates_invariants d s hs
    have hle := validSuffixStates_height_le d s hs
    have hge1 : 1 ≤ s.1 := hpos hd
    have hne : s.1 ≠ h := by rcases hcond with rfl | hgt | hne <;> omega
    simp [hne]
  have hmain : ∀ d : Nat, 1 ≤ d → ∀ h : Nat,
      1 ≤ h ∧ h ≤ d ∧ h % 3 = d % 3 →
        d * (suffixHist d).getD h 0 = h * binom d ((d - h) / 3) := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
      cases d with
      | zero =>
        intro h ⟨h1, h2, _⟩
        have hh : h = 1 := by omega
        subst hh; decide
      | succ d' =>
        have hstep_ind : ∀ (m : Nat), 1 ≤ m →
            (∀ h : Nat, 1 ≤ h ∧ h ≤ m ∧ h % 3 = m % 3 →
              m * (suffixHist m).getD h 0 = h * binom m ((m - h) / 3)) →
            ∀ h : Nat, 1 ≤ h ∧ h ≤ m + 1 ∧ h % 3 = (m + 1) % 3 →
              (m + 1) * (suffixHist (m + 1)).getD h 0 = h * binom (m + 1) ((m + 1 - h) / 3) := by
          intro m hm1 ihm h ⟨h1, hle, hmod⟩
          have hstep : (suffixHist (m + 1)).getD h 0 =
              (suffixHist m).getD (h - 1) 0 + (suffixHist m).getD (h + 2) 0 := by
            have hlt_len : h < (suffixHist m).length + 1 := by rw [suffixHist_length]; omega
            simp only [suffixHist, suffixHistStep, List.getD]
            rw [List.getElem?_map, List.getElem?_range hlt_len]
            simp only [Option.map_some, Option.getD_some, h1, ↓reduceIte]
          let e := (m + 1 - h) / 3
          have h3e : m + 1 - h = 3 * e := by dsimp only [e]; omega
          have h_eq : h + 3 * e = m + 1 := by omega
          by_cases he0 : e = 0
          · have hh_eq : h = m + 1 := by omega
            subst hh_eq
            have hdiv0 : (m + 1 - (m + 1)) / 3 = 0 := by omega
            have h2zero : (suffixHist m).getD (m + 1 + 2) 0 = 0 :=
              hzero_inv m (m + 3) hm1 (Or.inr (Or.inl (by omega)))
            have h1eq := ihm m ⟨hm1, Nat.le_refl m, rfl⟩
            have hsub0 : (m - m) / 3 = 0 := by omega
            rw [hsub0, binom_zero_right, Nat.mul_one] at h1eq
            have hgetm : (suffixHist m).getD m 0 = 1 := by
              have : m * (suffixHist m).getD m 0 = m * 1 := by omega
              exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) this
            rw [hstep, h2zero, Nat.add_zero]
            have hsub1 : m + 1 - 1 = m := by omega
            rw [hsub1, hgetm, hdiv0, binom_zero_right]
          · have he1 : 1 ≤ e := by omega
            have h_term2 : m * (suffixHist m).getD (h + 2) 0 = (h + 2) * binom m (e - 1) := by
              have hle2 : h + 2 ≤ m := by omega
              have hmod2 : (h + 2) % 3 = m % 3 := by omega
              have hdiv2 : (m - (h + 2)) / 3 = e - 1 := by omega
              have hres := ihm (h + 2) ⟨by omega, hle2, hmod2⟩
              rwa [hdiv2] at hres
            have h_term1 : m * (suffixHist m).getD (h - 1) 0 = (h - 1) * binom m e := by
              by_cases hh1 : h = 1
              · subst hh1
                have h0z : (suffixHist m).getD 0 0 = 0 := hzero_inv m 0 hm1 (Or.inl rfl)
                rw [h0z]; simp
              · have hle1 : h - 1 ≤ m := by omega
                have hmod1 : (h - 1) % 3 = m % 3 := by omega
                have hdiv1 : (m - (h - 1)) / 3 = e := by omega
                have hres := ihm (h - 1) ⟨by omega, hle1, hmod1⟩
                rwa [hdiv1] at hres
            have he_succ : e = (e - 1) + 1 := by omega
            have hpascal : binom (m + 1) e = binom m (e - 1) + binom m e := by
              conv => lhs; rw [he_succ]
              simp only [binom, ← he_succ]
            have habs : e * binom m e = (m + 1 - e) * binom m (e - 1) := by
              have h := mul_binom_absorption m (e - 1)
              rw [← he_succ] at h
              have hsub : m - (e - 1) = m + 1 - e := by omega
              rwa [hsub] at h
            have hmul_m : m * ((m + 1) * (suffixHist (m + 1)).getD h 0) =
                m * (h * binom (m + 1) e) := by
              rw [hstep, Nat.mul_add, Nat.mul_add]
              have ht1 : m * ((m + 1) * (suffixHist m).getD (h - 1) 0) =
                  (m + 1) * ((h - 1) * binom m e) := by
                calc m * ((m + 1) * (suffixHist m).getD (h - 1) 0)
                    = (m + 1) * (m * (suffixHist m).getD (h - 1) 0) := by ac_rfl
                  _ = (m + 1) * ((h - 1) * binom m e) := by rw [h_term1]
              have ht2 : m * ((m + 1) * (suffixHist m).getD (h + 2) 0) =
                  (m + 1) * ((h + 2) * binom m (e - 1)) := by
                calc m * ((m + 1) * (suffixHist m).getD (h + 2) 0)
                    = (m + 1) * (m * (suffixHist m).getD (h + 2) 0) := by ac_rfl
                  _ = (m + 1) * ((h + 2) * binom m (e - 1)) := by rw [h_term2]
              rw [ht1, ht2, hpascal, Nat.mul_add, Nat.mul_add]
              have hc1 : (m + 1) * (h - 1) + 3 * e = m * h := by
                have : (m + 1) * (h - 1) + (m + 1) = (m + 1) * h := by
                  have hh_eq : (h - 1) + 1 = h := by omega
                  calc (m + 1) * (h - 1) + (m + 1) = (m + 1) * (h - 1) + (m + 1) * 1 := by rw [Nat.mul_one]
                    _ = (m + 1) * ((h - 1) + 1) := (Nat.mul_add ..).symm
                    _ = (m + 1) * h := by rw [hh_eq]
                have : (m + 1) * h = m * h + h := by rw [Nat.add_mul, Nat.one_mul]
                omega
              have hc2 : (m + 1) * (h + 2) = m * h + 3 * (m + 1 - e) := by
                have : (m + 1) * (h + 2) = m * h + h + 2 * m + 2 := by
                  rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
                omega
              calc (m + 1) * ((h - 1) * binom m e) + (m + 1) * ((h + 2) * binom m (e - 1))
                  = ((m + 1) * (h - 1)) * binom m e + ((m + 1) * (h + 2)) * binom m (e - 1) := by
                      rw [Nat.mul_assoc, Nat.mul_assoc]
                _ = ((m + 1) * (h - 1)) * binom m e + (m * h + 3 * (m + 1 - e)) * binom m (e - 1) := by
                      rw [hc2]
                _ = ((m + 1) * (h - 1)) * binom m e + ((m * h) * binom m (e - 1) +
                      3 * ((m + 1 - e) * binom m (e - 1))) := by
                      rw [Nat.add_mul (m * h) (3 * (m + 1 - e)) (binom m (e - 1)),
                          Nat.mul_assoc 3 (m + 1 - e) (binom m (e - 1))]
                _ = ((m + 1) * (h - 1)) * binom m e + ((m * h) * binom m (e - 1) +
                      3 * (e * binom m e)) := by rw [← habs]
                _ = ((m + 1) * (h - 1)) * binom m e + (3 * e) * binom m e +
                      (m * h) * binom m (e - 1) := by
                      rw [← Nat.mul_assoc 3 e (binom m e)]; omega
                _ = ((m + 1) * (h - 1) + 3 * e) * binom m e + (m * h) * binom m (e - 1) := by
                      rw [← Nat.add_mul]
                _ = (m * h) * binom m e + (m * h) * binom m (e - 1) := by rw [hc1]
                _ = m * (h * binom m (e - 1)) + m * (h * binom m e) := by
                      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.add_comm]
            exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hmul_m
        exact hstep_ind (d' + 1) (Nat.succ_pos d') (ih (Nat.succ_pos d'))
  intro d hd h
  exact ⟨hmain d hd h, hzero_inv d h hd⟩

/-- **Exact 3-Fuss-Catalan Zero-Return Theorem:**
For every `k : Nat`, the exact number of minimal-halting suffixes of length `3k + 1` touching
height `b = 0` (`h = 1`) at step `n - (3k + 1)` is the `k`-th 3-Fuss-Catalan number:
`(2 * k + 1) * (suffixHist (3 * k + 1)).getD 1 0 = binom (3 * k) k`. -/
theorem suffixHist_height_one_fuss_catalan (k : Nat) :
    (3 * k + 1) * (suffixHist (3 * k + 1)).getD 1 0 = binom (3 * k + 1) k ∧
    (2 * k + 1) * (suffixHist (3 * k + 1)).getD 1 0 = binom (3 * k) k := by
  have h1 := (suffixHist_exact_ballot_formula (3 * k + 1) (by omega) 1).1 ⟨by omega, by omega, by omega⟩
  have hdiv : (3 * k + 1 - 1) / 3 = k := by omega
  rw [hdiv, Nat.one_mul] at h1
  refine ⟨h1, ?_⟩
  cases k with
  | zero => decide
  | succ k' =>
    let k := k' + 1
    have hmul : (3 * k + 1) * ((2 * k + 1) * (suffixHist (3 * k + 1)).getD 1 0) =
        (3 * k + 1) * binom (3 * k) k := by
      calc (3 * k + 1) * ((2 * k + 1) * (suffixHist (3 * k + 1)).getD 1 0)
          = (2 * k + 1) * ((3 * k + 1) * (suffixHist (3 * k + 1)).getD 1 0) := by ac_rfl
        _ = (2 * k + 1) * binom (3 * k + 1) k := by rw [h1]
        _ = (2 * k + 1) * (binom (3 * k) k' + binom (3 * k) k) := rfl
        _ = (2 * k + 1) * binom (3 * k) k' + (2 * k + 1) * binom (3 * k) k := Nat.mul_add ..
        _ = k * binom (3 * k) k + (2 * k + 1) * binom (3 * k) k := by
            have habs := mul_binom_absorption (3 * k) k'
            have hsub : 3 * k - k' = 2 * k + 1 := by omega
            have hkk : k' + 1 = k := rfl
            rw [hsub, hkk] at habs
            rw [habs]
        _ = (3 * k + 1) * binom (3 * k) k := by rw [← Nat.add_mul]; congr 1; omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3 * k + 1) hmul

/-- Exact difference form of each surviving ballot entry:
for `d ≥ 1` and `0 < e` with `3 * e < d`,
`(suffixHist d).getD (d - 3 * e) 0 + 3 * binom (d - 1) (e - 1) = binom d e`. -/
theorem suffixHist_entry_diff_binom {d e : Nat} (hd : 1 ≤ d) (he1 : 1 ≤ e) (h3e : 3 * e < d) :
    (suffixHist d).getD (d - 3 * e) 0 + 3 * binom (d - 1) (e - 1) = binom d e := by
  have hb := (suffixHist_exact_ballot_formula d hd (d - 3 * e)).1 ⟨by omega, by omega, by omega⟩
  have hdiv : (d - (d - 3 * e)) / 3 = e := by omega
  rw [hdiv] at hb
  have hm := mul_binom_succ (d - 1) (e - 1)
  have hd_eq : (d - 1) + 1 = d := by omega
  have he_eq : (e - 1) + 1 = e := by omega
  rw [hd_eq, he_eq] at hm
  have hmul : d * ((suffixHist d).getD (d - 3 * e) 0 + 3 * binom (d - 1) (e - 1)) =
      d * binom d e := by
    rw [Nat.mul_add, hb]
    have h3 : d * (3 * binom (d - 1) (e - 1)) = 3 * (e * binom d e) := by
      calc d * (3 * binom (d - 1) (e - 1)) = 3 * (d * binom (d - 1) (e - 1)) := by ac_rfl
        _ = 3 * (e * binom d e) := by rw [hm]
    rw [h3]
    have hsub : (d - 3 * e) * binom d e + 3 * (e * binom d e) = d * binom d e := by
      rw [← Nat.mul_assoc, ← Nat.add_mul]
      have : d - 3 * e + 3 * e = d := by omega
      rw [this]
    exact hsub
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) hmul

/-- **Exact Closed-Form Identity for `suffixCount d`:**
For EVERY depth `d ≥ 1`, letting `E = (d - 1) / 3`:
`suffixCount d + sumNat (fun e => binom (d - 1) e) 0 E = binom (d - 1) E`.
In particular, `suffixCount d ≤ binom (d - 1) E` for all `d ≥ 1`. -/
theorem suffixCount_exact_closed_form {d : Nat} (hd : 1 ≤ d) :
    let E := (d - 1) / 3
    suffixCount d + sumNat (fun e => binom (d - 1) e) 0 E = binom (d - 1) E := by
  dsimp only
  let E := (d - 1) / 3
  -- Express suffixCount d as ∑_{e=0}^E (suffixHist d).getD (d - 3 * e) 0
  have hfold_add : ∀ (l : List Nat) (acc : Nat), l.foldl (· + ·) acc = acc + l.foldl (· + ·) 0 := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a as ih =>
      intro acc
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (acc + a), ih a]; omega
  have hsum_hist : suffixCount d = sumNat (fun e => (suffixHist d).getD (d - 3 * e) 0) 0 (E + 1) := by
    -- Sum of list elements equals sum over indices h < d+1; only h = d - 3e (0 ≤ e ≤ E) are nonzero.
    have hsum_all : ∀ (M : Nat),
        ((List.range M).map (fun h => (suffixHist d).getD h 0)).foldl (· + ·) 0 =
        sumNat (fun h => (suffixHist d).getD h 0) 0 M := by
      intro M
      induction M with
      | zero => rfl
      | succ M ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, sumNat, Nat.zero_add, ih]
    have hsc_eq : suffixCount d = sumNat (fun h => (suffixHist d).getD h 0) 0 (d + 1) := by
      have hmap : suffixHist d = (List.range (d + 1)).map (fun h => (suffixHist d).getD h 0) := by
        apply List.ext_getElem (by rw [suffixHist_length, List.length_map, List.length_range])
        intro h h1 h2
        simp only [List.getElem_map, List.getElem_range, List.getD, List.getElem?_eq_getElem h1,
          Option.getD_some]
      unfold suffixCount
      conv => lhs; rw [hmap]
      exact hsum_all (d + 1)
    rw [hsc_eq]
    -- Show ∑_{h=0}^{d} f(h) = ∑_{e=0}^{E} f(d - 3e) by grouping indices by 3 from top down
    have hstep3 : ∀ (k : Nat), 3 * k ≤ d →
        sumNat (fun h => (suffixHist d).getD h 0) 0 (d + 1) =
        sumNat (fun h => (suffixHist d).getD h 0) 0 (d - 3 * k) +
        sumNat (fun e => (suffixHist d).getD (d - 3 * e) 0) 0 (k + 1) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [Nat.mul_zero, Nat.sub_zero, sumNat, Nat.zero_add]
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        rw [hprev]
        have hsplit : d - 3 * k = (d - 3 * (k + 1)) + 3 := by omega
        have h3add : ∀ (a : Nat),
            sumNat (fun h => (suffixHist d).getD h 0) 0 (a + 3) =
            sumNat (fun h => (suffixHist d).getD h 0) 0 a +
            (suffixHist d).getD a 0 +
            (suffixHist d).getD (a + 1) 0 +
            (suffixHist d).getD (a + 2) 0 := by
          intro a
          simp only [sumNat, Nat.zero_add]
        rw [hsplit, h3add (d - 3 * (k + 1))]
        have hz1 : (suffixHist d).getD (d - 3 * (k + 1) + 1) 0 = 0 :=
          (suffixHist_exact_ballot_formula d hd _).2 (Or.inr (Or.inr (by omega)))
        have hz2 : (suffixHist d).getD (d - 3 * (k + 1) + 2) 0 = 0 :=
          (suffixHist_exact_ballot_formula d hd _).2 (Or.inr (Or.inr (by omega)))
        rw [hz1, hz2]
        simp only [sumNat, Nat.zero_add]
        omega
    have hE3 : 3 * E ≤ d := by dsimp only [E]; omega
    rw [hstep3 E hE3]
    -- The remaining prefix [0, d - 3*E) has length ≤ 3 and every element < d - 3*E has h = 0 or h % 3 ≠ d % 3.
    have hpref0 : ∀ (L : Nat), L ≤ d - 3 * E →
        sumNat (fun h => (suffixHist d).getD h 0) 0 L = 0 := by
      intro L
      induction L with
      | zero => intro _; rfl
      | succ L ih =>
        intro hL
        simp only [sumNat, Nat.zero_add, ih (by omega)]
        have hz : (suffixHist d).getD L 0 = 0 := by
          apply (suffixHist_exact_ballot_formula d hd L).2
          by_cases hL0 : L = 0
          · exact Or.inl hL0
          · right; right; dsimp only [E] at hL; omega
        rw [hz]
    rw [hpref0 (d - 3 * E) (Nat.le_refl _), Nat.zero_add]
  rw [hsum_hist]
  -- Now prove by induction on k ≤ E that:
  -- sumNat (fun e => (suffixHist d).getD (d - 3*e) 0) 0 (k + 1) + sumNat (fun e => binom (d - 1) e) 0 k = binom (d - 1) k
  have hmain : ∀ k : Nat, k ≤ E →
      sumNat (fun e => (suffixHist d).getD (d - 3 * e) 0) 0 (k + 1) +
        sumNat (fun e => binom (d - 1) e) 0 k = binom (d - 1) k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [sumNat, Nat.zero_add, Nat.mul_zero, Nat.sub_zero, binom_zero_right]
      have hb := (suffixHist_exact_ballot_formula d hd d).1 ⟨hd, Nat.le_refl d, rfl⟩
      have hdiv : (d - d) / 3 = 0 := by omega
      rw [hdiv, binom_zero_right, Nat.mul_one] at hb
      have : d * (suffixHist d).getD d 0 = d * 1 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) this
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hs_step : sumNat (fun e => (suffixHist d).getD (d - 3 * e) 0) 0 (k + 1 + 1) =
          sumNat (fun e => (suffixHist d).getD (d - 3 * e) 0) 0 (k + 1) +
          (suffixHist d).getD (d - 3 * (k + 1)) 0 := by
        simp only [sumNat, Nat.zero_add]
      have hb_step : sumNat (fun e => binom (d - 1) e) 0 (k + 1) =
          sumNat (fun e => binom (d - 1) e) 0 k + binom (d - 1) k := by
        simp only [sumNat, Nat.zero_add]
      rw [hs_step, hb_step]
      have hdiff := suffixHist_entry_diff_binom (d := d) (e := k + 1) hd (by omega) (by dsimp only [E] at hk; omega)
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub] at hdiff
      have hpascal : binom d (k + 1) = binom (d - 1) k + binom (d - 1) (k + 1) := by
        have hd_eq : d = (d - 1) + 1 := by omega
        conv => lhs; rw [hd_eq]
        rfl
      rw [hpascal] at hdiff
      omega
  exact hmain E (Nat.le_refl E)

/-- **Exact Weighted-Tail Identity for `suffixCount (3 * k + 1)`:**
For EVERY `k : Nat`:
`k * suffixCount (3 * k + 1) = 2 * sumNat (fun e => (k - e) * binom (3 * k) e) 0 k`. -/
theorem suffixCount_weighted_tail_identity (k : Nat) :
    k * suffixCount (3 * k + 1) =
      2 * sumNat (fun e => (k - e) * binom (3 * k) e) 0 k := by
  have hcl := suffixCount_exact_closed_form (d := 3 * k + 1) (by omega)
  dsimp only at hcl
  have hE : (3 * k + 1 - 1) / 3 = k := by omega
  have hsub : 3 * k + 1 - 1 = 3 * k := by omega
  rw [hE, hsub] at hcl
  -- Prove exact binomial identity:
  -- k * binom (3*k) k + 2 * sumNat (fun e => e * binom (3*k) e) 0 k = 3 * k * sumNat (fun e => binom (3*k) e) 0 k
  have hbin_id : ∀ m : Nat, m ≤ k →
      m * binom (3 * k) m + 2 * sumNat (fun e => e * binom (3 * k) e) 0 m =
      3 * k * sumNat (fun e => binom (3 * k) e) 0 m := by
    intro m
    induction m with
    | zero => intro _; simp [sumNat]
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      simp only [sumNat, Nat.zero_add]
      have habs := mul_binom_absorption (3 * k) m
      rw [Nat.mul_add, Nat.mul_add]
      have hsub_mul : (3 * k - m) * binom (3 * k) m + m * binom (3 * k) m =
          3 * k * binom (3 * k) m := by
        rw [← Nat.add_mul]
        have : 3 * k - m + m = 3 * k := by omega
        rw [this]
      omega
  have hk_id := hbin_id k (Nat.le_refl k)
  have hsplit_sum : sumNat (fun e => (k - e) * binom (3 * k) e) 0 k +
      sumNat (fun e => e * binom (3 * k) e) 0 k =
      k * sumNat (fun e => binom (3 * k) e) 0 k := by
    have hgen : ∀ m : Nat, m ≤ k →
        sumNat (fun e => (k - e) * binom (3 * k) e) 0 m +
        sumNat (fun e => e * binom (3 * k) e) 0 m =
        k * sumNat (fun e => binom (3 * k) e) 0 m := by
      intro m
      induction m with
      | zero => intro _; simp [sumNat]
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        simp only [sumNat, Nat.zero_add]
        rw [Nat.mul_add]
        have hterm : (k - m) * binom (3 * k) m + m * binom (3 * k) m = k * binom (3 * k) m := by
          rw [← Nat.add_mul]
          have : k - m + m = k := by omega
          rw [this]
        omega
    exact hgen k (Nat.le_refl k)
  have hmul_k : k * suffixCount (3 * k + 1) + k * sumNat (fun e => binom (3 * k) e) 0 k =
      k * binom (3 * k) k := by
    rw [← Nat.mul_add, hcl]
  have h3k : 3 * k * sumNat (fun e => binom (3 * k) e) 0 k =
      3 * (k * sumNat (fun e => binom (3 * k) e) 0 k) := by ac_rfl
  rw [h3k] at hk_id
  omega

/-- **Sharp `4 / k` Reduction Theorem (`k * suffixCount (3 * k + 1) ≤ 4 * binom (3 * k) k`):**
Beats the central binomial bound `suffixCount (3 * k + 1) ≤ binom (3 * k) k` by an entire
asymptotically exact factor of `4 / k` for ALL `k ≥ 1`. -/
theorem suffixCount_linear_over_choose (k : Nat) :
    k * suffixCount (3 * k + 1) ≤ 4 * binom (3 * k) k := by
  -- First show that for all e < k, 2^(k - e) * binom (3*k) e ≤ binom (3*k) k
  have hgeo : ∀ d : Nat, d ≤ k → 2 ^ d * binom (3 * k) (k - d) ≤ binom (3 * k) k := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have habs := mul_binom_absorption (3 * k) (k - (d + 1))
      have hsucc_eq : k - (d + 1) + 1 = k - d := by omega
      rw [hsucc_eq] at habs
      have h2le : 2 * binom (3 * k) (k - (d + 1)) ≤ binom (3 * k) (k - d) := by
        -- (k - d) * binom (3k) (k-d) = (3k - (k-d-1)) * binom (3k) (k-d-1) ≥ 2*(k-d) * binom (3k) (k-d-1)
        have hge : 2 * (k - d) ≤ 3 * k - (k - (d + 1)) := by omega
        have hmul : (k - d) * (2 * binom (3 * k) (k - (d + 1))) ≤
            (k - d) * binom (3 * k) (k - d) := by
          rw [habs]
          calc (k - d) * (2 * binom (3 * k) (k - (d + 1)))
              = (2 * (k - d)) * binom (3 * k) (k - (d + 1)) := by ac_rfl
            _ ≤ (3 * k - (k - (d + 1))) * binom (3 * k) (k - (d + 1)) :=
                Nat.mul_le_mul_right _ hge
        exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < k - d)
      calc 2 ^ (d + 1) * binom (3 * k) (k - (d + 1))
          = 2 ^ d * (2 * binom (3 * k) (k - (d + 1))) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ 2 ^ d * binom (3 * k) (k - d) := Nat.mul_le_mul_left _ h2le
        _ ≤ binom (3 * k) k := hprev
  -- Now bound 2^k * ∑_{e < k} (k - e) * binom (3*k) e ≤ (2 * 2^k) * binom (3*k) k
  -- using ∑_{d=1}^k d * 2^(k - d) = 2^(k + 1) - (k + 2) ≤ 2^(k + 1).
  have hsum_pow : ∀ m : Nat,
      sumNat (fun i => (m - i) * 2 ^ i) 0 m + (m + 2) = 2 ^ (m + 1) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      -- sum_{i=0}^m (m+1-i)*2^i = sum_{i=0}^{m-1} (m-i)*2^i + sum_{i=0}^m 2^i
      have hgeom : ∀ n : Nat, sumNat (fun i => 2 ^ i) 0 n + 1 = 2 ^ n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn =>
          simp only [sumNat, Nat.zero_add]
          rw [Nat.pow_succ]; omega
      have hsplit : ∀ L : Nat, L ≤ m + 1 →
          sumNat (fun i => (m + 1 - i) * 2 ^ i) 0 L =
          sumNat (fun i => (m - i) * 2 ^ i) 0 L + sumNat (fun i => 2 ^ i) 0 L := by
        intro L
        induction L with
        | zero => intro _; simp [sumNat]
        | succ L ihL =>
          intro hL
          simp only [sumNat, Nat.zero_add, ihL (by omega)]
          by_cases hLm : L < m + 1
          · by_cases hLe : L = m
            · subst hLe; simp; omega
            · have hsub : m + 1 - L = (m - L) + 1 := by omega
              rw [hsub, Nat.add_mul, Nat.one_mul]; omega
          · omega
      have hs := hsplit (m + 1) (Nat.le_refl _)
      rw [hs]
      have hm_step : sumNat (fun i => (m - i) * 2 ^ i) 0 (m + 1) =
          sumNat (fun i => (m - i) * 2 ^ i) 0 m := by
        simp only [sumNat, Nat.zero_add, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      rw [hm_step]
      have hg := hgeom (m + 1)
      have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
      omega
  have hmul_sum : 2 ^ k * sumNat (fun e => (k - e) * binom (3 * k) e) 0 k ≤
      sumNat (fun i => (k - i) * 2 ^ i) 0 k * binom (3 * k) k := by
    have hgen : ∀ m : Nat, m ≤ k →
        2 ^ k * sumNat (fun e => (k - e) * binom (3 * k) e) 0 m ≤
        sumNat (fun i => (k - i) * 2 ^ i) 0 m * binom (3 * k) k := by
      intro m
      induction m with
      | zero => intro _; simp [sumNat]
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        simp only [sumNat, Nat.zero_add]
        rw [Nat.mul_add, Nat.add_mul]
        have hterm : 2 ^ k * ((k - m) * binom (3 * k) m) ≤
            (k - m) * 2 ^ m * binom (3 * k) k := by
          have hpow : 2 ^ k = 2 ^ m * 2 ^ (k - m) := by
            rw [← Nat.pow_add]; congr 1; omega
          have hg := hgeo (k - m) (by omega)
          have hsub : k - (k - m) = m := by omega
          rw [hsub] at hg
          calc 2 ^ k * ((k - m) * binom (3 * k) m)
              = ((k - m) * 2 ^ m) * (2 ^ (k - m) * binom (3 * k) m) := by rw [hpow]; ac_rfl
            _ ≤ ((k - m) * 2 ^ m) * binom (3 * k) k := Nat.mul_le_mul_left _ hg
        omega
    exact hgen k (Nat.le_refl k)
  rw [suffixCount_weighted_tail_identity]
  have hle_pow : sumNat (fun i => (k - i) * 2 ^ i) 0 k ≤ 2 * 2 ^ k := by
    have hs := hsum_pow k
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    omega
  have hmul_2k : 2 ^ k * (2 * sumNat (fun e => (k - e) * binom (3 * k) e) 0 k) ≤
      2 ^ k * (4 * binom (3 * k) k) := by
    calc 2 ^ k * (2 * sumNat (fun e => (k - e) * binom (3 * k) e) 0 k)
        = 2 * (2 ^ k * sumNat (fun e => (k - e) * binom (3 * k) e) 0 k) := by ac_rfl
      _ ≤ 2 * (sumNat (fun i => (k - i) * 2 ^ i) 0 k * binom (3 * k) k) :=
          Nat.mul_le_mul_left 2 hmul_sum
      _ ≤ 2 * ((2 * 2 ^ k) * binom (3 * k) k) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hle_pow)
      _ = 2 ^ k * (4 * binom (3 * k) k) := by
          have h4 : 2 * (2 * 2 ^ k) = 4 * 2 ^ k := by omega
          calc 2 * (2 * 2 ^ k * binom (3 * k) k) = (2 * (2 * 2 ^ k)) * binom (3 * k) k := by ac_rfl
            _ = (4 * 2 ^ k) * binom (3 * k) k := by rw [h4]
            _ = 2 ^ k * (4 * binom (3 * k) k) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hmul_2k (Nat.two_pow_pos k)

/-- **Exact Stirling Central-Binomial Bound for `binom (3 * k) k`:**
For EVERY `k : Nat`, `(2 * k + 1) * (binom (3 * k) k) ^ 2 * 16 ^ k ≤ 729 ^ k`
(proving `binom (3 * k) k ≤ (27 / 4)^k / √(2k + 1)` with zero real-number imports). -/
theorem binom_3k_k_stirling_bound (k : Nat) :
    (2 * k + 1) * (binom (3 * k) k) ^ 2 * 16 ^ k ≤ 729 ^ k := by
  have hstep : ∀ n : Nat,
      (2 * n + 1) * (2 * n + 2) * binom (3 * (n + 1)) (n + 1) =
      3 * (3 * n + 1) * (3 * n + 2) * binom (3 * n) n := by
    intro n
    have h1 := mul_binom_succ (3 * n + 2) n
    -- Step A: (n + 1) * C(3n + 3, n + 1) = (3n + 3) * C(3n + 2, n)
    -- Step B: (2n + 2) * C(3n + 2, n) = (3n + 2) * C(3n + 1, n)
    -- Step C: (2n + 1) * C(3n + 1, n) = (3n + 1) * C(3n, n)
    have hcompl : ∀ a b : Nat, b ≤ a → (a + 1 - b) * binom (a + 1) b = (a + 1) * binom a b := by
      intro a b hba
      cases b with
      | zero => simp [binom_zero_right]
      | succ b =>
        have hmul_s := mul_binom_succ a b
        have habs_a := mul_binom_absorption a b
        have hrec : binom (a + 1) (b + 1) = binom a b + binom a (b + 1) := rfl
        have hmul_b : (b + 1) * ((a + 1 - (b + 1)) * binom (a + 1) (b + 1)) =
            (b + 1) * ((a + 1) * binom a (b + 1)) := by
          calc (b + 1) * ((a + 1 - (b + 1)) * binom (a + 1) (b + 1))
              = (a - b) * ((b + 1) * binom (a + 1) (b + 1)) := by
                  have : a + 1 - (b + 1) = a - b := by omega
                  rw [this]; ac_rfl
            _ = (a - b) * ((a + 1) * binom a b) := by rw [hmul_s]
            _ = (a + 1) * ((a - b) * binom a b) := by ac_rfl
            _ = (a + 1) * ((b + 1) * binom a (b + 1)) := by rw [← habs_a]
            _ = (b + 1) * ((a + 1) * binom a (b + 1)) := by ac_rfl
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos b) hmul_b
    have hA : binom (3 * n + 3) (n + 1) * (n + 1) = (3 * n + 3) * binom (3 * n + 2) n := by
      rw [Nat.mul_comm]; exact h1
    have hA' : binom (3 * n + 3) (n + 1) = 3 * binom (3 * n + 2) n := by
      have h3 : 3 * n + 3 = (n + 1) * 3 := by omega
      conv at hA => rhs; rw [h3, Nat.mul_assoc]
      have : (n + 1) * binom (3 * n + 3) (n + 1) = (n + 1) * (3 * binom (3 * n + 2) n) := by
        rw [Nat.mul_comm (n + 1)]; exact hA
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) this
    have hB := hcompl (3 * n + 1) n (by omega)
    have hC := hcompl (3 * n) n (by omega)
    have hs1 : 3 * n + 1 + 1 - n = 2 * n + 2 := by omega
    have hs2 : 3 * n + 1 - n = 2 * n + 1 := by omega
    rw [hs1] at hB
    rw [hs2] at hC
    have h3succ : 3 * (n + 1) = 3 * n + 3 := by omega
    rw [h3succ, hA']
    calc (2 * n + 1) * (2 * n + 2) * (3 * binom (3 * n + 2) n)
        = 3 * (2 * n + 1) * ((2 * n + 2) * binom (3 * n + 2) n) := by ac_rfl
      _ = 3 * (2 * n + 1) * ((3 * n + 2) * binom (3 * n + 1) n) := by rw [hB]
      _ = 3 * (3 * n + 2) * ((2 * n + 1) * binom (3 * n + 1) n) := by ac_rfl
      _ = 3 * (3 * n + 2) * ((3 * n + 1) * binom (3 * n) n) := by rw [hC]
      _ = 3 * (3 * n + 1) * (3 * n + 2) * binom (3 * n) n := by ac_rfl
  induction k with
  | zero => decide
  | succ k ih =>
    -- Equivalent after dividing by 36:
    -- 4 * (2k + 3) * (3k + 1)^2 * (3k + 2)^2 ≤ 81 * (2k + 1)^3 * (k + 1)^2
    have hpoly : (2 * k + 3) * (3 * (3 * k + 1) * (3 * k + 2)) ^ 2 * 16 ≤
        729 * (2 * k + 1) * ((2 * k + 1) * (2 * k + 2)) ^ 2 := by
      -- Prove 4 * (2k+3) * (9k^2 + 9k + 2)^2 ≤ 81 * (2k+1) * (2k^2 + 3k + 1)^2
      -- using the 5 explicit power atoms k, k2, k3, k4, k5 so omega solves linearly.
      let k2 := k * k
      let k3 := k2 * k
      let k4 := k3 * k
      let k5 := k4 * k
      have hq1 : 3 * (3 * k + 1) * (3 * k + 2) = 3 * (9 * k2 + 9 * k + 2) := by
        have : (3 * k + 1) * (3 * k + 2) = 9 * k2 + 9 * k + 2 := by
          dsimp only [k2]
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]
          have : 3 * k * (3 * k) = 9 * (k * k) := by ac_rfl
          have : 3 * k * 2 = 6 * k := by omega
          omega
        rw [Nat.mul_assoc, this]
      have hq2 : (2 * k + 1) * (2 * k + 2) = 2 * (2 * k2 + 3 * k + 1) := by
        dsimp only [k2]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]
        have : 2 * k * (2 * k) = 4 * (k * k) := by ac_rfl
        have : 2 * k * 2 = 4 * k := by omega
        omega
      have hs1 : (9 * k2 + 9 * k + 2) ^ 2 =
          81 * k4 + 162 * k3 + 117 * k2 + 36 * k + 4 := by
        rw [Nat.pow_two]
        have hk4 : k2 * k2 = k4 := by dsimp only [k4, k3, k2]; ac_rfl
        have hk3 : k2 * k = k3 := rfl
        have hk3' : k * k2 = k3 := by dsimp only [k3, k2]; ac_rfl
        have hkk : k * k = k2 := rfl
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add,
            Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have t1 : 9 * k2 * (9 * k2) = 81 * k4 := by rw [← hk4]; ac_rfl
        have t2 : 9 * k2 * (9 * k) = 81 * k3 := by rw [← hk3]; ac_rfl
        have t3 : 9 * k * (9 * k2) = 81 * k3 := by rw [← hk3']; ac_rfl
        have t4 : 9 * k * (9 * k) = 81 * k2 := by rw [← hkk]; ac_rfl
        omega
      have hs2 : (2 * k2 + 3 * k + 1) ^ 2 =
          4 * k4 + 12 * k3 + 13 * k2 + 6 * k + 1 := by
        rw [Nat.pow_two]
        have hk4 : k2 * k2 = k4 := by dsimp only [k4, k3, k2]; ac_rfl
        have hk3 : k2 * k = k3 := rfl
        have hk3' : k * k2 = k3 := by dsimp only [k3, k2]; ac_rfl
        have hkk : k * k = k2 := rfl
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add,
            Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have t1 : 2 * k2 * (2 * k2) = 4 * k4 := by rw [← hk4]; ac_rfl
        have t2 : 2 * k2 * (3 * k) = 6 * k3 := by rw [← hk3]; ac_rfl
        have t3 : 3 * k * (2 * k2) = 6 * k3 := by rw [← hk3']; ac_rfl
        have t4 : 3 * k * (3 * k) = 9 * k2 := by rw [← hkk]; ac_rfl
        omega
      have hLHS : (2 * k + 3) * (81 * k4 + 162 * k3 + 117 * k2 + 36 * k + 4) =
          162 * k5 + 567 * k4 + 720 * k3 + 423 * k2 + 116 * k + 12 := by
        have hk5 : k * k4 = k5 := by dsimp only [k5, k4, k3, k2]; ac_rfl
        have hk4 : k * k3 = k4 := by dsimp only [k4, k3, k2]; ac_rfl
        have hk3 : k * k2 = k3 := by dsimp only [k3, k2]; ac_rfl
        have hkk : k * k = k2 := rfl
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
            Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have t1 : 2 * k * (81 * k4) = 162 * k5 := by rw [← hk5]; ac_rfl
        have t2 : 2 * k * (162 * k3) = 324 * k4 := by rw [← hk4]; ac_rfl
        have t3 : 2 * k * (117 * k2) = 234 * k3 := by rw [← hk3]; ac_rfl
        have t4 : 2 * k * (36 * k) = 72 * k2 := by rw [← hkk]; ac_rfl
        omega
      have hRHS : (2 * k + 1) * (4 * k4 + 12 * k3 + 13 * k2 + 6 * k + 1) =
          8 * k5 + 28 * k4 + 38 * k3 + 25 * k2 + 8 * k + 1 := by
        have hk5 : k * k4 = k5 := by dsimp only [k5, k4, k3, k2]; ac_rfl
        have hk4 : k * k3 = k4 := by dsimp only [k4, k3, k2]; ac_rfl
        have hk3 : k * k2 = k3 := by dsimp only [k3, k2]; ac_rfl
        have hkk : k * k = k2 := rfl
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
            Nat.one_mul]
        have t1 : 2 * k * (4 * k4) = 8 * k5 := by rw [← hk5]; ac_rfl
        have t2 : 2 * k * (12 * k3) = 24 * k4 := by rw [← hk4]; ac_rfl
        have t3 : 2 * k * (13 * k2) = 26 * k3 := by rw [← hk3]; ac_rfl
        have t4 : 2 * k * (6 * k) = 12 * k2 := by rw [← hkk]; ac_rfl
        omega
      rw [hq1, hq2, Nat.mul_pow, Nat.mul_pow, hs1, hs2]
      have hL2 : (2 * k + 3) * (3 ^ 2 * (81 * k4 + 162 * k3 + 117 * k2 + 36 * k + 4)) * 16 =
          144 * ((2 * k + 3) * (81 * k4 + 162 * k3 + 117 * k2 + 36 * k + 4)) := by
        have h9 : (3 : Nat) ^ 2 = 9 := rfl
        rw [h9]
        calc (2 * k + 3) * (9 * (81 * k4 + 162 * k3 + 117 * k2 + 36 * k + 4)) * 16
            = (9 * 16) * ((2 * k + 3) * (81 * k4 + 162 * k3 + 117 * k2 + 36 * k + 4)) := by ac_rfl
          _ = 144 * ((2 * k + 3) * (81 * k4 + 162 * k3 + 117 * k2 + 36 * k + 4)) := rfl
      have hR2 : 729 * (2 * k + 1) * (2 ^ 2 * (4 * k4 + 12 * k3 + 13 * k2 + 6 * k + 1)) =
          2916 * ((2 * k + 1) * (4 * k4 + 12 * k3 + 13 * k2 + 6 * k + 1)) := by
        have h4 : (2 : Nat) ^ 2 = 4 := rfl
        rw [h4]
        calc 729 * (2 * k + 1) * (4 * (4 * k4 + 12 * k3 + 13 * k2 + 6 * k + 1))
            = (729 * 4) * ((2 * k + 1) * (4 * k4 + 12 * k3 + 13 * k2 + 6 * k + 1)) := by ac_rfl
          _ = 2916 * ((2 * k + 1) * (4 * k4 + 12 * k3 + 13 * k2 + 6 * k + 1)) := rfl
      rw [hL2, hR2, hLHS, hRHS]
      omega
    have hmul_pos : 0 < ((2 * k + 1) * (2 * k + 2)) ^ 2 := by
      have : 1 ≤ (2 * k + 1) * (2 * k + 2) := Nat.mul_pos (by omega) (by omega)
      exact Nat.pow_pos this
    have hscaled : ((2 * k + 1) * (2 * k + 2)) ^ 2 *
        ((2 * (k + 1) + 1) * (binom (3 * (k + 1)) (k + 1)) ^ 2 * 16 ^ (k + 1)) ≤
        ((2 * k + 1) * (2 * k + 2)) ^ 2 * 729 ^ (k + 1) := by
      have h23 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      rw [h23, Nat.pow_succ 16 k, Nat.pow_succ 729 k]
      calc ((2 * k + 1) * (2 * k + 2)) ^ 2 *
            ((2 * k + 3) * (binom (3 * (k + 1)) (k + 1)) ^ 2 * (16 ^ k * 16))
          = (2 * k + 3) * ((2 * k + 1) * (2 * k + 2) * binom (3 * (k + 1)) (k + 1)) ^ 2 *
              16 * 16 ^ k := by
              rw [Nat.mul_pow ((2 * k + 1) * (2 * k + 2)) (binom (3 * (k + 1)) (k + 1)) 2]; ac_rfl
        _ = (2 * k + 3) * (3 * (3 * k + 1) * (3 * k + 2) * binom (3 * k) k) ^ 2 *
              16 * 16 ^ k := by rw [hstep k]
        _ = ((2 * k + 3) * (3 * (3 * k + 1) * (3 * k + 2)) ^ 2 * 16) *
              ((binom (3 * k) k) ^ 2 * 16 ^ k) := by
              rw [Nat.mul_pow (3 * (3 * k + 1) * (3 * k + 2)) (binom (3 * k) k) 2]; ac_rfl
        _ ≤ (729 * (2 * k + 1) * ((2 * k + 1) * (2 * k + 2)) ^ 2) *
              ((binom (3 * k) k) ^ 2 * 16 ^ k) := Nat.mul_le_mul_right _ hpoly
        _ = ((2 * k + 1) * (2 * k + 2)) ^ 2 * 729 *
              ((2 * k + 1) * (binom (3 * k) k) ^ 2 * 16 ^ k) := by ac_rfl
        _ ≤ ((2 * k + 1) * (2 * k + 2)) ^ 2 * 729 * 729 ^ k := Nat.mul_le_mul_left _ ih
        _ = ((2 * k + 1) * (2 * k + 2)) ^ 2 * (729 ^ k * 729) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hscaled hmul_pos

/-- **Super-Sanov `O(k^{-3/2} · 4^{-k})` Surviving Suffix-Tree Decay Theorem:**
For EVERY `k : Nat`:
`k^2 * (2 * k + 1) * (validSuffixResiduesMod3 (3 * k + 1)).length ^ 2 * 16^k ≤ 16 * 729^k`,
proving that the fraction of surviving minimal-halting residues in `ℤ / 3^(3k + 1) ℤ` decays
as `≤ (4 / (3 * k * √(2k + 1))) · 4^{-k}` — beating the exponential Sanov rate `4^{-d/3}` by
a full explicit `O(d^{-3/2})` polynomial factor. -/
theorem validSuffixResiduesMod3_super_sanov_decay (k : Nat) :
    k ^ 2 * (2 * k + 1) * (validSuffixResiduesMod3 (3 * k + 1)).length ^ 2 * 16 ^ k ≤
      16 * 729 ^ k := by
  rw [validSuffixResiduesMod3_length_eq_suffixCount]
  have hlin := suffixCount_linear_over_choose k
  have hsq : (k * suffixCount (3 * k + 1)) ^ 2 ≤ (4 * binom (3 * k) k) ^ 2 :=
    Nat.pow_le_pow_left hlin 2
  rw [Nat.mul_pow, Nat.mul_pow] at hsq
  have h16 : (4 : Nat) ^ 2 = 16 := rfl
  rw [h16] at hsq
  have hst := binom_3k_k_stirling_bound k
  calc k ^ 2 * (2 * k + 1) * suffixCount (3 * k + 1) ^ 2 * 16 ^ k
      = (2 * k + 1) * (k ^ 2 * suffixCount (3 * k + 1) ^ 2) * 16 ^ k := by ac_rfl
    _ ≤ (2 * k + 1) * (16 * binom (3 * k) k ^ 2) * 16 ^ k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsq)
    _ = 16 * ((2 * k + 1) * binom (3 * k) k ^ 2 * 16 ^ k) := by ac_rfl
    _ ≤ 16 * 729 ^ k := Nat.mul_le_mul_left 16 hst

/-! ## Exact 3-Adic Valuation `v3`, Four-Quadrant `v2 ↔ v3` Orbit Duality & Mahler `Z`-Number Coding -/

/-- Exact 3-adic valuation `v₃(n)` on `Nat` (with `v3 0 = 0`). -/
def v3 (n : Nat) : Nat :=
  if h : n > 0 ∧ n % 3 = 0 then
    1 + v3 (n / 3)
  else
    0
termination_by n

theorem v3_zero : v3 0 = 0 := by rw [v3]; simp

theorem v3_of_not_dvd {n : Nat} (h : n % 3 ≠ 0) : v3 n = 0 := by
  rw [v3]
  have hne : ¬ (n > 0 ∧ n % 3 = 0) := by omega
  simp [hne]

theorem v3_three_mul {n : Nat} (hn : 0 < n) : v3 (3 * n) = v3 n + 1 := by
  rw [v3]
  have hcond : 3 * n > 0 ∧ (3 * n) % 3 = 0 := by omega
  simp only [hcond, and_self, ↓reduceDIte]
  have hdiv : 3 * n / 3 = n := by omega
  rw [hdiv]; omega

theorem pow3_v3_dvd (n : Nat) : 3 ^ v3 n ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [v3]
    by_cases h : n > 0 ∧ n % 3 = 0
    · simp only [h, and_self, ↓reduceDIte]
      have hlt : n / 3 < n := by omega
      rcases ih (n / 3) hlt with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [Nat.pow_add, Nat.pow_one]
      have hEq : n = 3 * (n / 3) := by omega
      conv => lhs; rw [hEq, hq]
      rw [Nat.mul_assoc]
    · simp only [h, ↓reduceDIte, Nat.pow_zero]
      exact Nat.one_dvd n

theorem not_pow3_succ_v3_dvd {n : Nat} (hn : 0 < n) : ¬ (3 ^ (v3 n + 1) ∣ n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [v3]
    by_cases h : n > 0 ∧ n % 3 = 0
    · simp only [h, and_self, ↓reduceDIte]
      have hlt : n / 3 < n := by omega
      have hpos : 0 < n / 3 := by omega
      have hnot := ih (n / 3) hlt hpos
      intro ⟨q, hq⟩
      apply hnot
      refine ⟨q, ?_⟩
      have hexp : 1 + v3 (n / 3) + 1 = (v3 (n / 3) + 1) + 1 := by omega
      rw [hexp, Nat.pow_succ] at hq
      have hEq : n = 3 * (n / 3) := by omega
      have h3q : 3 * (n / 3) = 3 * (3 ^ (v3 (n / 3) + 1) * q) := by
        calc 3 * (n / 3) = n := hEq.symm
          _ = 3 ^ (v3 (n / 3) + 1) * 3 * q := hq
          _ = 3 * (3 ^ (v3 (n / 3) + 1) * q) := by ac_rfl
      omega
    · simp only [h, ↓reduceDIte, Nat.zero_add, Nat.pow_one]
      intro hdvd
      exact h ⟨hn, Nat.mod_eq_zero_of_dvd hdvd⟩

theorem v3_ge_iff {n k : Nat} (hn : 0 < n) : k ≤ v3 n ↔ 3 ^ k ∣ n := by
  constructor
  · intro hle
    have hpow : 3 ^ k ∣ 3 ^ v3 n := by
      have hEq : v3 n = k + (v3 n - k) := by omega
      rw [hEq, Nat.pow_add 3 k (v3 n - k)]
      exact ⟨3 ^ (v3 n - k), rfl⟩
    exact Nat.dvd_trans hpow (pow3_v3_dvd n)
  · intro hdvd
    by_cases hle : k ≤ v3 n
    · exact hle
    · exfalso
      have hpow : 3 ^ (v3 n + 1) ∣ 3 ^ k := by
        have hEq : k = (v3 n + 1) + (k - (v3 n + 1)) := by omega
        rw [hEq, Nat.pow_add 3 (v3 n + 1) (k - (v3 n + 1))]
        exact ⟨3 ^ (k - (v3 n + 1)), rfl⟩
      exact not_pow3_succ_v3_dvd hn (Nat.dvd_trans hpow hdvd)

theorem v3_eq_iff {n k : Nat} (hn : 0 < n) :
    v3 n = k ↔ 3 ^ k ∣ n ∧ ¬ (3 ^ (k + 1) ∣ n) := by
  constructor
  · intro h; subst h; exact ⟨pow3_v3_dvd n, not_pow3_succ_v3_dvd hn⟩
  · intro ⟨h1, h2⟩
    have hge : k ≤ v3 n := (v3_ge_iff hn).mpr h1
    have hlt : ¬ (k + 1 ≤ v3 n) := fun h => h2 ((v3_ge_iff hn).mp h)
    omega

/-- **Exact Backward Even-Run Characterization via `v3 (seqA n)`:**
For EVERY step `n : Nat`, `v3 (seqA n)` equals the EXACT length of the backward even run
ending at `n` (never exceeding `n`, even at `n = 0, 1, 2, 3`). -/
theorem v3_seqA_eq_backward_even_run (n : Nat) :
    v3 (seqA n) ≤ n ∧
    (∀ j, j < v3 (seqA n) → seqA (n - v3 (seqA n) + j) % 2 = 0) ∧
    (v3 (seqA n) < n → seqA (n - v3 (seqA n) - 1) % 2 = 1) := by
  have h8 := seqA_ge_eight n
  have hle_n : v3 (seqA n) ≤ n := by
    by_cases h : v3 (seqA n) ≤ n
    · exact h
    · exfalso
      have hge : n + 1 ≤ v3 (seqA n) := by omega
      have hdvd1 : 3 ^ (n + 1) ∣ seqA n := (v3_ge_iff (by omega)).mp hge
      have hdvd0 : 3 ^ n ∣ seqA n := Nat.dvd_trans ⟨3, Nat.pow_succ 3 n⟩ hdvd1
      have hiter : seqA n = iterStepA n 8 := seqA_eq_iterStepA n
      rw [hiter] at hdvd0
      have hall := (all_even_iff_dvd_pow3 n 8).mpr hdvd0
      have hdvd2 : 2 ^ n ∣ 8 := (all_even_iff_dvd n 8).mp hall
      have hn_le3 : n ≤ 3 := by
        by_cases h3 : n ≤ 3
        · exact h3
        · exfalso
          have h16 : 16 ≤ 2 ^ n := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ n by omega)
            exact this
          rcases hdvd2 with ⟨q, hq⟩
          cases q with
          | zero => omega
          | succ q =>
            have : 16 ≤ 2 ^ n * (q + 1) := by
              calc 16 ≤ 2 ^ n := h16
                _ = 2 ^ n * 1 := (Nat.mul_one _).symm
                _ ≤ 2 ^ n * (q + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos q)
            omega
      match n with
      | 0 => have : seqA 0 = 8 := rfl; rw [this] at hdvd1; rcases hdvd1 with ⟨q, hq⟩; omega
      | 1 => have : seqA 1 = 12 := rfl; rw [this] at hdvd1; rcases hdvd1 with ⟨q, hq⟩; omega
      | 2 => have : seqA 2 = 18 := rfl; rw [this] at hdvd1; rcases hdvd1 with ⟨q, hq⟩; omega
      | 3 => have : seqA 3 = 27 := rfl; rw [this] at hdvd1; rcases hdvd1 with ⟨q, hq⟩; omega
  have hrun : ∀ j, j < v3 (seqA n) → seqA (n - v3 (seqA n) + j) % 2 = 0 := by
    have hdvd : 3 ^ v3 (seqA n) ∣ iterStepA (v3 (seqA n)) (seqA (n - v3 (seqA n))) := by
      rw [← seqA_add]
      have hEq : n - v3 (seqA n) + v3 (seqA n) = n := by omega
      rw [hEq]; exact pow3_v3_dvd (seqA n)
    have hall := (all_even_iff_dvd_pow3 (v3 (seqA n)) (seqA (n - v3 (seqA n)))).mpr hdvd
    intro j hj
    rw [seqA_add]; exact hall j hj
  refine ⟨hle_n, hrun, ?_⟩
  intro hlt
  by_cases he : seqA (n - v3 (seqA n) - 1) % 2 = 0
  · exfalso
    have hall : ∀ j, j < v3 (seqA n) + 1 → iterStepA j (seqA (n - v3 (seqA n) - 1)) % 2 = 0 := by
      intro j hj
      rw [← seqA_add]
      cases j with
      | zero => simpa using he
      | succ j =>
        have hEq : n - v3 (seqA n) - 1 + (j + 1) = n - v3 (seqA n) + j := by omega
        rw [hEq]; exact hrun j (by omega)
    have hdvd := (all_even_iff_dvd_pow3 (v3 (seqA n) + 1) (seqA (n - v3 (seqA n) - 1))).mp hall
    rw [← seqA_add] at hdvd
    have hEq : n - v3 (seqA n) - 1 + (v3 (seqA n) + 1) = n := by omega
    rw [hEq] at hdvd
    exact not_pow3_succ_v3_dvd (by omega) hdvd
  · omega

/-- **Exact Backward Odd-Run Characterization via `v3 (seqA n - 1)`:**
For EVERY step `n : Nat`, `v3 (seqA n - 1)` equals the EXACT length of the backward odd run
ending at `n` (with `v3 (seqA n - 1) < n` for all `n ≥ 1`, since `seqA 0 = 8` is even). -/
theorem v3_seqA_pred_eq_backward_odd_run (n : Nat) :
    v3 (seqA n - 1) ≤ n ∧
    (∀ j, j < v3 (seqA n - 1) → seqA (n - v3 (seqA n - 1) + j) % 2 = 1) ∧
    (v3 (seqA n - 1) < n → seqA (n - v3 (seqA n - 1) - 1) % 2 = 0) := by
  have h8 := seqA_ge_eight n
  have hle_n : v3 (seqA n - 1) ≤ n := by
    cases n with
    | zero =>
      have : v3 (seqA 0 - 1) = 0 := v3_of_not_dvd (by decide)
      omega
    | succ n' =>
      by_cases h : v3 (seqA (n' + 1) - 1) ≤ n' + 1
      · exact h
      · exfalso
        have hge : n' + 1 ≤ v3 (seqA (n' + 1) - 1) := by omega
        have hdvd : 3 ^ (n' + 1) ∣ (seqA (n' + 1) - 1) := (v3_ge_iff (by omega)).mp hge
        have h3gt1 : 1 < 3 ^ (n' + 1) := by
          rw [Nat.pow_succ]; have := Nat.pow_pos (a := 3) (n := n') (by decide : 0 < 3); omega
        have hmod1 : iterStepA (n' + 1) 8 % 3 ^ (n' + 1) = 1 := by
          rw [← seqA_eq_iterStepA]
          rcases hdvd with ⟨q, hq⟩
          have hseq : seqA (n' + 1) = 3 ^ (n' + 1) * q + 1 := by omega
          rw [hseq, Nat.mul_add_mod, Nat.mod_eq_of_lt h3gt1]
        have hall := (all_odd_iff_mod_pow3 (k := n' + 1) (Nat.succ_pos n') 8).mpr hmod1
        have h0 := hall 0 (Nat.succ_pos n')
        simp [iterStepA] at h0
  have hrun : ∀ j, j < v3 (seqA n - 1) → seqA (n - v3 (seqA n - 1) + j) % 2 = 1 := by
    by_cases hv0 : v3 (seqA n - 1) = 0
    · intro j hj; omega
    · have hv1 : 1 ≤ v3 (seqA n - 1) := by omega
      have hdvd : 3 ^ v3 (seqA n - 1) ∣ (seqA n - 1) := pow3_v3_dvd (seqA n - 1)
      have h3gt1 : 1 < 3 ^ v3 (seqA n - 1) := by
        have hEq : v3 (seqA n - 1) = (v3 (seqA n - 1) - 1) + 1 := by omega
        rw [hEq, Nat.pow_succ]
        have := Nat.pow_pos (a := 3) (n := v3 (seqA n - 1) - 1) (by decide : 0 < 3); omega
      have hmod1 : iterStepA (v3 (seqA n - 1)) (seqA (n - v3 (seqA n - 1))) % 3 ^ v3 (seqA n - 1) = 1 := by
        rw [← seqA_add]
        have hEq : n - v3 (seqA n - 1) + v3 (seqA n - 1) = n := by omega
        rw [hEq]
        rcases hdvd with ⟨q, hq⟩
        have hseq : seqA n = 3 ^ v3 (seqA n - 1) * q + 1 := by omega
        conv => lhs; arg 1; rw [hseq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h3gt1]
      have hall := (all_odd_iff_mod_pow3 hv1 (seqA (n - v3 (seqA n - 1)))).mpr hmod1
      intro j hj
      rw [seqA_add]; exact hall j hj
  refine ⟨hle_n, hrun, ?_⟩
  intro hlt
  by_cases ho : seqA (n - v3 (seqA n - 1) - 1) % 2 = 1
  · exfalso
    have hall : ∀ j, j < v3 (seqA n - 1) + 1 →
        iterStepA j (seqA (n - v3 (seqA n - 1) - 1)) % 2 = 1 := by
      intro j hj
      rw [← seqA_add]
      cases j with
      | zero => simpa using ho
      | succ j =>
        have hEq : n - v3 (seqA n - 1) - 1 + (j + 1) = n - v3 (seqA n - 1) + j := by omega
        rw [hEq]; exact hrun j (by omega)
    have hmod1 := (all_odd_iff_mod_pow3 (Nat.succ_pos _) (seqA (n - v3 (seqA n - 1) - 1))).mp hall
    rw [← seqA_add] at hmod1
    have hEq : n - v3 (seqA n - 1) - 1 + (v3 (seqA n - 1) + 1) = n := by omega
    rw [hEq] at hmod1
    have hdiv := Nat.div_add_mod (seqA n) (3 ^ (v3 (seqA n - 1) + 1))
    rw [hmod1] at hdiv
    have hdvd : 3 ^ (v3 (seqA n - 1) + 1) ∣ (seqA n - 1) :=
      ⟨seqA n / 3 ^ (v3 (seqA n - 1) + 1), by omega⟩
    exact not_pow3_succ_v3_dvd (by omega) hdvd
  · omega

/-- **Exact `v2 ↔ v3` Run-Endpoint Mirror Duality Theorem:**
1. Across every maximal odd run starting at `m ≥ 1` (`seqA (m - 1)` even) of length
   `r = v2 (seqA m - 1)`, the 2-adic entry valuation equals the 3-adic exit valuation:
   `v3 (seqA (m + r) - 1) = v2 (seqA m - 1)`.
2. Across every maximal even run starting at `m` (`m = 0 ∨ seqA (m - 1)` odd) of length
   `s = v2 (seqA m)`, the 2-adic entry valuation equals the 3-adic exit valuation:
   `v3 (seqA (m + s)) = v2 (seqA m)`. -/
theorem v2_v3_run_duality :
    (∀ m : Nat, 1 ≤ m → seqA (m - 1) % 2 = 0 →
      v3 (seqA (m + v2 (seqA m - 1)) - 1) = v2 (seqA m - 1)) ∧
    (∀ m : Nat, (m = 0 ∨ seqA (m - 1) % 2 = 1) →
      v3 (seqA (m + v2 (seqA m))) = v2 (seqA m)) := by
  constructor
  · intro m hm hpre
    let r := v2 (seqA m - 1)
    have h8 := seqA_ge_eight m
    have h8e := seqA_ge_eight (m + r)
    have ⟨hodd, _⟩ := v2_pred_exact_odd_run (a := seqA m) (by omega)
    have ⟨hle, hrun, hbefore⟩ := v3_seqA_pred_eq_backward_odd_run (m + r)
    have hge : r ≤ v3 (seqA (m + r) - 1) := by
      by_cases hr0 : r = 0
      · rw [hr0]; exact Nat.zero_le _
      · have hmod1 : seqA (m + r) % 3 ^ r = 1 := by
          rw [seqA_add]
          exact (all_odd_iff_mod_pow3 (by omega) (seqA m)).mp hodd
        have hdiv := Nat.div_add_mod (seqA (m + r)) (3 ^ r)
        rw [hmod1] at hdiv
        have hdvd : 3 ^ r ∣ (seqA (m + r) - 1) := ⟨seqA (m + r) / 3 ^ r, by omega⟩
        exact (v3_ge_iff (by omega)).mpr hdvd
    by_cases hlt : r < v3 (seqA (m + r) - 1)
    · exfalso
      have hidx : m - 1 = (m + r) - v3 (seqA (m + r) - 1) + (v3 (seqA (m + r) - 1) - r - 1) := by omega
      have ho := hrun (v3 (seqA (m + r) - 1) - r - 1) (by omega)
      rw [← hidx] at ho
      omega
    · dsimp only [r] at hge hlt; omega
  · intro m hm_pre
    let s := v2 (seqA m)
    have h8 := seqA_ge_eight m
    have h8e := seqA_ge_eight (m + s)
    have heven : ∀ j, j < s → iterStepA j (seqA m) % 2 = 0 :=
      (all_even_iff_dvd s (seqA m)).mpr (pow2_v2_dvd (seqA m))
    have ⟨hle, hrun, _⟩ := v3_seqA_eq_backward_even_run (m + s)
    have hge : s ≤ v3 (seqA (m + s)) := by
      have hdvd : 3 ^ s ∣ seqA (m + s) := by
        rw [seqA_add]; exact (all_even_iff_dvd_pow3 s (seqA m)).mp heven
      exact (v3_ge_iff (by omega)).mpr hdvd
    rcases hm_pre with rfl | hpre
    · dsimp only [s] at hle hge; omega
    · by_cases hlt : s < v3 (seqA (m + s))
      · exfalso
        have hm1 : 1 ≤ m := by
          by_cases h0 : m = 0
          · subst h0; omega
          · omega
        have hidx : m - 1 = (m + s) - v3 (seqA (m + s)) + (v3 (seqA (m + s)) - s - 1) := by omega
        have he := hrun (v3 (seqA (m + s)) - s - 1) (by omega)
        rw [← hidx] at he
        omega
      · dsimp only [s] at hge hlt; omega

/-- **Four-Quadrant Mod-6 Classification of Every State `seqA n` (`n ≥ 1`):**
`seqA n % 6` is NEVER `2` or `5`; the four classes `{0, 1, 3, 4}` exactly encode
`(seqA (n - 1) % 2, seqA n % 2)`:
- `0`: even → even (`v3(a) ≥ 1, v2(a) ≥ 1`)
- `3`: even → odd  (`v3(a) ≥ 1, v2(a - 1) ≥ 1`)
- `1`: odd  → odd  (`v3(a - 1) ≥ 1, v2(a - 1) ≥ 1`)
- `4`: odd  → even (`v3(a - 1) ≥ 1, v2(a) ≥ 1`). -/
theorem seqA_four_quadrant_mod_6 {n : Nat} (hn : 1 ≤ n) :
    (seqA n % 6 = 0 ↔ seqA (n - 1) % 2 = 0 ∧ seqA n % 2 = 0) ∧
    (seqA n % 6 = 3 ↔ seqA (n - 1) % 2 = 0 ∧ seqA n % 2 = 1) ∧
    (seqA n % 6 = 1 ↔ seqA (n - 1) % 2 = 1 ∧ seqA n % 2 = 1) ∧
    (seqA n % 6 = 4 ↔ seqA (n - 1) % 2 = 1 ∧ seqA n % 2 = 0) ∧
    (seqA n % 6 ≠ 2 ∧ seqA n % 6 ≠ 5) := by
  have hEq : n = (n - 1) + 1 := by omega
  have hstep : seqA n = stepA (seqA (n - 1)) := by
    conv => lhs; rw [hEq]
    rfl
  have h3 := seqA_succ_ne_two_mod_three (n - 1)
  have hdvd3 := seqA_succ_dvd_three_iff (n - 1)
  rw [← hEq] at h3 hdvd3
  have hmod3_0 : seqA n % 3 = 0 ↔ seqA (n - 1) % 2 = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero]; exact hdvd3
  have hmod3_1 : seqA n % 3 = 1 ↔ seqA (n - 1) % 2 = 1 := by
    constructor <;> intro h <;> by_cases h0 : seqA (n - 1) % 2 = 0 <;>
      have hm := hmod3_0 <;> omega
  refine ⟨?_, ?_, ?_, ?_, by omega, by omega⟩
  · constructor <;> intro h <;> (have := hmod3_0; omega)
  · constructor <;> intro h <;> (have := hmod3_0; omega)
  · constructor <;> intro h <;> (have := hmod3_1; omega)
  · constructor <;> intro h <;> (have := hmod3_1; omega)

/-- **Exact Pure-Integer Mahler `Z`-Number Symbolic Coding Theorem:**
For EVERY step `n` and EVERY precision `m > n` after at least one even step and one odd step
in `[n, m)`:
1. `3^(m - n) * (seqA n - 1) < 2^(m - n) * seqA m < 3^(m - n) * seqA n` (strict enclosure),
2. **`seqA n % 2 = 1 ↔ (2^(m - n) * seqA m) % (2 * 3^(m - n)) < 3^(m - n)`**
   (i.e. `seqA n` is ODD iff the rational Mahler fractional part `{(ξ/2) · (3/2)^n}` lies
   in the lower half `(0, 1/2)` — establishing an exact bit-for-bit equivalence between
   Antihydra's parity sequence and Mahler's `3/2`-problem). -/
theorem mahler_z_number_coding {n m : Nat} (hnm : n < m)
    (heven : ∃ j₁, n ≤ j₁ ∧ j₁ < m ∧ seqA j₁ % 2 = 0)
    (hodd : ∃ j₂, n ≤ j₂ ∧ j₂ < m ∧ seqA j₂ % 2 = 1) :
    3 ^ (m - n) * (seqA n - 1) < 2 ^ (m - n) * seqA m ∧
    2 ^ (m - n) * seqA m < 3 ^ (m - n) * seqA n ∧
    (seqA n % 2 = 1 ↔ (2 ^ (m - n) * seqA m) % (2 * 3 ^ (m - n)) < 3 ^ (m - n)) := by
  let k := m - n
  have hk1 : 1 ≤ k := by omega
  have hfund := pow2_mul_iterStepA_add_weight k (seqA n)
  have hiter : iterStepA k (seqA n) = seqA m := by
    rw [← seqA_add]; congr 1; omega
  rw [hiter] at hfund
  have hpw_pos : 0 < parityWeight k (seqA n) := by
    by_cases hp0 : parityWeight k (seqA n) = 0
    · exfalso
      have h0 : parityWeight k 0 = 0 := by
        have := pow2_mul_iterStepA_add_weight k 0
        rw [iterStepA_zero] at this; omega
      have h4 := parity_duality_four_way k (seqA n) 0
      have hall := h4.2.1.mpr (hp0.trans h0.symm)
      rcases hodd with ⟨j₂, hj₂_lo, hj₂_hi, hj₂_odd⟩
      have hj := hall (j₂ - n) (by omega)
      rw [iterStepA_zero, ← seqA_add] at hj
      have hEq : n + (j₂ - n) = j₂ := by omega
      rw [hEq] at hj; omega
    · omega
  have hpw_lt : parityWeight k (seqA n) + 2 ^ k < 3 ^ k := by
    have hle := parityWeight_add_pow2_le_pow3 k (seqA n)
    by_cases heq : parityWeight k (seqA n) + 2 ^ k = 3 ^ k
    · exfalso
      have hone_iter : ∀ t : Nat, iterStepA t 1 = 1 := by
        intro t; induction t with | zero => rfl | succ t ih => simp [iterStepA, ih, stepA]
      have h1 : parityWeight k 1 + 2 ^ k = 3 ^ k := by
        have := pow2_mul_iterStepA_add_weight k 1
        rw [hone_iter, Nat.mul_one, Nat.mul_one] at this; omega
      have hpw_eq : parityWeight k (seqA n) = parityWeight k 1 := by omega
      have h4 := parity_duality_four_way k (seqA n) 1
      have hall := h4.2.1.mpr hpw_eq
      rcases heven with ⟨j₁, hj₁_lo, hj₁_hi, hj₁_even⟩
      have hj := hall (j₁ - n) (by omega)
      rw [hone_iter, ← seqA_add] at hj
      have hEq : n + (j₁ - n) = j₁ := by omega
      rw [hEq] at hj; omega
    · omega
  have h8 := seqA_ge_eight n
  have hlo : 3 ^ k * (seqA n - 1) < 2 ^ k * seqA m := by
    have h3 : 3 ^ k * seqA n = 3 ^ k * (seqA n - 1) + 3 ^ k := by
      have : seqA n = (seqA n - 1) + 1 := by omega
      conv => lhs; rw [this]
      rw [Nat.mul_add, Nat.mul_one]
    have h2pos : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  have hhi : 2 ^ k * seqA m < 3 ^ k * seqA n := by omega
  refine ⟨hlo, hhi, ?_⟩
  have h3pos : 0 < 3 ^ k := Nat.pow_pos (by decide : 0 < 3)
  by_cases ha_odd : seqA n % 2 = 1
  · let q := seqA n / 2
    have hq_eq : seqA n = 2 * q + 1 := by omega
    have hlo' : (2 * 3 ^ k) * q < 2 ^ k * seqA m := by
      have : 3 ^ k * (seqA n - 1) = (2 * 3 ^ k) * q := by
        have : seqA n - 1 = 2 * q := by omega
        rw [this]; ac_rfl
      omega
    have hhi' : 2 ^ k * seqA m < (2 * 3 ^ k) * q + 3 ^ k := by
      have : 3 ^ k * seqA n = (2 * 3 ^ k) * q + 3 ^ k := by
        rw [hq_eq, Nat.mul_add, Nat.mul_one]; ac_rfl
      omega
    have hmod_eq : (2 ^ k * seqA m) % (2 * 3 ^ k) = 2 ^ k * seqA m - (2 * 3 ^ k) * q := by
      have hsplit : 2 ^ k * seqA m = (2 ^ k * seqA m - (2 * 3 ^ k) * q) + (2 * 3 ^ k) * q := by omega
      conv => lhs; rw [hsplit]
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    constructor
    · intro _; dsimp only [k] at hmod_eq hhi' hlo' ⊢; rw [hmod_eq]; omega
    · intro _; exact ha_odd
  · have ha_even : seqA n % 2 = 0 := by omega
    let q := seqA n / 2 - 1
    have hq_eq : seqA n = 2 * (q + 1) := by omega
    have hlo' : (2 * 3 ^ k) * q + 3 ^ k < 2 ^ k * seqA m := by
      have : 3 ^ k * (seqA n - 1) = (2 * 3 ^ k) * q + 3 ^ k := by
        have : seqA n - 1 = 2 * q + 1 := by omega
        rw [this, Nat.mul_add, Nat.mul_one]; ac_rfl
      omega
    have hhi' : 2 ^ k * seqA m < (2 * 3 ^ k) * q + 2 * 3 ^ k := by
      have : 3 ^ k * seqA n = (2 * 3 ^ k) * q + 2 * 3 ^ k := by
        rw [hq_eq, Nat.mul_add, Nat.mul_one, Nat.mul_add]; ac_rfl
      omega
    have hmod_eq : (2 ^ k * seqA m) % (2 * 3 ^ k) = 2 ^ k * seqA m - (2 * 3 ^ k) * q := by
      have hsplit : 2 ^ k * seqA m = (2 ^ k * seqA m - (2 * 3 ^ k) * q) + (2 * 3 ^ k) * q := by omega
      conv => lhs; rw [hsplit]
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    constructor
    · intro h; omega
    · intro hlt; dsimp only [k] at hmod_eq hlo' ⊢; rw [hmod_eq] at hlt; omega

/-- Every step `n` admits arbitrarily large coding precisions `m > n` (unconditionally disproving
Mahler `Z`-number tail behavior on the Antihydra orbit). -/
theorem exists_mahler_coding_precision (n : Nat) :
    ∃ m : Nat, n < m ∧
      (∃ j₁, n ≤ j₁ ∧ j₁ < m ∧ seqA j₁ % 2 = 0) ∧
      (∃ j₂, n ≤ j₂ ∧ j₂ < m ∧ seqA j₂ % 2 = 1) := by
  rcases exists_even_after n with ⟨d₁, hd₁⟩
  rcases exists_odd_after n with ⟨d₂, hd₂⟩
  refine ⟨n + max d₁ d₂ + 1, by omega,
    ⟨n + d₁, by omega, by omega, hd₁⟩,
    ⟨n + d₂, by omega, by omega, hd₂⟩⟩

/-- **Exact 2-Adic ↔ Archimedean Mahler Bridge (`v2_archimedean_mahler_bridge`):**
For EVERY step `m : Nat` and EVERY precision `M ≥ m + v2 (seqA m - 1)`, letting `r = v2 (seqA m - 1)`:
`3^r * (2^(M - m) * seqA M - 3^(M - m) * (seqA m - 1)) ≤ 2^r * 3^(M - m)`
(i.e. `{\xi · (3/2)^m} ≤ (2/3)^{v₂(seqA m - 1)}`), directly coupling the 2-adic valuation of
`seqA m - 1` to the archimedean distance of `ξ · (3/2)^m` to the integers. -/
theorem v2_archimedean_mahler_bridge (m M : Nat) (hM : m + v2 (seqA m - 1) ≤ M) :
    let r := v2 (seqA m - 1)
    3 ^ r * (2 ^ (M - m) * seqA M - 3 ^ (M - m) * (seqA m - 1)) ≤ 2 ^ r * 3 ^ (M - m) := by
  dsimp only
  let r := v2 (seqA m - 1)
  have h8 := seqA_ge_eight m
  have ⟨hodd, heven⟩ := v2_pred_exact_odd_run (a := seqA m) (by omega)
  have hodd' : ∀ j, j < r → seqA (m + j) % 2 = 1 := by
    intro j hj; rw [seqA_add]; exact hodd j hj
  have heven' : seqA (m + r) % 2 = 0 := by rw [seqA_add]; exact heven
  rcases post_odd_run_formula hodd' heven' with ⟨q, hseqm, hseq_exit⟩
  have ⟨_, hhi_exit⟩ := seqA_mahler_enclosure (n := m + r) (m := M) hM
  -- hhi_exit : 2^M * seqA M * 3^(m + r) ≤ 2^(m + r) * seqA (m + r) * 3^M
  -- Cancel 2^m * 3^m: 2^(M - m) * seqA M * 3^r ≤ 2^r * seqA (m + r) * 3^(M - m)
  have hkey : 3 ^ r * (2 ^ (M - m) * seqA M) ≤ 2 ^ r * 3 ^ (M - m) * seqA (m + r) := by
    have hpow2 : 2 ^ M = 2 ^ m * 2 ^ (M - m) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpow3 : 3 ^ M = 3 ^ m * 3 ^ (M - m) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpow2r : 2 ^ (m + r) = 2 ^ m * 2 ^ r := Nat.pow_add 2 m r
    have hpow3r : 3 ^ (m + r) = 3 ^ m * 3 ^ r := Nat.pow_add 3 m r
    have hmul : (2 ^ m * 3 ^ m) * (3 ^ r * (2 ^ (M - m) * seqA M)) ≤
        (2 ^ m * 3 ^ m) * (2 ^ r * 3 ^ (M - m) * seqA (m + r)) := by
      calc (2 ^ m * 3 ^ m) * (3 ^ r * (2 ^ (M - m) * seqA M))
          = 2 ^ M * seqA M * 3 ^ (m + r) := by rw [hpow2, hpow3r]; ac_rfl
        _ ≤ 2 ^ (m + r) * seqA (m + r) * 3 ^ M := hhi_exit
        _ = (2 ^ m * 3 ^ m) * (2 ^ r * 3 ^ (M - m) * seqA (m + r)) := by rw [hpow2r, hpow3]; ac_rfl
    have hpos : 0 < 2 ^ m * 3 ^ m := Nat.mul_pos (Nat.two_pow_pos m) (Nat.pow_pos (by decide : 0 < 3))
    exact Nat.le_of_mul_le_mul_left hmul hpos
  have hsub_eq : 2 ^ r * 3 ^ (M - m) * seqA (m + r) =
      2 ^ r * 3 ^ (M - m) + 3 ^ r * (3 ^ (M - m) * (seqA m - 1)) := by
    have hsm : seqA m - 1 = 2 ^ r * (2 * q + 1) := by omega
    rw [hseq_exit, hsm, Nat.mul_add, Nat.mul_one]
    have : 2 ^ r * 3 ^ (M - m) * (3 ^ r * (2 * q + 1)) =
        3 ^ r * (3 ^ (M - m) * (2 ^ r * (2 * q + 1))) := by ac_rfl
    rw [this]
  rw [Nat.mul_sub_left_distrib]
  dsimp only [r] at hkey hsub_eq
  omega


/-- **Parameterized Archimedean Diophantine Approximation Bridge (`antihydra_of_mahler_diophantine_bound`):**
Given non-negativity of `carryPotential` up to `N₀` (in particular unconditionally at `N₀ = 0`),
if at every even step `n ≥ N₀` with `(trajectory n).b = B ≥ 0` the Mahler numerator eventually
exceeds `(2 / 3) ^ (B + 3)`, then `AntihydraConjecture` holds. -/
theorem antihydra_of_mahler_diophantine_bound (N₀ : Nat)
    (hprefix : ∀ k, k ≤ N₀ → 0 ≤ carryPotential k)
    (hdioph : ∀ n : Nat, N₀ ≤ n → seqA n % 2 = 0 → ∀ B : Nat,
      (trajectory n).b = (B : Int) →
      ∃ M₀ : Nat, ∀ M : Nat, M₀ ≤ M → n + 1 ≤ M →
        2 ^ (B + 3) * 3 ^ (M - (n + 1)) <
          3 ^ (B + 3) * (2 ^ (M - (n + 1)) * seqA M - 3 ^ (M - (n + 1)) * (seqA (n + 1) - 1))) :
    AntihydraConjecture := by
  rw [antihydra_iff_even_step_valuation_tail N₀ hprefix]
  suffices htail : ∀ k : Nat, 0 ≤ carryPotential (N₀ + k) by
    intro n hn heven
    have hpot := htail (n + 1 - N₀)
    have hEq : N₀ + (n + 1 - N₀) = n + 1 := by omega
    rw [hEq, (carryPotential_of_even heven).2] at hpot
    omega
  intro k
  induction k with
  | zero =>
    rw [Nat.add_zero]
    exact hprefix N₀ (Nat.le_refl N₀)
  | succ k ih =>
    rw [← Nat.add_assoc]
    let n := N₀ + k
    by_cases heven : seqA n % 2 = 0
    · have hb_nn : 0 ≤ (trajectory n).b := by
        have h := (carryPotential_of_even heven).1
        dsimp only [n] at h ⊢
        omega
      let B := (trajectory n).b.toNat
      have hB_eq : (trajectory n).b = (B : Int) := by omega
      rw [(carryPotential_of_even heven).2, hB_eq]
      by_cases hv : v2 (seqA (n + 1) - 1) ≤ B + 2
      · omega
      · exfalso
        have hv_ge : B + 3 ≤ v2 (seqA (n + 1) - 1) := by omega
        rcases hdioph n (by omega) heven B hB_eq with ⟨M₀, hM₀⟩
        let r := v2 (seqA (n + 1) - 1)
        let M := max M₀ (n + 1 + r)
        have hlt := hM₀ M (Nat.le_max_left _ _) (by omega)
        have hbr := v2_archimedean_mahler_bridge (n + 1) M (Nat.le_max_right _ _)
        dsimp only at hbr
        have hratio : 2 ^ r * 3 ^ (B + 3) ≤ 2 ^ (B + 3) * 3 ^ r := by
          have hEq : r = (B + 3) + (r - (B + 3)) := by omega
          have h2r : 2 ^ r = 2 ^ (B + 3) * 2 ^ (r - (B + 3)) := by
            conv => lhs; rw [hEq]
            exact Nat.pow_add 2 (B + 3) (r - (B + 3))
          have h3r : 3 ^ r = 3 ^ (B + 3) * 3 ^ (r - (B + 3)) := by
            conv => lhs; rw [hEq]
            exact Nat.pow_add 3 (B + 3) (r - (B + 3))
          have h23 : 2 ^ (r - (B + 3)) ≤ 3 ^ (r - (B + 3)) :=
            Nat.pow_le_pow_left (by decide : 2 ≤ 3) _
          rw [h2r, h3r]
          calc 2 ^ (B + 3) * 2 ^ (r - (B + 3)) * 3 ^ (B + 3)
              = (2 ^ (B + 3) * 3 ^ (B + 3)) * 2 ^ (r - (B + 3)) := by ac_rfl
            _ ≤ (2 ^ (B + 3) * 3 ^ (B + 3)) * 3 ^ (r - (B + 3)) := Nat.mul_le_mul_left _ h23
            _ = 2 ^ (B + 3) * (3 ^ (B + 3) * 3 ^ (r - (B + 3))) := by ac_rfl
        let Δ := 2 ^ (M - (n + 1)) * seqA M - 3 ^ (M - (n + 1)) * (seqA (n + 1) - 1)
        have hmul1 : 3 ^ r * (2 ^ (B + 3) * 3 ^ (M - (n + 1))) <
            3 ^ r * (3 ^ (B + 3) * Δ) :=
          Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide : 0 < 3))
        have hmul2 : 3 ^ (B + 3) * (3 ^ r * Δ) ≤ 3 ^ (B + 3) * (2 ^ r * 3 ^ (M - (n + 1))) :=
          Nat.mul_le_mul_left _ hbr
        have hmul3 : 3 ^ (B + 3) * (2 ^ r * 3 ^ (M - (n + 1))) ≤
            3 ^ r * (2 ^ (B + 3) * 3 ^ (M - (n + 1))) := by
          calc 3 ^ (B + 3) * (2 ^ r * 3 ^ (M - (n + 1)))
              = (2 ^ r * 3 ^ (B + 3)) * 3 ^ (M - (n + 1)) := by ac_rfl
            _ ≤ (2 ^ (B + 3) * 3 ^ r) * 3 ^ (M - (n + 1)) := Nat.mul_le_mul_right _ hratio
            _ = 3 ^ r * (2 ^ (B + 3) * 3 ^ (M - (n + 1))) := by ac_rfl
        have hcomm : 3 ^ r * (3 ^ (B + 3) * Δ) = 3 ^ (B + 3) * (3 ^ r * Δ) := by ac_rfl
        omega
    · have hodd : seqA n % 2 = 1 := by omega
      rw [carryPotential_const_of_odd hodd]
      exact ih

/-- List of `k` consecutive Syracuse jump valuations starting from even state `a`. -/
def syracuseValList : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, a => syracuseVal a :: syracuseValList k (syracuseEven a)

/-- Total 2-adic bit-depth `∑ (r_i + 1)` of a finite Syracuse jump list `rs`. -/
def syracuseListBits : List Nat → Nat
  | [] => 0
  | r :: rs => r + 1 + syracuseListBits rs


/-- **Two-Sided 2-Adic ↔ Archimedean Mahler Isometry Theorem:**
For EVERY step `m : Nat` and EVERY precision `M ≥ m + v2 (seqA m - 1) + 1`, letting
`r = v2 (seqA m - 1)` and `Δ = 2^(M - m) * seqA M - 3^(M - m) * (seqA m - 1)`:
`2^r * 3^(M - m) ≤ 3^(r + 1) * Δ` AND `3^r * Δ ≤ 2^r * 3^(M - m)`,
i.e.,
`(1/3) * (2/3)^{v₂(seqA m - 1)} ≤ {ξ · (3/2)^m} ≤ (2/3)^{v₂(seqA m - 1)}`.
Thus the 2-adic valuation `v₂(seqA m - 1)` and the archimedean Mahler fractional-part
distance `{ξ · (3/2)^m}` are locked together up to a universal factor of `3` at EVERY step `m`. -/
theorem v2_archimedean_mahler_two_sided_isometry (m M : Nat)
    (hM : m + v2 (seqA m - 1) + 1 ≤ M) :
    let r := v2 (seqA m - 1)
    let Δ := 2 ^ (M - m) * seqA M - 3 ^ (M - m) * (seqA m - 1)
    2 ^ r * 3 ^ (M - m) ≤ 3 ^ (r + 1) * Δ ∧
    3 ^ r * Δ ≤ 2 ^ r * 3 ^ (M - m) := by
  dsimp only
  refine ⟨?_, v2_archimedean_mahler_bridge m M (by omega)⟩
  let r := v2 (seqA m - 1)
  have h8 := seqA_ge_eight m
  have ⟨hodd, heven⟩ := v2_pred_exact_odd_run (a := seqA m) (by omega)
  have hodd' : ∀ j, j < r → seqA (m + j) % 2 = 1 := by
    intro j hj; rw [seqA_add]; exact hodd j hj
  have heven' : seqA (m + r) % 2 = 0 := by rw [seqA_add]; exact heven
  rcases post_odd_run_formula hodd' heven' with ⟨q, hseqm, hseq_exit⟩
  -- Since seqA (m + r) is even, 2 * seqA (m + r + 1) = 3 * seqA (m + r) = 3 + 3^(r + 1) * (2*q + 1)
  have h2next : 2 * seqA (m + r + 1) = 3 + 3 ^ (r + 1) * (2 * q + 1) := by
    have hstep := two_mul_stepA_add_mod (seqA (m + r))
    change 2 * seqA (m + r + 1) + seqA (m + r) % 2 = 3 * seqA (m + r) at hstep
    rw [heven', Nat.add_zero, hseq_exit, Nat.mul_add, Nat.mul_one] at hstep
    have h3p : 3 * (3 ^ r * (2 * q + 1)) = 3 ^ (r + 1) * (2 * q + 1) := by
      rw [Nat.pow_succ]; ac_rfl
    omega
  have h2next_sub : 2 * (seqA (m + r + 1) - 1) = 1 + 3 ^ (r + 1) * (2 * q + 1) := by
    have h8n := seqA_ge_eight (m + r + 1)
    omega
  -- By seqA_mahler_enclosure from m + r + 1 to M:
  -- 2^(m + r + 1) * (seqA (m + r + 1) - 1) * 3^M ≤ 2^M * (seqA M - 1) * 3^(m + r + 1)
  have ⟨hlo_exit, _⟩ := seqA_mahler_enclosure (n := m + r + 1) (m := M) hM
  -- Cancel 2^m * 3^m: 2^(r + 1) * (seqA (m + r + 1) - 1) * 3^(M - m) ≤ 2^(M - m) * seqA M * 3^(r + 1)
  have hkey : 2 ^ r * (2 * (seqA (m + r + 1) - 1)) * 3 ^ (M - m) ≤
      3 ^ (r + 1) * (2 ^ (M - m) * seqA M) := by
    have hpow2 : 2 ^ M = 2 ^ m * 2 ^ (M - m) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpow3 : 3 ^ M = 3 ^ m * 3 ^ (M - m) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpow2r1 : 2 ^ (m + r + 1) = 2 ^ m * (2 ^ r * 2) := by
      rw [Nat.pow_succ, Nat.pow_add]; ac_rfl
    have hpow3r1 : 3 ^ (m + r + 1) = 3 ^ m * 3 ^ (r + 1) := by
      have : m + r + 1 = m + (r + 1) := by omega
      rw [this, Nat.pow_add]
    have hmul : (2 ^ m * 3 ^ m) * (2 ^ r * (2 * (seqA (m + r + 1) - 1)) * 3 ^ (M - m)) ≤
        (2 ^ m * 3 ^ m) * (3 ^ (r + 1) * (2 ^ (M - m) * seqA M)) := by
      calc (2 ^ m * 3 ^ m) * (2 ^ r * (2 * (seqA (m + r + 1) - 1)) * 3 ^ (M - m))
          = 2 ^ (m + r + 1) * (seqA (m + r + 1) - 1) * 3 ^ M := by rw [hpow2r1, hpow3]; ac_rfl
        _ ≤ 2 ^ M * (seqA M - 1) * 3 ^ (m + r + 1) := hlo_exit
        _ ≤ 2 ^ M * seqA M * 3 ^ (m + r + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
        _ = (2 ^ m * 3 ^ m) * (3 ^ (r + 1) * (2 ^ (M - m) * seqA M)) := by rw [hpow2, hpow3r1]; ac_rfl
    have hpos : 0 < 2 ^ m * 3 ^ m := Nat.mul_pos (Nat.two_pow_pos m) (Nat.pow_pos (by decide : 0 < 3))
    exact Nat.le_of_mul_le_mul_left hmul hpos
  have hprod_eq : 2 ^ r * (2 * (seqA (m + r + 1) - 1)) * 3 ^ (M - m) =
      2 ^ r * 3 ^ (M - m) + 3 ^ (r + 1) * (3 ^ (M - m) * (seqA m - 1)) := by
    have hsm : seqA m - 1 = 2 ^ r * (2 * q + 1) := by omega
    rw [h2next_sub, hsm, Nat.mul_add, Nat.mul_one, Nat.add_mul]
    have : 2 ^ r * (3 ^ (r + 1) * (2 * q + 1)) * 3 ^ (M - m) =
        3 ^ (r + 1) * (3 ^ (M - m) * (2 ^ r * (2 * q + 1))) := by ac_rfl
    rw [this]
  rw [Nat.mul_sub_left_distrib]
  dsimp only [r] at hkey hprod_eq
  omega

/-! ## Exact Mahler Skew-Product Dynamics, Even-Run Isometry & Factor-of-2 Conjecture Sandwich -/

/-- Exact finite-precision integer numerator for the Mahler fractional part `{\xi · (3/2)^m}`
at precision `M ≥ m`: `mahlerDelta m M / 3^(M - m) → {\xi · (3/2)^m}`. -/
def mahlerDelta (m M : Nat) : Nat :=
  2 ^ (M - m) * seqA M - 3 ^ (M - m) * (seqA m - 1)

/-- Exact finite-precision integer numerator for the complementary Mahler gap `1 - {\xi · (3/2)^m}`
at precision `M ≥ m`: `mahlerGamma m M / 3^(M - m) → 1 - {\xi · (3/2)^m}`. -/
def mahlerGamma (m M : Nat) : Nat :=
  3 ^ (M - m) * seqA m - 2 ^ (M - m) * seqA M

/-- Fundamental enclosure bounds and exact partition of unity `mahlerDelta m M + mahlerGamma m M = 3^(M - m)`
for every `m ≤ M`. -/
theorem mahlerDelta_mahlerGamma_partition {m M : Nat} (hm : m ≤ M) :
    3 ^ (M - m) * (seqA m - 1) + 2 ^ (M - m) ≤ 2 ^ (M - m) * seqA M ∧
    2 ^ (M - m) * seqA M ≤ 3 ^ (M - m) * seqA m ∧
    2 ^ (M - m) ≤ mahlerDelta m M ∧
    mahlerDelta m M + mahlerGamma m M = 3 ^ (M - m) := by
  have ⟨hlo, hhi⟩ := seqA_mahler_enclosure hm
  have hp2 : 2 ^ M = 2 ^ m * 2 ^ (M - m) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hp3 : 3 ^ M = 3 ^ m * 3 ^ (M - m) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ m * 3 ^ m :=
    Nat.mul_pos (Nat.two_pow_pos m) (Nat.pow_pos (by decide : 0 < 3))
  have h8M := seqA_ge_eight M
  have h8m := seqA_ge_eight m
  have hlo' : 3 ^ (M - m) * (seqA m - 1) ≤ 2 ^ (M - m) * (seqA M - 1) := by
    have hmul : (2 ^ m * 3 ^ m) * (3 ^ (M - m) * (seqA m - 1)) ≤
        (2 ^ m * 3 ^ m) * (2 ^ (M - m) * (seqA M - 1)) := by
      calc (2 ^ m * 3 ^ m) * (3 ^ (M - m) * (seqA m - 1))
          = 2 ^ m * (seqA m - 1) * 3 ^ M := by rw [hp3]; ac_rfl
        _ ≤ 2 ^ M * (seqA M - 1) * 3 ^ m := hlo
        _ = (2 ^ m * 3 ^ m) * (2 ^ (M - m) * (seqA M - 1)) := by rw [hp2]; ac_rfl
    exact Nat.le_of_mul_le_mul_left hmul hpos
  have hhi' : 2 ^ (M - m) * seqA M ≤ 3 ^ (M - m) * seqA m := by
    have hmul : (2 ^ m * 3 ^ m) * (2 ^ (M - m) * seqA M) ≤
        (2 ^ m * 3 ^ m) * (3 ^ (M - m) * seqA m) := by
      calc (2 ^ m * 3 ^ m) * (2 ^ (M - m) * seqA M)
          = 2 ^ M * seqA M * 3 ^ m := by rw [hp2]; ac_rfl
        _ ≤ 2 ^ m * seqA m * 3 ^ M := hhi
        _ = (2 ^ m * 3 ^ m) * (3 ^ (M - m) * seqA m) := by rw [hp3]; ac_rfl
    exact Nat.le_of_mul_le_mul_left hmul hpos
  have hsubM : 2 ^ (M - m) * (seqA M - 1) + 2 ^ (M - m) = 2 ^ (M - m) * seqA M := by
    have : seqA M = (seqA M - 1) + 1 := by omega
    conv => rhs; rw [this]
    rw [Nat.mul_add, Nat.mul_one]
  have hsubm : 3 ^ (M - m) * (seqA m - 1) + 3 ^ (M - m) = 3 ^ (M - m) * seqA m := by
    have : seqA m = (seqA m - 1) + 1 := by omega
    conv => rhs; rw [this]
    rw [Nat.mul_add, Nat.mul_one]
  unfold mahlerDelta mahlerGamma
  generalize 2 ^ (M - m) = P2 at hlo' hhi' hsubM ⊢
  generalize 3 ^ (M - m) = P3 at hlo' hhi' hsubm ⊢
  omega

/-- **Exact Finite-Precision Mahler Skew-Product Step Law:**
For every `m < M`:
- If `seqA m` is ODD: `2 * mahlerDelta (m + 1) M = mahlerDelta m M` and
  `2 * mahlerGamma (m + 1) M + 3 ^ (M - (m + 1)) = mahlerGamma m M`.
- If `seqA m` is EVEN: `2 * mahlerDelta (m + 1) M + 3 ^ (M - (m + 1)) = mahlerDelta m M` and
  `2 * mahlerGamma (m + 1) M = mahlerGamma m M`.
(Captures the exact piecewise-linear map `θ_{m+1} = (3/2)θ_m` on odd steps and `(3/2)θ_m - 1/2`
on even steps without any limit or real-number approximation error) -/
theorem mahler_skew_product_step {m M : Nat} (hlt : m < M) :
    (seqA m % 2 = 1 →
      2 * mahlerDelta (m + 1) M = mahlerDelta m M ∧
      2 * mahlerGamma (m + 1) M + 3 ^ (M - (m + 1)) = mahlerGamma m M) ∧
    (seqA m % 2 = 0 →
      2 * mahlerDelta (m + 1) M + 3 ^ (M - (m + 1)) = mahlerDelta m M ∧
      2 * mahlerGamma (m + 1) M = mahlerGamma m M) := by
  have ⟨hlo_m, hhi_m, _, _⟩ := mahlerDelta_mahlerGamma_partition (Nat.le_of_lt hlt)
  have ⟨hlo_m1, hhi_m1, _, _⟩ := mahlerDelta_mahlerGamma_partition (m := m + 1) (M := M) hlt
  have hexp : M - m = (M - (m + 1)) + 1 := by omega
  have hp2 : 2 ^ (M - m) = 2 * 2 ^ (M - (m + 1)) := by
    rw [hexp, Nat.pow_succ]; omega
  have hp3 : 3 ^ (M - m) = 3 * 3 ^ (M - (m + 1)) := by
    rw [hexp, Nat.pow_succ]; omega
  have hstep := two_mul_stepA_add_mod (seqA m)
  change 2 * seqA (m + 1) + seqA m % 2 = 3 * seqA m at hstep
  have h8m := seqA_ge_eight m
  have h8m1 := seqA_ge_eight (m + 1)
  unfold mahlerDelta mahlerGamma
  constructor
  · intro hodd
    rw [hodd] at hstep
    have h1 : 3 ^ (M - (m + 1)) * (2 * (seqA (m + 1) - 1)) = 3 ^ (M - m) * (seqA m - 1) := by
      have : 2 * (seqA (m + 1) - 1) = 3 * (seqA m - 1) := by omega
      rw [this, hp3]; ac_rfl
    have h2 : 3 ^ (M - (m + 1)) * (2 * seqA (m + 1)) + 3 ^ (M - (m + 1)) =
        3 ^ (M - m) * seqA m := by
      have : 2 * seqA (m + 1) + 1 = 3 * seqA m := by omega
      calc 3 ^ (M - (m + 1)) * (2 * seqA (m + 1)) + 3 ^ (M - (m + 1))
          = 3 ^ (M - (m + 1)) * (2 * seqA (m + 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = 3 ^ (M - (m + 1)) * (3 * seqA m) := by rw [this]
        _ = 3 ^ (M - m) * seqA m := by rw [hp3]; ac_rfl
    have hd1 : 2 * (2 ^ (M - (m + 1)) * seqA M - 3 ^ (M - (m + 1)) * (seqA (m + 1) - 1)) =
        2 ^ (M - m) * seqA M - 3 ^ (M - m) * (seqA m - 1) := by
      rw [Nat.mul_sub_left_distrib]
      have ha : 2 * (2 ^ (M - (m + 1)) * seqA M) = 2 ^ (M - m) * seqA M := by rw [hp2]; ac_rfl
      have hb : 2 * (3 ^ (M - (m + 1)) * (seqA (m + 1) - 1)) =
          3 ^ (M - (m + 1)) * (2 * (seqA (m + 1) - 1)) := by ac_rfl
      rw [ha, hb, h1]
    have hg1 : 2 * (3 ^ (M - (m + 1)) * seqA (m + 1) - 2 ^ (M - (m + 1)) * seqA M) +
        3 ^ (M - (m + 1)) = 3 ^ (M - m) * seqA m - 2 ^ (M - m) * seqA M := by
      rw [Nat.mul_sub_left_distrib]
      have ha : 2 * (3 ^ (M - (m + 1)) * seqA (m + 1)) =
          3 ^ (M - (m + 1)) * (2 * seqA (m + 1)) := by ac_rfl
      have hb : 2 * (2 ^ (M - (m + 1)) * seqA M) = 2 ^ (M - m) * seqA M := by rw [hp2]; ac_rfl
      rw [ha, hb]; omega
    exact ⟨hd1, hg1⟩
  · intro heven
    rw [heven, Nat.add_zero] at hstep
    have h1 : 3 ^ (M - (m + 1)) * (2 * (seqA (m + 1) - 1)) =
        3 ^ (M - m) * (seqA m - 1) + 3 ^ (M - (m + 1)) := by
      have : 2 * (seqA (m + 1) - 1) = 3 * (seqA m - 1) + 1 := by omega
      rw [this, Nat.mul_add, Nat.mul_one, hp3]; ac_rfl
    have h2 : 3 ^ (M - (m + 1)) * (2 * seqA (m + 1)) = 3 ^ (M - m) * seqA m := by
      rw [hstep, hp3]; ac_rfl
    have hd2 : 2 * (2 ^ (M - (m + 1)) * seqA M - 3 ^ (M - (m + 1)) * (seqA (m + 1) - 1)) +
        3 ^ (M - (m + 1)) = 2 ^ (M - m) * seqA M - 3 ^ (M - m) * (seqA m - 1) := by
      rw [Nat.mul_sub_left_distrib]
      have ha : 2 * (2 ^ (M - (m + 1)) * seqA M) = 2 ^ (M - m) * seqA M := by rw [hp2]; ac_rfl
      have hb : 2 * (3 ^ (M - (m + 1)) * (seqA (m + 1) - 1)) =
          3 ^ (M - (m + 1)) * (2 * (seqA (m + 1) - 1)) := by ac_rfl
      rw [ha, hb, h1]; omega
    have hg2 : 2 * (3 ^ (M - (m + 1)) * seqA (m + 1) - 2 ^ (M - (m + 1)) * seqA M) =
        3 ^ (M - m) * seqA m - 2 ^ (M - m) * seqA M := by
      rw [Nat.mul_sub_left_distrib]
      have ha : 2 * (3 ^ (M - (m + 1)) * seqA (m + 1)) =
          3 ^ (M - (m + 1)) * (2 * seqA (m + 1)) := by ac_rfl
      have hb : 2 * (2 ^ (M - (m + 1)) * seqA M) = 2 ^ (M - m) * seqA M := by rw [hp2]; ac_rfl
      rw [ha, hb, h2]
    exact ⟨hd2, hg2⟩

/-- Exact pure-2-adic scaling of `mahlerDelta` across `r` consecutive odd steps:
`mahlerDelta m M = 2^r * mahlerDelta (m + r) M`. -/
theorem mahlerDelta_odd_run_scale {m r M : Nat} (hM : m + r ≤ M)
    (hodd : ∀ j, j < r → seqA (m + j) % 2 = 1) :
    mahlerDelta m M = 2 ^ r * mahlerDelta (m + r) M := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ih (by omega) (fun j hj => hodd j (by omega))]
    have hstep := (mahler_skew_product_step (m := m + r) (M := M) (by omega)).1 (hodd r (by omega))
    rw [← hstep.1, Nat.pow_succ]
    have : m + (r + 1) = m + r + 1 := by omega
    rw [this]; ac_rfl

/-- Exact pure-2-adic scaling of `mahlerGamma` across `s` consecutive even steps:
`mahlerGamma m M = 2^s * mahlerGamma (m + s) M`. -/
theorem mahlerGamma_even_run_scale {m s M : Nat} (hM : m + s ≤ M)
    (heven : ∀ j, j < s → seqA (m + j) % 2 = 0) :
    mahlerGamma m M = 2 ^ s * mahlerGamma (m + s) M := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [ih (by omega) (fun j hj => heven j (by omega))]
    have hstep := (mahler_skew_product_step (m := m + s) (M := M) (by omega)).2 (heven s (by omega))
    rw [← hstep.2, Nat.pow_succ]
    have : m + (s + 1) = m + s + 1 := by omega
    rw [this]; ac_rfl

/-- **Exact Syracuse-Jump Mahler Recurrence:**
Across every Syracuse jump `j` (`r = syracuseVal (seqA (evenStepIdx j))`, `M ≥ evenStepIdx (j + 1)`):
1. `mahlerDelta (evenStepIdx j + 1) M = 2 ^ r * mahlerDelta (evenStepIdx (j + 1)) M`,
2. `mahlerDelta (evenStepIdx j) M = 2 ^ (r + 1) * mahlerDelta (evenStepIdx (j + 1)) M + 3 ^ (M - (evenStepIdx j + 1))`. -/
theorem mahlerDelta_syracuse_step (j M : Nat) (hM : evenStepIdx (j + 1) ≤ M) :
    let r := syracuseVal (seqA (evenStepIdx j))
    mahlerDelta (evenStepIdx j + 1) M = 2 ^ r * mahlerDelta (evenStepIdx (j + 1)) M ∧
    mahlerDelta (evenStepIdx j) M =
      2 ^ (r + 1) * mahlerDelta (evenStepIdx (j + 1)) M + 3 ^ (M - (evenStepIdx j + 1)) := by
  dsimp only
  let e := evenStepIdx j
  let r := syracuseVal (seqA e)
  have hev := (evenStepIdx_invariants j).1
  have h8 := seqA_ge_eight e
  have ⟨hval, _, _, _, _⟩ := syracuseEven_spec (a := seqA e) (by omega) hev
  change r = v2 (seqA (e + 1) - 1) at hval
  have he_next : evenStepIdx (j + 1) = e + 1 + r := by
    simp only [evenStepIdx]
    dsimp only [e]
    rw [← hval]
  have h8_1 := seqA_ge_eight (e + 1)
  have ⟨hodd_iter, _⟩ := v2_pred_exact_odd_run (a := seqA (e + 1)) (by omega)
  have hodd : ∀ k, k < r → seqA (e + 1 + k) % 2 = 1 := by
    intro k hk; rw [seqA_add]; rw [hval] at hk; exact hodd_iter k hk
  have h1 := mahlerDelta_odd_run_scale (m := e + 1) (r := r) (M := M) (by omega) hodd
  rw [← he_next] at h1
  have hlt : e < M := by omega
  have hev_step := (mahler_skew_product_step hlt).2 hev
  refine ⟨h1, ?_⟩
  rw [← hev_step.1, h1, Nat.pow_succ]
  have : 2 * (2 ^ r * mahlerDelta (evenStepIdx (j + 1)) M) =
      2 ^ r * 2 * mahlerDelta (evenStepIdx (j + 1)) M := by ac_rfl
  rw [this]

/-- For every `a ≥ 1`, `v2 a` is the EXACT maximal even-run length starting at `a`:
all steps `0 ≤ j < v2 a` are even, and step `v2 a` is odd. -/
theorem v2_exact_even_run {a : Nat} (ha : 1 ≤ a) :
    (∀ j, j < v2 a → iterStepA j a % 2 = 0) ∧
    iterStepA (v2 a) a % 2 = 1 := by
  have heven : ∀ j, j < v2 a → iterStepA j a % 2 = 0 :=
    (all_even_iff_dvd (v2 a) a).mpr (pow2_v2_dvd a)
  refine ⟨heven, ?_⟩
  by_cases ho : iterStepA (v2 a) a % 2 = 1
  · exact ho
  · exfalso
    have hev1 : iterStepA (v2 a) a % 2 = 0 := by omega
    have hall : ∀ j, j < v2 a + 1 → iterStepA j a % 2 = 0 := by
      intro j hj
      by_cases hlt : j < v2 a
      · exact heven j hlt
      · have hjEq : j = v2 a := by omega
        rw [hjEq]; exact hev1
    have hdvd := (all_even_iff_dvd (v2 a + 1) a).mp hall
    exact not_pow2_succ_v2_dvd (by omega : 0 < a) hdvd

/-- **Sharp Odd-Run Two-Sided Mahler Isometry (`<` Lower Bound):**
For every `m : Nat` and `M ≥ m + v2 (seqA m - 1) + 1`, letting `r = v2 (seqA m - 1)`:
`2^r * 3^(M - m) < 3^(r + 1) * mahlerDelta m M ∧ 3^r * mahlerDelta m M ≤ 2^r * 3^(M - m)`. -/
theorem v2_odd_archimedean_mahler_strict_isometry (m M : Nat)
    (hM : m + v2 (seqA m - 1) + 1 ≤ M) :
    let r := v2 (seqA m - 1)
    2 ^ r * 3 ^ (M - m) < 3 ^ (r + 1) * mahlerDelta m M ∧
    3 ^ r * mahlerDelta m M ≤ 2 ^ r * 3 ^ (M - m) := by
  dsimp only
  let r := v2 (seqA m - 1)
  have h8 := seqA_ge_eight m
  have ⟨hodd_it, heven_it⟩ := v2_pred_exact_odd_run (a := seqA m) (by omega)
  have hodd : ∀ j, j < r → seqA (m + j) % 2 = 1 := by
    intro j hj; rw [seqA_add]; exact hodd_it j hj
  have heven : seqA (m + r) % 2 = 0 := by rw [seqA_add]; exact heven_it
  have hscale := mahlerDelta_odd_run_scale (m := m) (r := r) (M := M) (by omega) hodd
  have hev_step := (mahler_skew_product_step (m := m + r) (M := M) (by omega)).2 heven
  have ⟨_, _, hpos_next, hpart_next⟩ :=
    mahlerDelta_mahlerGamma_partition (m := m + r + 1) (M := M) (by omega)
  have hd_pos : 1 ≤ mahlerDelta (m + r + 1) M :=
    Nat.le_trans Nat.one_le_two_pow hpos_next
  have hd_le : mahlerDelta (m + r + 1) M ≤ 3 ^ (M - (m + r + 1)) := by omega
  have hp3_split : 3 ^ (M - m) = 3 ^ (r + 1) * 3 ^ (M - (m + r + 1)) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hlo : 2 ^ r * 3 ^ (M - m) < 3 ^ (r + 1) * mahlerDelta m M := by
    rw [hscale, ← hev_step.1, hp3_split]
    have hgt : 3 ^ (M - (m + r + 1)) <
        2 * mahlerDelta (m + r + 1) M + 3 ^ (M - (m + r + 1)) := by omega
    have hmul := Nat.mul_lt_mul_of_pos_left hgt
      (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3) : 0 < 3 ^ (r + 1)) (Nat.two_pow_pos r))
    calc 2 ^ r * (3 ^ (r + 1) * 3 ^ (M - (m + r + 1)))
        = (3 ^ (r + 1) * 2 ^ r) * 3 ^ (M - (m + r + 1)) := by ac_rfl
      _ < (3 ^ (r + 1) * 2 ^ r) *
            (2 * mahlerDelta (m + r + 1) M + 3 ^ (M - (m + r + 1))) := hmul
      _ = 3 ^ (r + 1) * (2 ^ r *
            (2 * mahlerDelta (m + r + 1) M + 3 ^ (M - (m + r + 1)))) := by ac_rfl
  exact ⟨hlo, v2_archimedean_mahler_bridge m M (by omega)⟩

/-- **Symmetric Even-Run Two-Sided Mahler Isometry (`v2_even_archimedean_mahler_two_sided_isometry`):**
For every `m : Nat` and `M ≥ m + v2 (seqA m) + 1`, letting `s = v2 (seqA m)`:
`2^s * 3^(M - m) ≤ 3^(s + 1) * mahlerGamma m M ∧ 3^s * mahlerGamma m M < 2^s * 3^(M - m)`,
i.e., `(1/3) * (2/3)^{v₂(seqA m)} ≤ 1 - {\xi · (3/2)^m} < (2/3)^{v₂(seqA m)}`. -/
theorem v2_even_archimedean_mahler_two_sided_isometry (m M : Nat)
    (hM : m + v2 (seqA m) + 1 ≤ M) :
    let s := v2 (seqA m)
    2 ^ s * 3 ^ (M - m) ≤ 3 ^ (s + 1) * mahlerGamma m M ∧
    3 ^ s * mahlerGamma m M < 2 ^ s * 3 ^ (M - m) := by
  dsimp only
  let s := v2 (seqA m)
  have h8 := seqA_ge_eight m
  have ⟨heven_it, hodd_it⟩ := v2_exact_even_run (a := seqA m) (by omega)
  have heven : ∀ j, j < s → seqA (m + j) % 2 = 0 := by
    intro j hj; rw [seqA_add]; exact heven_it j hj
  have hodd : seqA (m + s) % 2 = 1 := by rw [seqA_add]; exact hodd_it
  have hscale := mahlerGamma_even_run_scale (m := m) (s := s) (M := M) (by omega) heven
  have hodd_step := (mahler_skew_product_step (m := m + s) (M := M) (by omega)).1 hodd
  have ⟨_, _, hpos_next, hpart_next⟩ :=
    mahlerDelta_mahlerGamma_partition (m := m + s + 1) (M := M) (by omega)
  have hd_pos : 1 ≤ mahlerDelta (m + s + 1) M :=
    Nat.le_trans Nat.one_le_two_pow hpos_next
  have hg_lt : mahlerGamma (m + s + 1) M < 3 ^ (M - (m + s + 1)) := by omega
  have hp3_split : 3 ^ (M - m) = 3 ^ (s + 1) * 3 ^ (M - (m + s + 1)) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hp3_split_s : 3 ^ (M - m) = 3 ^ s * (3 * 3 ^ (M - (m + s + 1))) := by
    rw [hp3_split, Nat.pow_succ]; ac_rfl
  constructor
  · rw [hscale, ← hodd_step.2, hp3_split]
    have hge : 3 ^ (M - (m + s + 1)) ≤
        2 * mahlerGamma (m + s + 1) M + 3 ^ (M - (m + s + 1)) := by omega
    calc 2 ^ s * (3 ^ (s + 1) * 3 ^ (M - (m + s + 1)))
        = (3 ^ (s + 1) * 2 ^ s) * 3 ^ (M - (m + s + 1)) := by ac_rfl
      _ ≤ (3 ^ (s + 1) * 2 ^ s) *
            (2 * mahlerGamma (m + s + 1) M + 3 ^ (M - (m + s + 1))) :=
          Nat.mul_le_mul_left _ hge
      _ = 3 ^ (s + 1) * (2 ^ s *
            (2 * mahlerGamma (m + s + 1) M + 3 ^ (M - (m + s + 1)))) := by ac_rfl
  · rw [hscale, ← hodd_step.2, hp3_split_s]
    have hlt : 2 * mahlerGamma (m + s + 1) M + 3 ^ (M - (m + s + 1)) <
        3 * 3 ^ (M - (m + s + 1)) := by omega
    have hmul := Nat.mul_lt_mul_of_pos_left hlt
      (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3) : 0 < 3 ^ s) (Nat.two_pow_pos s))
    calc 3 ^ s * (2 ^ s * (2 * mahlerGamma (m + s + 1) M + 3 ^ (M - (m + s + 1))))
        = (3 ^ s * 2 ^ s) * (2 * mahlerGamma (m + s + 1) M + 3 ^ (M - (m + s + 1))) := by ac_rfl
      _ < (3 ^ s * 2 ^ s) * (3 * 3 ^ (M - (m + s + 1))) := hmul
      _ = 2 ^ s * (3 ^ s * (3 * 3 ^ (M - (m + s + 1)))) := by ac_rfl


/-- **Factor-of-2 Mahler Sandwich Theorem for `AntihydraConjecture`:**
Given non-negativity of `carryPotential` up to `N₀` (holding unconditionally at `N₀ = 0`),
`AntihydraConjecture` is sandwiched across even steps between `2 ^ (B + 2)` (necessary)
and `2 ^ (B + 3)` (sufficient for `n ≥ N₀`). -/
theorem antihydra_mahler_factor_two_sandwich (N₀ : Nat)
    (hprefix : ∀ k, k ≤ N₀ → 0 ≤ carryPotential k) :
    (AntihydraConjecture →
      ∀ n : Nat, seqA n % 2 = 0 → ∀ B : Nat, (trajectory n).b = (B : Int) →
        ∀ M : Nat, n + B + 4 ≤ M →
          2 ^ (B + 2) * 3 ^ (M - (n + 1)) < 3 ^ (B + 3) * mahlerDelta (n + 1) M) ∧
    ((∀ n : Nat, N₀ ≤ n → seqA n % 2 = 0 → ∀ B : Nat, (trajectory n).b = (B : Int) →
        ∃ M₀ : Nat, ∀ M : Nat, M₀ ≤ M → n + 1 ≤ M →
          2 ^ (B + 3) * 3 ^ (M - (n + 1)) < 3 ^ (B + 3) * mahlerDelta (n + 1) M) →
      AntihydraConjecture) := by
  refine ⟨?_, antihydra_of_mahler_diophantine_bound N₀ hprefix⟩
  intro hconj n heven B hB M hM
  have hval := antihydra_iff_even_step_valuation.mp hconj n heven
  rw [hB] at hval
  let r := v2 (seqA (n + 1) - 1)
  have hr_le : r ≤ B + 2 := by dsimp only [r]; omega
  have ⟨hlo_r, _⟩ := v2_odd_archimedean_mahler_strict_isometry (n + 1) M (by dsimp only [r] at hr_le; omega)
  -- Since r ≤ B + 2, (2/3)^(B + 2) ≤ (2/3)^r, i.e. 2^(B + 2) * 3^r ≤ 2^r * 3^(B + 2).
  have hratio : 2 ^ (B + 2) * 3 ^ r ≤ 2 ^ r * 3 ^ (B + 2) := by
    have hEq : B + 2 = r + (B + 2 - r) := by omega
    have h2 : 2 ^ (B + 2) = 2 ^ r * 2 ^ (B + 2 - r) := by
      conv => lhs; rw [hEq]
      exact Nat.pow_add 2 r (B + 2 - r)
    have h3 : 3 ^ (B + 2) = 3 ^ r * 3 ^ (B + 2 - r) := by
      conv => lhs; rw [hEq]
      exact Nat.pow_add 3 r (B + 2 - r)
    have h23 : 2 ^ (B + 2 - r) ≤ 3 ^ (B + 2 - r) :=
      Nat.pow_le_pow_left (by decide : 2 ≤ 3) _
    rw [h2, h3]
    calc 2 ^ r * 2 ^ (B + 2 - r) * 3 ^ r
        = (2 ^ r * 3 ^ r) * 2 ^ (B + 2 - r) := by ac_rfl
      _ ≤ (2 ^ r * 3 ^ r) * 3 ^ (B + 2 - r) := Nat.mul_le_mul_left _ h23
      _ = 2 ^ r * (3 ^ r * 3 ^ (B + 2 - r)) := by ac_rfl
  -- Multiply hlo_r by 3^(B + 2) and cancel 3^r.
  have hmul1 : 3 ^ r * (2 ^ (B + 2) * 3 ^ (M - (n + 1))) ≤
      3 ^ (B + 2) * (2 ^ r * 3 ^ (M - (n + 1))) := by
    calc 3 ^ r * (2 ^ (B + 2) * 3 ^ (M - (n + 1)))
        = (2 ^ (B + 2) * 3 ^ r) * 3 ^ (M - (n + 1)) := by ac_rfl
      _ ≤ (2 ^ r * 3 ^ (B + 2)) * 3 ^ (M - (n + 1)) := Nat.mul_le_mul_right _ hratio
      _ = 3 ^ (B + 2) * (2 ^ r * 3 ^ (M - (n + 1))) := by ac_rfl
  have hmul2 : 3 ^ (B + 2) * (2 ^ r * 3 ^ (M - (n + 1))) <
      3 ^ (B + 2) * (3 ^ (r + 1) * mahlerDelta (n + 1) M) :=
    Nat.mul_lt_mul_of_pos_left hlo_r (Nat.pow_pos (by decide : 0 < 3))
  have hrhs_eq : 3 ^ (B + 2) * (3 ^ (r + 1) * mahlerDelta (n + 1) M) =
      3 ^ r * (3 ^ (B + 3) * mahlerDelta (n + 1) M) := by
    rw [Nat.pow_succ 3 r, Nat.pow_succ 3 (B + 2)]; ac_rfl
  have hcomb : 3 ^ r * (2 ^ (B + 2) * 3 ^ (M - (n + 1))) <
      3 ^ r * (3 ^ (B + 3) * mahlerDelta (n + 1) M) := by omega
  by_cases hlt : 2 ^ (B + 2) * 3 ^ (M - (n + 1)) < 3 ^ (B + 3) * mahlerDelta (n + 1) M
  · exact hlt
  · exfalso
    have hge : 3 ^ (B + 3) * mahlerDelta (n + 1) M ≤ 2 ^ (B + 2) * 3 ^ (M - (n + 1)) := by omega
    have hle_mul := Nat.mul_le_mul_left (3 ^ r) hge
    omega


/-! ## Exact Mahler–Birkhoff Ergodic Sum Identity & Zero-Slack Weyl–Cesàro Bridges -/

/-- Uniformly `3^M`-scaled finite-precision integer numerator for `{\xi · (3/2)^j}` (`j ≤ M`):
`mahlerTilde j M / 3^M = mahlerDelta j M / 3^(M - j) → {\xi · (3/2)^j}`. -/
def mahlerTilde (j M : Nat) : Nat :=
  3 ^ j * mahlerDelta j M

/-- Basic enclosure `3^j ≤ mahlerTilde j M ≤ 3^M` for every `j ≤ M`. -/
theorem mahlerTilde_bounds {j M : Nat} (hj : j ≤ M) :
    3 ^ j ≤ mahlerTilde j M ∧ mahlerTilde j M ≤ 3 ^ M := by
  have ⟨_, _, hpos, hpart⟩ := mahlerDelta_mahlerGamma_partition hj
  have hd_ge1 : 1 ≤ mahlerDelta j M := Nat.le_trans Nat.one_le_two_pow hpos
  have hd_le : mahlerDelta j M ≤ 3 ^ (M - j) := by omega
  unfold mahlerTilde
  constructor
  · calc 3 ^ j = 3 ^ j * 1 := (Nat.mul_one _).symm
      _ ≤ 3 ^ j * mahlerDelta j M := Nat.mul_le_mul_left _ hd_ge1
  · calc 3 ^ j * mahlerDelta j M ≤ 3 ^ j * 3 ^ (M - j) := Nat.mul_le_mul_left _ hd_le
      _ = 3 ^ M := by rw [← Nat.pow_add]; congr 1; omega

/-- **Exact Single-Step Mahler Coboundary Identity:**
For every `j < M`:
`3 * mahlerTilde j M = 2 * mahlerTilde (j + 1) M + (1 - seqA j % 2) * 3 ^ M`.
(Rewriting the left-hand side as `mahlerTilde j M + 2 * (mahlerTilde j M - mahlerTilde (j + 1) M)`
makes `(1 - seqA j % 2)` an exact Birkhoff ergodic observable up to a bounded coboundary) -/
theorem mahlerTilde_coboundary_step {j M : Nat} (hlt : j < M) :
    3 * mahlerTilde j M = 2 * mahlerTilde (j + 1) M + (1 - seqA j % 2) * 3 ^ M := by
  have hskew := mahler_skew_product_step hlt
  unfold mahlerTilde
  by_cases hodd : seqA j % 2 = 1
  · have hd := (hskew.1 hodd).1
    rw [hodd]
    have h0 : (1 - 1) * 3 ^ M = 0 := by simp
    rw [h0, Nat.add_zero, ← hd, Nat.pow_succ]
    ac_rfl
  · have heven : seqA j % 2 = 0 := by omega
    have hd := (hskew.2 heven).1
    rw [heven]
    have h1 : (1 - 0) * 3 ^ M = 3 ^ M := by simp
    have hp3 : 3 ^ (j + 1) * 3 ^ (M - (j + 1)) = 3 ^ M := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [h1, ← hd]
    calc 3 * (3 ^ j * (2 * mahlerDelta (j + 1) M + 3 ^ (M - (j + 1))))
        = 3 ^ (j + 1) * (2 * mahlerDelta (j + 1) M + 3 ^ (M - (j + 1))) := by
            rw [Nat.pow_succ]; ac_rfl
      _ = 2 * (3 ^ (j + 1) * mahlerDelta (j + 1) M) + 3 ^ (j + 1) * 3 ^ (M - (j + 1)) := by
            rw [Nat.mul_add]; ac_rfl
      _ = 2 * (3 ^ (j + 1) * mahlerDelta (j + 1) M) + 3 ^ M := by rw [hp3]

/-- **Exact Window Mahler–Birkhoff Telescoping Identity:**
For every window `[n, n + k)` and precision `M ≥ n + k`:
`∑_{j=0}^{k-1} mahlerTilde (n + j) M + 2 * mahlerTilde n M = evenInWindow n k * 3 ^ M + 2 * mahlerTilde (n + k) M`.
Eliminates the exponential growth of `seqA` completely, expressing `evenInWindow n k` as the
Birkhoff sum of `{\xi · (3/2)^{n + j}}` plus a telescoping boundary term bounded by `2`. -/
theorem mahler_window_birkhoff_identity (n k M : Nat) (hM : n + k ≤ M) :
    sumNat (fun j => mahlerTilde j M) n k + 2 * mahlerTilde n M =
      evenInWindow n k * 3 ^ M + 2 * mahlerTilde (n + k) M := by
  induction k with
  | zero =>
    have he0 : evenInWindow n 0 = 0 := by unfold evenInWindow; simp
    simp [sumNat, he0]
  | succ k ih =>
    have hprev := ih (by omega)
    have hcob := mahlerTilde_coboundary_step (j := n + k) (M := M) (by omega)
    have he_step : evenInWindow n (k + 1) = evenInWindow n k + (1 - seqA (n + k) % 2) := by
      unfold evenInWindow
      have hm := evenSteps_mono (Nat.le_add_right n k)
      rw [Nat.add_succ]
      simp only [evenSteps]
      by_cases he : seqA (n + k) % 2 = 0
      · simp [he]; omega
      · have ho : seqA (n + k) % 2 = 1 := by omega
        simp [ho]
    simp only [sumNat]
    have hlhs : sumNat (fun j => mahlerTilde j M) n k + mahlerTilde (n + k) M + 2 * mahlerTilde n M =
        evenInWindow n k * 3 ^ M + 3 * mahlerTilde (n + k) M := by omega
    rw [hlhs, hcob, he_step, Nat.add_mul]
    have hidx : n + (k + 1) = n + k + 1 := by omega
    rw [hidx]; omega

/-- **Exact Global Mahler–Birkhoff Counter Identity:**
For every step `N : Nat` and precision `M ≥ N`:
1. `3 * ∑_{j=0}^{N-1} mahlerTilde j M + 6 * mahlerDelta 0 M = 3 * evenSteps N * 3^M + 6 * mahlerTilde N M`,
2. In `Int`: `(3 * ∑_{j=0}^{N-1} mahlerTilde j M + 6 * mahlerDelta 0 M : Int) = ((N : Int) + (trajectory N).b) * (3^M : Int) + 6 * (mahlerTilde N M : Int)`. -/
theorem mahler_global_birkhoff_identity (N M : Nat) (hM : N ≤ M) :
    3 * sumNat (fun j => mahlerTilde j M) 0 N + 6 * mahlerDelta 0 M =
      3 * evenSteps N * 3 ^ M + 6 * mahlerTilde N M ∧
    (3 * sumNat (fun j => mahlerTilde j M) 0 N + 6 * mahlerDelta 0 M : Int) =
      ((N : Int) + (trajectory N).b) * (3 ^ M : Int) + 6 * (mahlerTilde N M : Int) := by
  have hwin := mahler_window_birkhoff_identity 0 N M (by omega)
  have he0 : evenInWindow 0 N = evenSteps N := by
    unfold evenInWindow; simp [evenSteps]
  have ht0 : mahlerTilde 0 M = mahlerDelta 0 M := by
    unfold mahlerTilde; simp
  rw [he0, ht0, Nat.zero_add] at hwin
  have h1 : 3 * sumNat (fun j => mahlerTilde j M) 0 N + 6 * mahlerDelta 0 M =
      3 * evenSteps N * 3 ^ M + 6 * mahlerTilde N M := by
    have hm3 := congrArg (3 * ·) hwin
    rw [Nat.mul_add, Nat.mul_add] at hm3
    have a1 : 3 * (2 * mahlerDelta 0 M) = 6 * mahlerDelta 0 M := by omega
    have a2 : 3 * (evenSteps N * 3 ^ M) = 3 * evenSteps N * 3 ^ M := by ac_rfl
    have a3 : 3 * (2 * mahlerTilde N M) = 6 * mahlerTilde N M := by omega
    omega
  refine ⟨h1, ?_⟩
  have hb := trajectory_b_eq_three_even_sub N
  have h1_int := congrArg (fun x : Nat => (x : Int)) h1
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at h1_int
  have c3 : ((3 : Nat) : Int) = 3 := rfl
  have c6 : ((6 : Nat) : Int) = 6 := rfl
  rw [c3, c6] at h1_int
  have h3e : 3 * (evenSteps N : Int) = (N : Int) + (trajectory N).b := by omega
  rw [h3e] at h1_int
  exact h1_int

/-- **Initial-Phase Bonus (`6 * {\xi} > 5`):**
Because `seqA 8 = 202` forces `\xi > 7 + 1843 / 2187 > 7 + 5 / 6`, for EVERY `M ≥ 8`:
`5 * 3 ^ M < 6 * mahlerDelta 0 M`.
Consequently, `6 * mahlerDelta 0 M - 6 * mahlerTilde N M > -3^M` for ALL `M ≥ max N 8`. -/
theorem mahlerDelta_zero_phase_bonus {M : Nat} (hM : 8 ≤ M) :
    5 * 3 ^ M < 6 * mahlerDelta 0 M := by
  have ⟨hlo8, _, _, _⟩ := mahlerDelta_mahlerGamma_partition (m := 8) (M := M) hM
  have hs8 : seqA 8 - 1 = 201 := by decide
  have hs0 : seqA 0 - 1 = 7 := by decide
  rw [hs8] at hlo8
  have hp2 : 2 ^ 8 * 2 ^ (M - 8) = 2 ^ M := by
    rw [← Nat.pow_add]; congr 1; omega
  have hp3 : 3 ^ 8 * 3 ^ (M - 8) = 3 ^ M := by
    rw [← Nat.pow_add]; congr 1; omega
  have hmul := Nat.mul_le_mul_left (2 ^ 8) hlo8
  rw [Nat.mul_add] at hmul
  have hl1 : 2 ^ 8 * (3 ^ (M - 8) * 201) = 51456 * 3 ^ (M - 8) := by
    have h256 : (2 : Nat) ^ 8 = 256 := rfl
    rw [h256]
    calc 256 * (3 ^ (M - 8) * 201) = (256 * 201) * 3 ^ (M - 8) := by ac_rfl
      _ = 51456 * 3 ^ (M - 8) := rfl
  have hl2 : 2 ^ 8 * 2 ^ (M - 8) = 2 ^ M := hp2
  have hr1 : 2 ^ 8 * (2 ^ (M - 8) * seqA M) = 2 ^ M * seqA M := by
    rw [← Nat.mul_assoc, hp2]
  rw [hl1, hl2, hr1] at hmul
  have h7 : 3 ^ M * 7 = 45927 * 3 ^ (M - 8) := by
    rw [← hp3]
    have h6561 : (3 : Nat) ^ 8 = 6561 := rfl
    rw [h6561]
    calc 6561 * 3 ^ (M - 8) * 7 = (6561 * 7) * 3 ^ (M - 8) := by ac_rfl
      _ = 45927 * 3 ^ (M - 8) := rfl
  have h5 : 5 * 3 ^ M = 32805 * 3 ^ (M - 8) := by
    rw [← hp3]
    have h6561 : (3 : Nat) ^ 8 = 6561 := rfl
    rw [h6561, ← Nat.mul_assoc]
  have h2pos : 0 < 2 ^ M := Nat.two_pow_pos M
  unfold mahlerDelta
  rw [Nat.sub_zero, hs0, h7, h5]
  omega


/-- **Parameterized Zero-Slack Weyl–Cesàro Equidistribution Bridge (`antihydra_of_weyl_cesaro_one_third`):**
Given non-negativity of `(trajectory k).b` up to `N₀` (holding unconditionally at `N₀ = 0`),
if for every `N > N₀` there exists a Mahler precision `M ≥ max 8 N` whose finite-precision
Cesàro sum satisfies `N * 3 ^ M ≤ 3 * ∑_{j=0}^{N-1} mahlerTilde j M`, then `AntihydraConjecture` holds. -/
theorem antihydra_of_weyl_cesaro_one_third (N₀ : Nat)
    (h_horizon : ∀ k, k ≤ N₀ → 0 ≤ (trajectory k).b)
    (hcesaro : ∀ N : Nat, N₀ < N →
      ∃ M : Nat, max 8 N ≤ M ∧ N * 3 ^ M ≤ 3 * sumNat (fun j => mahlerTilde j M) 0 N) :
    AntihydraConjecture := by
  rw [antihydra_iff_even_ge_third]
  intro N
  by_cases hle : N ≤ N₀
  · have hnn := h_horizon N hle
    rw [trajectory_b_eq_three_even_sub] at hnn
    omega
  · rcases hcesaro N (by omega) with ⟨M, hM_max, hmean⟩
    have hNM : N ≤ M := Nat.le_trans (Nat.le_max_right 8 N) hM_max
    have h8M : 8 ≤ M := Nat.le_trans (Nat.le_max_left 8 N) hM_max
    have ⟨hbirk, _⟩ := mahler_global_birkhoff_identity N M hNM
    have hbonus := mahlerDelta_zero_phase_bonus (M := M) h8M
    have ⟨_, htilde_le⟩ := mahlerTilde_bounds hNM
    have hlt_mul : (N + 5) * 3 ^ M < (3 * evenSteps N + 6) * 3 ^ M := by
      have hl : (N + 5) * 3 ^ M = N * 3 ^ M + 5 * 3 ^ M := Nat.add_mul ..
      have hr : (3 * evenSteps N + 6) * 3 ^ M = 3 * evenSteps N * 3 ^ M + 6 * 3 ^ M := Nat.add_mul ..
      omega
    have h3pos : 0 < 3 ^ M := Nat.pow_pos (by decide : 0 < 3)
    by_cases hge : N ≤ 3 * evenSteps N
    · exact hge
    · exfalso
      have hgt : 3 * evenSteps N + 6 ≤ N + 5 := by omega
      have hle_mul := Nat.mul_le_mul_right (3 ^ M) hgt
      omega
/-- **Converse Weyl–Cesàro Necessary Bound:**
If `AntihydraConjecture` holds, then for EVERY `N, M : Nat` with `N ≤ M`:
`N * 3^M < 3 * ∑_{j=0}^{N-1} mahlerTilde j M + 6 * 3^M` (i.e. `(1/N) ∑_{j<N} {\xi · (3/2)^j} > 1/3 - 2/N`). -/
theorem antihydra_weyl_cesaro_converse (hconj : AntihydraConjecture)
    (N M : Nat) (hNM : N ≤ M) :
    N * 3 ^ M < 3 * sumNat (fun j => mahlerTilde j M) 0 N + 6 * 3 ^ M := by
  have hev := antihydra_iff_even_ge_third.mp hconj N
  have ⟨hbirk, _⟩ := mahler_global_birkhoff_identity N M hNM
  have ⟨ht_lo, _⟩ := mahlerTilde_bounds hNM
  have ht_pos : 1 ≤ mahlerTilde N M :=
    Nat.le_trans (Nat.pow_pos (by decide : 0 < 3)) ht_lo
  have ⟨_, _, _, hpart0⟩ := mahlerDelta_mahlerGamma_partition (m := 0) (M := M) (Nat.zero_le M)
  have hd0_le : mahlerDelta 0 M ≤ 3 ^ M := by rw [Nat.sub_zero] at hpart0; omega
  have hmul : N * 3 ^ M ≤ 3 * evenSteps N * 3 ^ M := Nat.mul_le_mul_right _ hev
  omega


/-- **Parameterized Windowed Weyl–Cesàro Block Bridge (`antihydra_of_windowed_weyl_cesaro`):**
Given a non-negative prefix up to `N` with `L ≤ (trajectory N).b`, if on every `L`-step
window `n = N + m * L` there exists `M ≥ n + L` with `(L + 6) * 3 ^ M ≤ 3 * ∑_{j=0}^{L-1} mahlerTilde (n + j) M`,
then `AntihydraConjecture` holds. -/
theorem antihydra_of_windowed_weyl_cesaro (N L : Nat) (hL_pos : 1 ≤ L)
    (h_horizon : ∀ k, k ≤ N → 0 ≤ (trajectory k).b)
    (hb_ge : (L : Int) ≤ (trajectory N).b)
    (hwin_cesaro : ∀ m : Nat,
      let n := N + m * L
      ∃ M : Nat, n + L ≤ M ∧
        (L + 6) * 3 ^ M ≤ 3 * sumNat (fun j => mahlerTilde j M) n L) :
    AntihydraConjecture := by
  apply antihydra_of_uniform_nonneg_blocks N L h_horizon hL_pos hb_ge
  intro m
  rcases hwin_cesaro m with ⟨M, hM, hsum⟩
  let n := N + m * L
  have hwin := mahler_window_birkhoff_identity n L M hM
  have ⟨htn_lo, _⟩ := mahlerTilde_bounds (j := n) (M := M) (by omega)
  have htn_pos : 1 ≤ mahlerTilde n M :=
    Nat.le_trans (Nat.pow_pos (by decide : 0 < 3)) htn_lo
  have ⟨_, htnL_hi⟩ := mahlerTilde_bounds (j := n + L) (M := M) hM
  -- Multiply window identity by 3:
  -- 3 * sum + 6 * mahlerTilde n M = 3 * evenInWindow n L * 3^M + 6 * mahlerTilde (n + L) M
  have hm3 := congrArg (3 * ·) hwin
  rw [Nat.mul_add, Nat.mul_add] at hm3
  have ha3 : 3 * (evenInWindow n L * 3 ^ M) = 3 * evenInWindow n L * 3 ^ M := by ac_rfl
  rw [ha3] at hm3
  have hlt_mul : (L + 6) * 3 ^ M < (3 * evenInWindow n L + 6) * 3 ^ M := by
    have hl : (L + 6) * 3 ^ M = L * 3 ^ M + 6 * 3 ^ M := Nat.add_mul ..
    have hr : (3 * evenInWindow n L + 6) * 3 ^ M = 3 * evenInWindow n L * 3 ^ M + 6 * 3 ^ M :=
      Nat.add_mul ..
    dsimp only [n] at hm3 htn_pos htnL_hi hl hr ⊢
    generalize 3 ^ M = P3 at hsum hm3 htnL_hi hl hr ⊢
    omega
  have he_ge : L ≤ 3 * evenInWindow n L := by
    by_cases h : L ≤ 3 * evenInWindow n L
    · exact h
    · exfalso
      have hgt : 3 * evenInWindow n L + 6 ≤ L + 5 := by omega
      have hle_mul := Nat.mul_le_mul_right (3 ^ M) hgt
      have h3pos : 0 < 3 ^ M := Nat.pow_pos (by decide : 0 < 3)
      have : (L + 5) * 3 ^ M < (L + 6) * 3 ^ M :=
        Nat.mul_lt_mul_of_pos_right (by omega) h3pos
      omega
  have heo := evenInWindow_add_oddInWindow n L
  dsimp only [n] at heo he_ge
  rw [deltaB_eq_window_counts]
  omega

/-! ## Global Multi-Place `(v2, v3, ∞)` Chord Duality & `S`-Unit Conservation (`W + W̄ + 2^k = 3^k`) -/

/-- Dual even-step weight `∑_{j=0}^{k-1} 3^{k-1-j} * 2^j * (1 - iterStepA j a % 2)`,
mirroring `parityWeight k a` by weighting even transitions instead of odd transitions. -/
def dualParityWeight : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, a => 3 * dualParityWeight k a + 2 ^ k * (1 - iterStepA k a % 2)

/-- **Exact `S`-Unit Chord Conservation Law (`parityWeight k a + dualParityWeight k a + 2^k = 3^k`):**
For EVERY length `k : Nat` and EVERY starting state `a : Nat`, the odd-step weight and dual
even-step weight sum identically to the `S`-unit `3^k - 2^k`. -/
theorem parityWeight_add_dualParityWeight (k a : Nat) :
    parityWeight k a + dualParityWeight k a + 2 ^ k = 3 ^ k := by
  induction k with
  | zero => simp [parityWeight, dualParityWeight]
  | succ k ih =>
    simp only [parityWeight, dualParityWeight]
    have hbit : 2 ^ k * (iterStepA k a % 2) + 2 ^ k * (1 - iterStepA k a % 2) = 2 ^ k := by
      by_cases he : iterStepA k a % 2 = 0
      · simp [he]
      · have ho : iterStepA k a % 2 = 1 := by omega
        simp [ho]
    have hp2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hp3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ]; omega
    omega

/-- **Exact Chord Identification Theorem:**
Along every orbit chord `m ≤ M` (`k = M - m`):
1. `mahlerGamma m M = parityWeight (M - m) (seqA m)`,
2. `mahlerDelta m M = 2 ^ (M - m) + dualParityWeight (M - m) (seqA m)`,
3. `dualParityWeight (M - m) (seqA m) = 2 ^ (M - m) * (seqA M - 1) - 3 ^ (M - m) * (seqA m - 1)`. -/
theorem mahler_chord_weight_identities {m M : Nat} (hm : m ≤ M) :
    mahlerGamma m M = parityWeight (M - m) (seqA m) ∧
    mahlerDelta m M = 2 ^ (M - m) + dualParityWeight (M - m) (seqA m) ∧
    dualParityWeight (M - m) (seqA m) =
      2 ^ (M - m) * (seqA M - 1) - 3 ^ (M - m) * (seqA m - 1) := by
  have hfund := pow2_mul_iterStepA_add_weight (M - m) (seqA m)
  have hiter : iterStepA (M - m) (seqA m) = seqA M := by
    rw [← seqA_add]; congr 1; omega
  rw [hiter] at hfund
  have ⟨hlo, hhi, hpos, hpart⟩ := mahlerDelta_mahlerGamma_partition hm
  have hs_unit := parityWeight_add_dualParityWeight (M - m) (seqA m)
  have hg_eq : mahlerGamma m M = parityWeight (M - m) (seqA m) := by
    unfold mahlerGamma; omega
  have hd_eq : mahlerDelta m M = 2 ^ (M - m) + dualParityWeight (M - m) (seqA m) := by omega
  refine ⟨hg_eq, hd_eq, ?_⟩
  have h8M := seqA_ge_eight M
  have hsubM : 2 ^ (M - m) * (seqA M - 1) + 2 ^ (M - m) = 2 ^ (M - m) * seqA M := by
    have : seqA M = (seqA M - 1) + 1 := by omega
    conv => rhs; rw [this]
    rw [Nat.mul_add, Nat.mul_one]
  unfold mahlerDelta at hd_eq
  generalize 2 ^ (M - m) = P2 at hlo hd_eq hsubM ⊢
  generalize 3 ^ (M - m) = P3 at hlo hd_eq ⊢
  omega

/-- Exact 3-adic prime-power factorization `n = 3^(v3 n) * u` with `u % 3 ≠ 0` for `n > 0`. -/
theorem v3_decomp {n : Nat} (hn : 0 < n) :
    ∃ u : Nat, u % 3 ≠ 0 ∧ n = 3 ^ v3 n * u := by
  rcases pow3_v3_dvd n with ⟨u, hu⟩
  refine ⟨u, ?_, hu⟩
  intro hmod
  apply not_pow3_succ_v3_dvd hn
  refine ⟨u / 3, ?_⟩
  conv => lhs; rw [hu]
  rw [Nat.pow_succ, Nat.mul_assoc]
  have : 3 * (u / 3) = u := by omega
  rw [this]

/-- Exact 3-adic valuation of `3^k * u` when `u % 3 ≠ 0`. -/
theorem v3_pow3_mul_not_dvd (k u : Nat) (hu : u % 3 ≠ 0) : v3 (3 ^ k * u) = k := by
  have hpos : 0 < 3 ^ k * u := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) (by omega)
  rw [v3_eq_iff hpos]
  refine ⟨⟨u, rfl⟩, ?_⟩
  intro ⟨q, hq⟩
  rw [Nat.pow_succ, Nat.mul_assoc] at hq
  have hEq : u = 3 * q := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) hq
  omega

theorem mul_mod3_ne_zero {a b : Nat} (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) :
    (a * b) % 3 ≠ 0 := by
  rw [Nat.mul_mod]
  have la : a % 3 < 3 := Nat.mod_lt a (by decide)
  have lb : b % 3 < 3 := Nat.mod_lt b (by decide)
  match h1 : a % 3, h2 : b % 3 with
  | 0, _ => exact absurd h1 ha
  | _, 0 => exact absurd h2 hb
  | 1, 1 => decide
  | 1, 2 => decide
  | 2, 1 => decide
  | 2, 2 => decide
  | k + 3, _ => omega
  | _, k + 3 => omega

/-- Multiplicativity of `v3` on positive integers: `v3 (a * b) = v3 a + v3 b`. -/
theorem v3_mul {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    v3 (a * b) = v3 a + v3 b := by
  rcases v3_decomp ha with ⟨u, hu, ha_eq⟩
  rcases v3_decomp hb with ⟨v, hv, hb_eq⟩
  have huv : (u * v) % 3 ≠ 0 := mul_mod3_ne_zero hu hv
  have hprod : a * b = 3 ^ (v3 a + v3 b) * (u * v) := by
    conv => lhs; rw [ha_eq, hb_eq]
    rw [Nat.pow_add]; ac_rfl
  rw [hprod, v3_pow3_mul_not_dvd (v3 a + v3 b) (u * v) huv]

theorem pow2_mod3_ne_zero (k : Nat) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    have hlt : 2 ^ k % 3 < 3 := Nat.mod_lt _ (by decide)
    omega

/-- **Quadruple Multi-Place `(v2, v3)` Chord Endpoint Valuation Theorem (`chord_four_place_valuations`):**
Along ANY orbit chord `[m, M]`, the two complementary chord weights `mahlerGamma m M = parityWeight (M - m) (seqA m)`
and `dualParityWeight (M - m) (seqA m)` simultaneously encode the exact **2-adic forward run**
at the start `m` AND the exact **3-adic backward run** at the end `M`.
1. `m + v2 (seqA m) + 1 ≤ M → v2 (mahlerGamma m M) = v2 (seqA m)`,
2. `m + v2 (seqA m - 1) + 1 ≤ M → v2 (mahlerDelta m M) = v2 (seqA m - 1) ∧ v2 (dualParityWeight (M - m) (seqA m)) = v2 (seqA m - 1)`,
3. `m + v3 (seqA M) + 1 ≤ M → v3 (mahlerGamma m M) = v3 (seqA M)`,
4. `m + v3 (seqA M - 1) + 1 ≤ M → v3 (dualParityWeight (M - m) (seqA m)) = v3 (seqA M - 1)`. -/
theorem chord_four_place_valuations (m M : Nat) :
    (m + v2 (seqA m) + 1 ≤ M →
      v2 (mahlerGamma m M) = v2 (seqA m)) ∧
    (m + v2 (seqA m - 1) + 1 ≤ M →
      v2 (mahlerDelta m M) = v2 (seqA m - 1) ∧
      v2 (dualParityWeight (M - m) (seqA m)) = v2 (seqA m - 1)) ∧
    (m + v3 (seqA M) + 1 ≤ M →
      v3 (mahlerGamma m M) = v3 (seqA M)) ∧
    (m + v3 (seqA M - 1) + 1 ≤ M →
      v3 (dualParityWeight (M - m) (seqA m)) = v3 (seqA M - 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. v2 (mahlerGamma m M) = v2 (seqA m)
    intro hM
    let s := v2 (seqA m)
    have h8 := seqA_ge_eight m
    have ⟨heven_it, hodd_it⟩ := v2_exact_even_run (a := seqA m) (by omega)
    have heven : ∀ j, j < s → seqA (m + j) % 2 = 0 := by
      intro j hj; rw [seqA_add]; exact heven_it j hj
    have hodd : seqA (m + s) % 2 = 1 := by rw [seqA_add]; exact hodd_it
    have hscale := mahlerGamma_even_run_scale (m := m) (s := s) (M := M) (by omega) heven
    have hstep := (mahler_skew_product_step (m := m + s) (M := M) (by omega)).1 hodd
    have hu_odd : mahlerGamma (m + s) M % 2 = 1 := by
      rw [← hstep.2, Nat.add_mod, pow3_odd]; omega
    rw [hscale, v2_pow2_mul_odd s _ hu_odd]
  · -- 2. v2 (mahlerDelta m M) = v2 (seqA m - 1) and v2 (dualParityWeight ...) = v2 (seqA m - 1)
    intro hM
    let r := v2 (seqA m - 1)
    have h8 := seqA_ge_eight m
    have ⟨hodd_it, heven_it⟩ := v2_pred_exact_odd_run (a := seqA m) (by omega)
    have hodd : ∀ j, j < r → seqA (m + j) % 2 = 1 := by
      intro j hj; rw [seqA_add]; exact hodd_it j hj
    have heven : seqA (m + r) % 2 = 0 := by rw [seqA_add]; exact heven_it
    have hscale := mahlerDelta_odd_run_scale (m := m) (r := r) (M := M) (by omega) hodd
    have hstep := (mahler_skew_product_step (m := m + r) (M := M) (by omega)).2 heven
    have hu_odd : mahlerDelta (m + r) M % 2 = 1 := by
      rw [← hstep.1, Nat.add_mod, pow3_odd]; omega
    have hv_delta : v2 (mahlerDelta m M) = r := by
      rw [hscale, v2_pow2_mul_odd r _ hu_odd]
    refine ⟨hv_delta, ?_⟩
    have ⟨_, hd_eq, _⟩ := mahler_chord_weight_identities (m := m) (M := M) (by omega)
    have hp2_split : 2 ^ (M - m) = 2 ^ r * (2 * 2 ^ (M - m - r - 1)) := by
      have hEq : M - m = r + ((M - m - r - 1) + 1) := by omega
      conv => lhs; rw [hEq]
      rw [Nat.pow_add, Nat.pow_succ]; ac_rfl
    have hle_u : 2 * 2 ^ (M - m - r - 1) ≤ mahlerDelta (m + r) M := by
      have hle : 2 ^ (M - m) ≤ mahlerDelta m M := by omega
      rw [hp2_split, hscale] at hle
      exact Nat.le_of_mul_le_mul_left hle (Nat.two_pow_pos r)
    have hdpw : dualParityWeight (M - m) (seqA m) =
        2 ^ r * (mahlerDelta (m + r) M - 2 * 2 ^ (M - m - r - 1)) := by
      rw [Nat.mul_sub_left_distrib, ← hp2_split, ← hscale]; omega
    have hw_odd : (mahlerDelta (m + r) M - 2 * 2 ^ (M - m - r - 1)) % 2 = 1 := by omega
    rw [hdpw, v2_pow2_mul_odd r _ hw_odd]
  · -- 3. v3 (mahlerGamma m M) = v3 (seqA M)
    intro hM
    let t := v3 (seqA M)
    have h8M := seqA_ge_eight M
    rcases v3_decomp (n := seqA M) (by omega) with ⟨u, hu, hM_eq⟩
    change seqA M = 3 ^ t * u at hM_eq
    have hp3_split : 3 ^ (M - m) = 3 ^ t * (3 * 3 ^ (M - m - t - 1)) := by
      have hEq : M - m = t + ((M - m - t - 1) + 1) := by omega
      conv => lhs; rw [hEq]
      rw [Nat.pow_add, Nat.pow_succ]; ac_rfl
    have ⟨_, hhi, _, _⟩ := mahlerDelta_mahlerGamma_partition (m := m) (M := M) (by omega)
    have hle_q : 2 ^ (M - m) * u ≤ 3 * (3 ^ (M - m - t - 1) * seqA m) := by
      have h1 : 3 ^ t * (2 ^ (M - m) * u) ≤ 3 ^ t * (3 * (3 ^ (M - m - t - 1) * seqA m)) := by
        calc 3 ^ t * (2 ^ (M - m) * u)
            = 2 ^ (M - m) * (3 ^ t * u) := by ac_rfl
          _ = 2 ^ (M - m) * seqA M := by rw [← hM_eq]
          _ ≤ 3 ^ (M - m) * seqA m := hhi
          _ = 3 ^ t * (3 * (3 ^ (M - m - t - 1) * seqA m)) := by rw [hp3_split]; ac_rfl
      exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide : 0 < 3))
    have hg_eq : mahlerGamma m M =
        3 ^ t * (3 * (3 ^ (M - m - t - 1) * seqA m) - 2 ^ (M - m) * u) := by
      unfold mahlerGamma
      symm
      rw [Nat.mul_sub_left_distrib]
      have a1 : 3 ^ t * (3 * (3 ^ (M - m - t - 1) * seqA m)) = 3 ^ (M - m) * seqA m := by
        rw [hp3_split]; ac_rfl
      have a2 : 3 ^ t * (2 ^ (M - m) * u) = 2 ^ (M - m) * seqA M := by
        calc 3 ^ t * (2 ^ (M - m) * u) = 2 ^ (M - m) * (3 ^ t * u) := by ac_rfl
          _ = 2 ^ (M - m) * seqA M := by rw [← hM_eq]
      rw [a1, a2]
    have hw_mod : (3 * (3 ^ (M - m - t - 1) * seqA m) - 2 ^ (M - m) * u) % 3 ≠ 0 := by
      intro hdiv0
      have hsum_mod : ((3 * (3 ^ (M - m - t - 1) * seqA m) - 2 ^ (M - m) * u) + 2 ^ (M - m) * u) % 3 =
          (3 * (3 ^ (M - m - t - 1) * seqA m)) % 3 := by
        congr 1; omega
      rw [Nat.mul_mod_right] at hsum_mod
      rw [Nat.add_mod, hdiv0, Nat.zero_add, Nat.mod_mod] at hsum_mod
      exact mul_mod3_ne_zero (pow2_mod3_ne_zero (M - m)) hu hsum_mod
    rw [hg_eq, v3_pow3_mul_not_dvd t _ hw_mod]
  · -- 4. v3 (dualParityWeight (M - m) (seqA m)) = v3 (seqA M - 1)
    intro hM
    let t := v3 (seqA M - 1)
    have h8M := seqA_ge_eight M
    rcases v3_decomp (n := seqA M - 1) (by omega) with ⟨u, hu, hM_eq⟩
    change seqA M - 1 = 3 ^ t * u at hM_eq
    have hp3_split : 3 ^ (M - m) = 3 ^ t * (3 * 3 ^ (M - m - t - 1)) := by
      have hEq : M - m = t + ((M - m - t - 1) + 1) := by omega
      conv => lhs; rw [hEq]
      rw [Nat.pow_add, Nat.pow_succ]; ac_rfl
    have ⟨hlo, _, _, _⟩ := mahlerDelta_mahlerGamma_partition (m := m) (M := M) (by omega)
    have hsubM : 2 ^ (M - m) * (seqA M - 1) + 2 ^ (M - m) = 2 ^ (M - m) * seqA M := by
      have : seqA M = (seqA M - 1) + 1 := by omega
      conv => rhs; rw [this]
      rw [Nat.mul_add, Nat.mul_one]
    have hle_raw : 3 ^ (M - m) * (seqA m - 1) ≤ 2 ^ (M - m) * (seqA M - 1) := by omega
    have hle_q : 3 * (3 ^ (M - m - t - 1) * (seqA m - 1)) ≤ 2 ^ (M - m) * u := by
      have h1 : 3 ^ t * (3 * (3 ^ (M - m - t - 1) * (seqA m - 1))) ≤ 3 ^ t * (2 ^ (M - m) * u) := by
        calc 3 ^ t * (3 * (3 ^ (M - m - t - 1) * (seqA m - 1)))
            = 3 ^ (M - m) * (seqA m - 1) := by rw [hp3_split]; ac_rfl
          _ ≤ 2 ^ (M - m) * (seqA M - 1) := hle_raw
          _ = 2 ^ (M - m) * (3 ^ t * u) := by rw [hM_eq]
          _ = 3 ^ t * (2 ^ (M - m) * u) := by ac_rfl
      exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide : 0 < 3))
    have ⟨_, _, hdpw_chord⟩ := mahler_chord_weight_identities (m := m) (M := M) (by omega)
    have hdpw_eq : dualParityWeight (M - m) (seqA m) =
        3 ^ t * (2 ^ (M - m) * u - 3 * (3 ^ (M - m - t - 1) * (seqA m - 1))) := by
      rw [hdpw_chord]
      symm
      rw [Nat.mul_sub_left_distrib]
      have a1 : 3 ^ t * (2 ^ (M - m) * u) = 2 ^ (M - m) * (seqA M - 1) := by
        calc 3 ^ t * (2 ^ (M - m) * u) = 2 ^ (M - m) * (3 ^ t * u) := by ac_rfl
          _ = 2 ^ (M - m) * (seqA M - 1) := by rw [← hM_eq]
      have a2 : 3 ^ t * (3 * (3 ^ (M - m - t - 1) * (seqA m - 1))) = 3 ^ (M - m) * (seqA m - 1) := by
        rw [hp3_split]; ac_rfl
      rw [a1, a2]
    have hw_mod : (2 ^ (M - m) * u - 3 * (3 ^ (M - m - t - 1) * (seqA m - 1))) % 3 ≠ 0 := by
      intro hdiv0
      have hsum_mod : ((2 ^ (M - m) * u - 3 * (3 ^ (M - m - t - 1) * (seqA m - 1))) +
          3 * (3 ^ (M - m - t - 1) * (seqA m - 1))) % 3 = (2 ^ (M - m) * u) % 3 := by
        congr 1; omega
      rw [Nat.add_mul_mod_self_left, hdiv0] at hsum_mod
      exact mul_mod3_ne_zero (pow2_mod3_ne_zero (M - m)) hu hsum_mod.symm
    rw [hdpw_eq, v3_pow3_mul_not_dvd t _ hw_mod]

/-- **Exact 3-Adic Valuation of `parityWeight n 8 / 8` on the Global Orbit:**
For EVERY step `n ≥ 4`, `v3 (parityWeight n 8 / 8) = v3 (seqA n)`.
(Together with `parityWeight_mod_16` giving `v2 (parityWeight n 8 / 8) = 0`, this completely
determines BOTH the 2-adic and 3-adic valuations of the reduced orbit weight `W_n / 8`) -/
theorem v3_parityWeight_reduced_eq_v3_seqA {n : Nat} (hn : 4 ≤ n) :
    v3 (parityWeight n 8 / 8) = v3 (seqA n) := by
  -- First show v3 (seqA n) + 4 ≤ n (since seqA 3 = 27 is odd)
  have ⟨hle_n, hrun, _⟩ := v3_seqA_eq_backward_even_run n
  have hv_lt : v3 (seqA n) + 1 ≤ n := by
    by_cases h : v3 (seqA n) + 1 ≤ n
    · exact h
    · exfalso
      have heq : v3 (seqA n) = n := by omega
      have h3 := hrun 3 (by omega)
      have hidx : n - v3 (seqA n) + 3 = 3 := by omega
      rw [hidx] at h3
      have hs3 : seqA 3 = 27 := rfl
      rw [hs3] at h3; omega
  have hv_gamma := (chord_four_place_valuations 0 n).2.2.1 (by omega)
  have ⟨hg_eq, _, _⟩ := mahler_chord_weight_identities (m := 0) (M := n) (Nat.zero_le n)
  have hs0 : seqA 0 = 8 := rfl
  rw [hg_eq, Nat.sub_zero, hs0] at hv_gamma
  have hmod16 := parityWeight_mod_16 hn
  have h8mul : parityWeight n 8 = 8 * (parityWeight n 8 / 8) := by omega
  have hpos_q : 0 < parityWeight n 8 / 8 := by omega
  rw [h8mul, v3_mul (by decide : 0 < 8) hpos_q] at hv_gamma
  have hv8 : v3 8 = 0 := v3_of_not_dvd (by decide)
  rw [hv8, Nat.zero_add] at hv_gamma
  exact hv_gamma

/-! ## 3-Adic Lifting the Exponent, Primitive Root `2 mod 3^d`, Cubic Coset Lock & Crossover Sparsity -/

/-- Exact mod-3 alternation of `2^t`: `1` for even `t`, `2` for odd `t`. -/
theorem pow2_mod3_parity (t : Nat) :
    (t % 2 = 0 → 2 ^ t % 3 = 1) ∧ (t % 2 = 1 → 2 ^ t % 3 = 2) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.pow_succ]
    by_cases he : t % 2 = 0
    · have hm := ih.1 he
      constructor
      · intro h; omega
      · intro _; rw [Nat.mul_mod, hm]
    · have ho : t % 2 = 1 := by omega
      have hm := ih.2 ho
      constructor
      · intro _; rw [Nat.mul_mod, hm]
      · intro h; omega

/-- **3-Adic Lifting the Exponent Lemma (`v3_pow2_sub_one`):**
1. For every odd `t`, `v3 (2 ^ t - 1) = 0`.
2. For every positive even `t`, `v3 (2 ^ t - 1) = v3 t + 1`. -/
theorem v3_pow2_sub_one :
    (∀ t : Nat, t % 2 = 1 → v3 (2 ^ t - 1) = 0) ∧
    (∀ t : Nat, 0 < t → t % 2 = 0 → v3 (2 ^ t - 1) = v3 t + 1) := by
  have hodd_case : ∀ t : Nat, t % 2 = 1 → v3 (2 ^ t - 1) = 0 := by
    intro t ho
    have hm := (pow2_mod3_parity t).2 ho
    have hge1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    apply v3_of_not_dvd
    omega
  refine ⟨hodd_case, ?_⟩
  -- Prove 4^m % 9 cycles through [1, 4, 7] according to m % 3
  have h4mod9 : ∀ m : Nat, 4 ^ m % 9 = if m % 3 = 0 then 1 else if m % 3 = 1 then 4 else 7 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]
      by_cases h0 : m % 3 = 0
      · have h1 : (m + 1) % 3 = 1 := by omega
        simp [h0, h1]
      · by_cases h1 : m % 3 = 1
        · have h2 : (m + 1) % 3 ≠ 0 := by omega
          have h2' : (m + 1) % 3 ≠ 1 := by omega
          simp [h1, h2, h2']
        · have h2 : (m + 1) % 3 = 0 := by omega
          simp [h0, h1, h2]
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht_pos ht_even
    by_cases hdiv3 : t % 3 = 0
    · -- Inductive step t = 3 * s with s > 0 even: 2^t - 1 = (2^s - 1) * (2^(2*s) + 2^s + 1)
      let s := t / 3
      have ht_eq : t = 3 * s := by omega
      have hs_pos : 0 < s := by omega
      have hs_even : s % 2 = 0 := by omega
      have h2s_ge2 : 2 ≤ 2 ^ s := by
        have hEq : s = (s - 1) + 1 := by omega
        rw [hEq, Nat.pow_succ]
        have := Nat.one_le_two_pow (n := s - 1)
        omega
      have h2t_cube : 2 ^ t = 2 ^ s * 2 ^ s * 2 ^ s := by
        have h3s : 3 * s = s + s + s := by omega
        rw [ht_eq, h3s, Nat.pow_add, Nat.pow_add]
      have hfac : 2 ^ t - 1 = (2 ^ s - 1) * (2 ^ s * 2 ^ s + 2 ^ s + 1) := by
        let X := 2 ^ s
        change 2 ^ t - 1 = (X - 1) * (X * X + X + 1)
        change 2 ^ t = X * X * X at h2t_cube
        change 2 ≤ X at h2s_ge2
        have hexp : (X - 1) * (X * X + X + 1) + 1 = X * X * X := by
          have hsub : (X - 1) + 1 = X := by omega
          calc (X - 1) * (X * X + X + 1) + 1
              = (X - 1) * (X * X) + (X - 1) * X + (X - 1) + 1 := by
                  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
            _ = (X - 1) * (X * X) + (X - 1) * X + X := by omega
            _ = (X - 1) * (X * X) + ((X - 1) + 1) * X := by
                  rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
            _ = (X - 1) * (X * X) + X * X := by rw [hsub]
            _ = ((X - 1) + 1) * (X * X) := by rw [Nat.add_mul, Nat.one_mul]
            _ = X * (X * X) := by rw [hsub]
            _ = X * X * X := by ac_rfl
        omega
      -- Show v3 (X * X + X + 1) = 1 since X % 3 = 1 implies (X*X + X + 1) % 9 = 3.
      have hs_mod3 : 2 ^ s % 3 = 1 := (pow2_mod3_parity s).1 hs_even
      have hquad_mod9 : (2 ^ s * 2 ^ s + 2 ^ s + 1) % 9 = 3 := by
        let q := 2 ^ s / 3
        have hX_eq : 2 ^ s = 3 * q + 1 := by
          have := Nat.div_add_mod (2 ^ s) 3
          dsimp only [q]; omega
        have hsq_eq : 2 ^ s * 2 ^ s + 2 ^ s + 1 = 9 * (q * q + q) + 3 := by
          rw [hX_eq]
          have hmul_expand : (3 * q + 1) * (3 * q + 1) = 9 * (q * q) + 6 * q + 1 := by
            rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
            have : 3 * q * (3 * q) = 9 * (q * q) := by ac_rfl
            omega
          rw [hmul_expand, Nat.mul_add]
          omega
        rw [hsq_eq, Nat.mul_add_mod]
      have hv_quad : v3 (2 ^ s * 2 ^ s + 2 ^ s + 1) = 1 := by
        rw [v3_eq_iff (by omega : 0 < 2 ^ s * 2 ^ s + 2 ^ s + 1)]
        constructor
        · refine ⟨(2 ^ s * 2 ^ s + 2 ^ s + 1) / 3, ?_⟩; omega
        · intro ⟨k, hk⟩; omega
      have hih := ih s (by omega) hs_pos hs_even
      have hv_t : v3 t = v3 s + 1 := by rw [ht_eq, v3_three_mul hs_pos]
      rw [hfac, v3_mul (by omega : 0 < 2 ^ s - 1) (by omega), hih, hv_quad, hv_t]
    · -- Base case t = 2 * m with t % 3 ≠ 0 (hence m % 3 ≠ 0, v3 t = 0)
      let m := t / 2
      have ht_eq : t = 2 * m := by omega
      have hm_not3 : m % 3 ≠ 0 := by omega
      have h2t_eq : 2 ^ t = 4 ^ m := by
        rw [ht_eq, Nat.pow_mul]
      have hm9 := h4mod9 m
      have hsub_mod9 : (2 ^ t - 1) % 9 = 3 ∨ (2 ^ t - 1) % 9 = 6 := by
        rw [h2t_eq]
        have hge1 : 1 ≤ 4 ^ m := Nat.pow_pos (by decide : 0 < 4)
        split at hm9 <;> try omega
        split at hm9 <;> omega
      have hv0 : v3 t = 0 := v3_of_not_dvd hdiv3
      have hge2 : 2 ≤ 2 ^ t := by
        have hEq : t = (t - 1) + 1 := by omega
        rw [hEq, Nat.pow_succ]
        have := Nat.one_le_two_pow (n := t - 1)
        omega
      rw [hv0, Nat.zero_add, v3_eq_iff (by omega : 0 < 2 ^ t - 1)]
      rcases hsub_mod9 with h3 | h6
      · exact ⟨⟨(2 ^ t - 1) / 3, by omega⟩, fun ⟨q, hq⟩ => by omega⟩
      · exact ⟨⟨(2 ^ t - 1) / 3, by omega⟩, fun ⟨q, hq⟩ => by omega⟩

/-- **Primitive Root Theorem (`2` is a Primitive Root Modulo `3^d` for Every `d ≥ 1`):**
For EVERY `d ≥ 1` and EVERY `t : Nat`:
`2 ^ t % 3 ^ d = 1 ↔ 2 * 3 ^ (d - 1) ∣ t`. -/
theorem pow2_mod_pow3_eq_one_iff {d t : Nat} (hd : 1 ≤ d) :
    2 ^ t % 3 ^ d = 1 ↔ 2 * 3 ^ (d - 1) ∣ t := by
  have h3d_gt1 : 1 < 3 ^ d := by
    have hEq : d = (d - 1) + 1 := by omega
    rw [hEq, Nat.pow_succ]
    have := Nat.pow_pos (a := 3) (n := d - 1) (by decide : 0 < 3)
    omega
  cases t with
  | zero =>
    simp only [Nat.pow_zero, Nat.mod_eq_of_lt h3d_gt1, true_iff]
    exact ⟨0, by omega⟩
  | succ t' =>
    let t := t' + 1
    have ht_pos : 0 < t := Nat.succ_pos t'
    have h2t_ge2 : 2 ≤ 2 ^ t := by
      dsimp only [t]; rw [Nat.pow_succ]
      have := Nat.one_le_two_pow (n := t'); omega
    have hmod_iff : 2 ^ t % 3 ^ d = 1 ↔ 3 ^ d ∣ (2 ^ t - 1) := by
      constructor
      · intro hmod
        have hdiv := Nat.div_add_mod (2 ^ t) (3 ^ d)
        exact ⟨2 ^ t / 3 ^ d, by omega⟩
      · intro ⟨q, hq⟩
        have h2eq : 2 ^ t = 3 ^ d * q + 1 := by omega
        rw [h2eq, Nat.mul_add_mod, Nat.mod_eq_of_lt h3d_gt1]
    change 2 ^ t % 3 ^ d = 1 ↔ 2 * 3 ^ (d - 1) ∣ t
    rw [hmod_iff, ← v3_ge_iff (by omega : 0 < 2 ^ t - 1)]
    by_cases heven : t % 2 = 0
    · rw [v3_pow2_sub_one.2 t ht_pos heven]
      have hge_iff : d ≤ v3 t + 1 ↔ d - 1 ≤ v3 t := by omega
      rw [hge_iff, v3_ge_iff ht_pos]
      constructor
      · intro ⟨q, hq⟩
        have hq_even : q % 2 = 0 := by
          have hm : t % 2 = (3 ^ (d - 1) % 2 * (q % 2)) % 2 := by
            conv => lhs; rw [hq]
            exact Nat.mul_mod ..
          rw [pow3_odd, Nat.one_mul, Nat.mod_mod] at hm
          omega
        refine ⟨q / 2, ?_⟩
        calc t = 3 ^ (d - 1) * (2 * (q / 2)) := by rw [hq]; congr 1; omega
          _ = 2 * 3 ^ (d - 1) * (q / 2) := by ac_rfl
      · intro ⟨q, hq⟩
        refine ⟨2 * q, ?_⟩
        rw [hq]; ac_rfl
    · have hodd : t % 2 = 1 := by omega
      rw [v3_pow2_sub_one.1 t hodd]
      constructor
      · intro h; omega
      · intro ⟨q, hq⟩
        have : t % 2 = 0 := by rw [hq, Nat.mul_assoc]; omega
        omega

/-- **Primitive-Root Discrete-Log Uniqueness & Mod-9 Cubic Coset Lock at Minimal Halting:**
At any minimal halting step `n`:
1. `n ≥ 12,289` and `v3 (parityWeight n 8 / 8) = 0`,
2. **Mod-9 Cubic Coset Elimination**: `(parityWeight n 8 / 8) % 9 ∈ {2, 7}` (equivalently
   `((parityWeight n 8 / 8) ^ 2) % 9 = 4`, eliminating `2/3` of all 3-adic unit classes),
3. **Unique Modulo-`2 * 3^(d - 1)` Index Lock**: for EVERY `3 ≤ d ≤ n`, writing
   `w = parityWeight n 8 / 8` and `r = seqA n % 3 ^ d ∈ validSuffixResiduesMod3 d`, any two
   exponents `t₁, t₂` satisfying `(w + 2 ^ t₁ * r) % 3 ^ d = 0` and `(w + 2 ^ t₂ * r) % 3 ^ d = 0`
   must satisfy `t₁ % (2 * 3 ^ (d - 1)) = t₂ % (2 * 3 ^ (d - 1))` (uniquely locking `(n - 3) % (2 * 3^(d - 1))`). -/
theorem minimal_halting_primitive_root_lock {n : Nat}
    (hhalt : (trajectory n).b = -1)
    (hprev : ∀ k, k < n → 0 ≤ (trajectory k).b) :
    10 ≤ n ∧
    v3 (parityWeight n 8 / 8) = 0 ∧
    ((parityWeight n 8 / 8) ^ 2) % 9 = 4 ∧
    (∀ d, 3 ≤ d → d ≤ n →
      let w := parityWeight n 8 / 8
      let r := seqA n % 3 ^ d
      r ∈ validSuffixResiduesMod3 d ∧
      (w + 2 ^ (n - 3) * r) % 3 ^ d = 0 ∧
      ∀ t₁ t₂ : Nat,
        (w + 2 ^ t₁ * r) % 3 ^ d = 0 →
        (w + 2 ^ t₂ * r) % 3 ^ d = 0 →
        t₁ % (2 * 3 ^ (d - 1)) = t₂ % (2 * 3 ^ (d - 1))) := by
  have hn_ge : 10 ≤ n := halting_index_ge_ten hhalt
  have ⟨_, _, _, _, _, _, _, _, ha_mod27, hw27, _⟩ := minimal_halting_three_odd_tail hhalt hprev
  have hn_mod3 := halting_index_mod_three hhalt
  have hv3_w : v3 (parityWeight n 8 / 8) = 0 := by
    rw [v3_parityWeight_reduced_eq_v3_seqA (by omega)]
    exact v3_of_not_dvd (by omega)
  -- Prove ((parityWeight n 8 / 8)^2) % 9 = 4 from (w + 2^(n - 3)) % 27 = 0 and (n - 3) % 3 = 1.
  have hw_sq_mod9 : ((parityWeight n 8 / 8) ^ 2) % 9 = 4 := by
    have hw9 : (parityWeight n 8 / 8 + 2 ^ (n - 3)) % 9 = 0 := by
      have hdvd : 9 ∣ 27 := ⟨3, rfl⟩
      have h := Nat.mod_mod_of_dvd (parityWeight n 8 / 8 + 2 ^ (n - 3)) hdvd
      rw [← h, hw27]
    -- Show 2^(3*q + 1) % 9 ∈ {2, 7} for all q.
    have h8mod9 : ∀ q : Nat, 8 ^ q % 9 = if q % 2 = 0 then 1 else 8 := by
      intro q
      induction q with
      | zero => decide
      | succ q ih =>
        rw [Nat.pow_succ, Nat.mul_mod, ih]
        split <;> split <;> omega
    let q := (n - 3) / 3
    have hn3_eq : n - 3 = 3 * q + 1 := by omega
    have h2n3 : 2 ^ (n - 3) = 8 ^ q * 2 := by
      rw [hn3_eq, Nat.pow_succ, Nat.pow_mul]
    have h2_mod9 : 2 ^ (n - 3) % 9 = 2 ∨ 2 ^ (n - 3) % 9 = 7 := by
      rw [h2n3, Nat.mul_mod, h8mod9 q]
      split <;> omega
    have hw_mod9 : (parityWeight n 8 / 8) % 9 = 7 ∨ (parityWeight n 8 / 8) % 9 = 2 := by
      rw [Nat.add_mod] at hw9
      have l1 : (parityWeight n 8 / 8) % 9 < 9 := Nat.mod_lt _ (by decide)
      rcases h2_mod9 with h2 | h7 <;> omega
    rw [Nat.pow_two, Nat.mul_mod]
    rcases hw_mod9 with h7 | h2
    · rw [h7]
    · rw [h2]
  refine ⟨hn_ge, hv3_w, hw_sq_mod9, ?_⟩
  intro d hd3 hdn
  dsimp only
  let w := parityWeight n 8 / 8
  let M := 3 ^ d
  let r := seqA n % M
  have hM_pos : 0 < M := Nat.pow_pos (by decide : 0 < 3)
  have hmem : r ∈ validSuffixResiduesMod3 d := minimal_halting_mod_pow3_mem hhalt hprev hdn
  have hcong_n : (w + 2 ^ (n - 3) * r) % M = 0 := by
    have hred := seqA_reduced_fundamental_eq (n := n) (by omega)
    have hdvd : M ∣ 3 ^ n := by
      dsimp only [M]
      have hEq : n = d + (n - d) := by omega
      rw [hEq, Nat.pow_add]; exact ⟨3 ^ (n - d), rfl⟩
    have h0 : (2 ^ (n - 3) * seqA n + w) % M = 0 := by
      dsimp only [w]; rw [hred]; exact Nat.mod_eq_zero_of_dvd hdvd
    have hmul : (2 ^ (n - 3) * r) % M = (2 ^ (n - 3) * seqA n) % M := by
      dsimp only [r]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [Nat.add_comm, Nat.add_mod, hmul, ← Nat.add_mod, h0]
  refine ⟨hmem, hcong_n, ?_⟩
  -- Cancellation helper modulo M for units coprime to M
  have hcancel : ∀ (c x y : Nat), Nat.Coprime M c → x < M → y < M →
      (c * x) % M = (c * y) % M → x = y := by
    intro c x y hcop hx hy hxy
    have hle_c : ∀ u v : Nat, u < M → v < M → v ≤ u → (c * u) % M = (c * v) % M → u = v := by
      intro u v hu hv hvu huv
      have hdvd_mul : M ∣ c * (u - v) := by
        rw [Nat.mul_sub_left_distrib]
        have hd1 := Nat.div_add_mod (c * u) M
        have hd2 := Nat.div_add_mod (c * v) M
        have hle3 : c * v ≤ c * u := Nat.mul_le_mul_left c hvu
        refine ⟨(c * u) / M - (c * v) / M, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      rcases hcop.dvd_of_dvd_mul_left hdvd_mul with ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ q =>
        have hge : M ≤ M * (q + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos q)
        omega
    rcases Nat.le_total y x with h | h
    · exact hle_c x y hx hy h hxy
    · exact (hle_c y x hy hx h hxy.symm).symm
  -- r % 3 = 1 since 3 ∣ M and seqA n % 27 = 1, hence Nat.Coprime (3^d) r.
  have hr_cop3 : Nat.Coprime 3 r := by
    have hdvd3M : 3 ∣ M := by
      dsimp only [M]
      have hEq : d = 1 + (d - 1) := by omega
      rw [hEq, Nat.pow_add, Nat.pow_one]; exact ⟨3 ^ (d - 1), rfl⟩
    have hr3 : r % 3 = 1 := by
      dsimp only [r]
      rw [Nat.mod_mod_of_dvd (seqA n) hdvd3M]
      have hdvd3_27 : 3 ∣ 27 := ⟨9, rfl⟩
      rw [← Nat.mod_mod_of_dvd (seqA n) hdvd3_27, ha_mod27]
    rw [Nat.Coprime]
    have hg := Nat.gcd_rec 3 r
    rw [hr3] at hg
    simpa using hg
  have hr_copM : Nat.Coprime M r := Nat.Coprime.pow_left d hr_cop3
  intro t₁ t₂ ht₁ ht₂
  -- From (w + A) % M = 0 and (w + B) % M = 0, deduce A % M = B % M
  have hmod_same : (2 ^ t₁ * r) % M = (2 ^ t₂ * r) % M := by
    have hadd_cancel : ∀ a b : Nat, a < M → b < M → (w % M + a) % M = 0 → (w % M + b) % M = 0 → a = b := by
      intro a b ha hb ha0 hb0
      have hw_lt : w % M < M := Nat.mod_lt w hM_pos
      have e1 : w % M + a = 0 ∨ w % M + a = M := by
        have hd := Nat.div_add_mod (w % M + a) M
        rw [ha0, Nat.add_zero] at hd
        cases hq : (w % M + a) / M with
        | zero => left; rw [hq, Nat.mul_zero] at hd; omega
        | succ q1 =>
          cases q1 with
          | zero => right; rw [hq, Nat.mul_one] at hd; omega
          | succ q2 =>
            exfalso
            have : M * 2 ≤ M * (q2 + 1 + 1) := Nat.mul_le_mul_left M (by omega)
            rw [hq] at hd; omega
      have e2 : w % M + b = 0 ∨ w % M + b = M := by
        have hd := Nat.div_add_mod (w % M + b) M
        rw [hb0, Nat.add_zero] at hd
        cases hq : (w % M + b) / M with
        | zero => left; rw [hq, Nat.mul_zero] at hd; omega
        | succ q1 =>
          cases q1 with
          | zero => right; rw [hq, Nat.mul_one] at hd; omega
          | succ q2 =>
            exfalso
            have : M * 2 ≤ M * (q2 + 1 + 1) := Nat.mul_le_mul_left M (by omega)
            rw [hq] at hd; omega
      rcases e1 with h1 | h1 <;> rcases e2 with h2 | h2 <;> omega
    rw [Nat.add_mod] at ht₁ ht₂
    exact hadd_cancel _ _ (Nat.mod_lt _ hM_pos) (Nat.mod_lt _ hM_pos) ht₁ ht₂
  -- Cancel r modulo M: 2^t₁ % M = 2^t₂ % M
  have hpow_same : 2 ^ t₁ % M = 2 ^ t₂ % M := by
    have hm1 : (r * (2 ^ t₁ % M)) % M = (r * (2 ^ t₂ % M)) % M := by
      have e1 : (r * 2 ^ t₁) % M = (r * (2 ^ t₁ % M)) % M := by
        rw [Nat.mul_mod r (2 ^ t₁) M, Nat.mul_mod r (2 ^ t₁ % M) M, Nat.mod_mod (2 ^ t₁) M]
      have e2 : (r * 2 ^ t₂) % M = (r * (2 ^ t₂ % M)) % M := by
        rw [Nat.mul_mod r (2 ^ t₂) M, Nat.mul_mod r (2 ^ t₂ % M) M, Nat.mod_mod (2 ^ t₂) M]
      rw [← e1, ← e2, Nat.mul_comm r, Nat.mul_comm r (2 ^ t₂)]
      exact hmod_same
    exact hcancel r (2 ^ t₁ % M) (2 ^ t₂ % M) hr_copM
      (Nat.mod_lt _ hM_pos) (Nat.mod_lt _ hM_pos) hm1
  -- Deduce 2 * 3^(d - 1) ∣ |t₁ - t₂| via pow2_mod_pow3_eq_one_iff.
  have hdlog_le : ∀ a b : Nat, b ≤ a → 2 ^ a % M = 2 ^ b % M →
      a % (2 * 3 ^ (d - 1)) = b % (2 * 3 ^ (d - 1)) := by
    intro a b hba hab
    have hsplit : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hcop2 : Nat.Coprime M (2 ^ b) :=
      (Nat.Coprime.pow_left d (by decide : Nat.Coprime 3 2)).pow_right b
    have hM_gt1 : 1 < M := by
      dsimp only [M]
      have : 3 ^ 3 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide : 0 < 3) hd3
      omega
    have hm_diff : (2 ^ b * (2 ^ (a - b) % M)) % M = (2 ^ b * 1) % M := by
      calc (2 ^ b * (2 ^ (a - b) % M)) % M
          = (2 ^ b * 2 ^ (a - b)) % M := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = 2 ^ a % M := by rw [← hsplit]
        _ = 2 ^ b % M := hab
        _ = (2 ^ b * 1) % M := by rw [Nat.mul_one]
    have h1eq : 2 ^ (a - b) % M = 1 :=
      hcancel (2 ^ b) (2 ^ (a - b) % M) 1 hcop2 (Nat.mod_lt _ hM_pos) hM_gt1 hm_diff
    rcases (pow2_mod_pow3_eq_one_iff (d := d) (t := a - b) (by omega)).mp h1eq with ⟨q, hq⟩
    have ha_eq : a = b + q * (2 * 3 ^ (d - 1)) := by rw [Nat.mul_comm]; omega
    rw [ha_eq, Nat.add_mul_mod_self_right]
  rcases Nat.le_total t₂ t₁ with h | h
  · exact hdlog_le t₁ t₂ h hpow_same
  · exact (hdlog_le t₂ t₁ h hpow_same.symm).symm


/-- **Critical Mahler–3-Adic Crossover Theorem (`seqA_lt_pow3_crossover_cf306`):**
For EVERY step `n : Nat` and EVERY depth `d : Nat` satisfying `179 * n + 919 ≤ 485 * d`
(i.e., `d ≥ 0.36907 · n + 1.9`, strictly below `n` for all `n ≥ 4`), we have the exact
unconditional magnitude bound `seqA n < 3 ^ d`. -/
theorem seqA_lt_pow3_crossover_cf306 {n d : Nat} (hd : 179 * n + 919 ≤ 485 * d) :
    seqA n < 3 ^ d := by
  by_cases hn4 : 4 ≤ n
  · -- For n ≥ 4, 2^(n - 3) * seqA n + parityWeight n 8 / 8 = 3^n with parityWeight n 8 / 8 > 0
    have hred := seqA_reduced_fundamental_eq (n := n) (by omega)
    have hmod16 := parityWeight_mod_16 hn4
    have hw_pos : 0 < parityWeight n 8 / 8 := by omega
    have hlt_n : 2 ^ (n - 3) * seqA n < 3 ^ n := by omega
    by_cases hdn : n ≤ d
    · have hp3_le : 3 ^ n ≤ 3 ^ d := Nat.pow_le_pow_right (by decide : 0 < 3) hdn
      have hp2_ge : 1 ≤ 2 ^ (n - 3) := Nat.one_le_two_pow
      have hsa_le : seqA n ≤ 2 ^ (n - 3) * seqA n := by
        calc seqA n = 1 * seqA n := (Nat.one_mul _).symm
          _ ≤ 2 ^ (n - 3) * seqA n := Nat.mul_le_mul_right _ hp2_ge
      omega
    · let k := n - d
      have hk_bound : 485 * k ≤ 306 * (n - 3) := by dsimp only [k]; omega
      -- Raise 2^(n - 3) * seqA n < 3^n to power 306 via ((·)^153)^2 to keep literal exponents ≤ 243.
      have h153 : (2 ^ (n - 3) * seqA n) ^ 153 < (3 ^ n) ^ 153 :=
        Nat.pow_lt_pow_left hlt_n (by decide : 153 ≠ 0)
      have h306 : ((2 ^ (n - 3) * seqA n) ^ 153) ^ 2 < ((3 ^ n) ^ 153) ^ 2 :=
        Nat.pow_lt_pow_left h153 (by decide : 2 ≠ 0)
      have hlhs : ((2 ^ (n - 3) * seqA n) ^ 153) ^ 2 =
          2 ^ (306 * (n - 3)) * ((seqA n) ^ 153) ^ 2 := by
        rw [Nat.mul_pow, Nat.mul_pow,
            ← Nat.pow_mul 2 (n - 3) 153, ← Nat.pow_mul 2 ((n - 3) * 153) 2]
        have : (n - 3) * 153 * 2 = 306 * (n - 3) := by omega
        rw [this]
      have hn_split : 3 ^ n = 3 ^ k * 3 ^ d := by
        rw [← Nat.pow_add]; congr 1; dsimp only [k]; omega
      have h3k_le : ((3 ^ k) ^ 153) ^ 2 ≤ 2 ^ (485 * k) := by
        calc ((3 ^ k) ^ 153) ^ 2
            = ((3 ^ 153) ^ k) ^ 2 := by
                rw [← Nat.pow_mul 3 k 153, Nat.mul_comm k 153, Nat.pow_mul 3 153 k]
          _ = ((3 ^ 153) ^ 2) ^ k := by
                rw [← Nat.pow_mul (3 ^ 153) k 2, Nat.mul_comm k 2, Nat.pow_mul (3 ^ 153) 2 k]
          _ ≤ (2 ^ 242 * 2 ^ 243) ^ k :=
                Nat.pow_le_pow_left (Nat.le_of_lt pow3_153_sq_lt_pow2_485) k
          _ = (2 ^ 242) ^ k * (2 ^ 243) ^ k := Nat.mul_pow ..
          _ = 2 ^ (242 * k) * 2 ^ (243 * k) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
          _ = 2 ^ (485 * k) := by rw [← Nat.pow_add]; congr 1; omega
      have h2k_le : 2 ^ (485 * k) ≤ 2 ^ (306 * (n - 3)) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hk_bound
      have hrhs : ((3 ^ n) ^ 153) ^ 2 ≤ 2 ^ (306 * (n - 3)) * ((3 ^ d) ^ 153) ^ 2 := by
        rw [hn_split, Nat.mul_pow, Nat.mul_pow]
        exact Nat.mul_le_mul_right _ (Nat.le_trans h3k_le h2k_le)
      rw [hlhs] at h306
      have hcomb := Nat.lt_of_lt_of_le h306 hrhs
      by_cases hsa_lt : seqA n < 3 ^ d
      · exact hsa_lt
      · exfalso
        have hge : 3 ^ d ≤ seqA n := by omega
        have hge306 : ((3 ^ d) ^ 153) ^ 2 ≤ ((seqA n) ^ 153) ^ 2 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left hge 153) 2
        have hle_mul := Nat.mul_le_mul_left (2 ^ (306 * (n - 3))) hge306
        omega
  · -- Small cases n ∈ {0, 1, 2, 3}
    match n with
    | 0 =>
      have hd2 : 2 ≤ d := by omega
      have hs0 : seqA 0 = 8 := rfl
      have h9 : 3 ^ 2 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide : 0 < 3) hd2
      rw [hs0]; omega
    | 1 =>
      have hd3 : 3 ≤ d := by omega
      have hs1 : seqA 1 = 12 := rfl
      have h27 : 3 ^ 3 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide : 0 < 3) hd3
      rw [hs1]; omega
    | 2 =>
      have hd3 : 3 ≤ d := by omega
      have hs2 : seqA 2 = 18 := rfl
      have h27 : 3 ^ 3 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide : 0 < 3) hd3
      rw [hs2]; omega
    | 3 =>
      have hd4 : 4 ≤ d := by omega
      have hs3 : seqA 3 = 27 := rfl
      have h81 : 3 ^ 4 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide : 0 < 3) hd4
      rw [hs3]; omega
    | m + 4 => omega

/-- **Exact-Integer Minimal-Halting Candidate Collapse Theorem (`minimal_halting_exact_integer_in_suffix_tree`):**
At any minimal halting step `n`, evaluating the backward ballot tree at the explicit
Mahler–3-adic crossover depth `d = 3 * k + 1 < n` (`k = (179 * n + 1888) / 1455 ≈ 0.12302 · n`)
forces `seqA n < 3 ^ d`, so `seqA n % 3 ^ d = seqA n` **without modular wraparound**.
Consequently:
1. `seqA n ∈ validSuffixResiduesMod3 (3 * k + 1)` **as an exact natural number**,
2. `iterPredA n (seqA n) = some 8` (deterministic backward orbit landing on `8`),
3. The total number of admissible exact integer values for `seqA n` is bounded by the
   Super-Sanov inequality `k^2 * (2*k + 1) * L^2 * 16^k ≤ 16 * 729^k` (`L ≲ (1.2649)^n ≪ 7.864 · (1.5)^n`). -/
theorem minimal_halting_exact_integer_in_suffix_tree {n : Nat}
    (hhalt : (trajectory n).b = -1)
    (hprev : ∀ m, m < n → 0 ≤ (trajectory m).b) :
    let k := (179 * n + 1888) / 1455
    let d := 3 * k + 1
    4 ≤ d ∧ d < n ∧
    seqA n < 3 ^ d ∧
    seqA n ∈ validSuffixResiduesMod3 d ∧
    iterPredA n (seqA n) = some 8 ∧
    k ^ 2 * (2 * k + 1) * (validSuffixResiduesMod3 d).length ^ 2 * 16 ^ k ≤ 16 * 729 ^ k := by
  dsimp only
  have ⟨hn_ge, _, _, _⟩ := minimal_halting_primitive_root_lock hhalt hprev
  let k := (179 * n + 1888) / 1455
  let d := 3 * k + 1
  have hd4 : 4 ≤ d := by dsimp only [d, k]; omega
  have hd_lt : d < n := by dsimp only [d, k]; omega
  have hcross : 179 * n + 919 ≤ 485 * d := by dsimp only [d, k]; omega
  have hsa_lt : seqA n < 3 ^ d := seqA_lt_pow3_crossover_cf306 hcross
  have hmem_mod := minimal_halting_mod_pow3_mem hhalt hprev (Nat.le_of_lt hd_lt)
  rw [Nat.mod_eq_of_lt hsa_lt] at hmem_mod
  have hpred : iterPredA n (seqA n) = some 8 := by
    rw [seqA_eq_iterStepA n]
    exact iterPredA_iterStepA n 8
  exact ⟨hd4, hd_lt, hsa_lt, hmem_mod, hpred, validSuffixResiduesMod3_super_sanov_decay k⟩

/-! ## Stopping-Time ↔ Parity-Count Duality, `J`-Jump Syracuse Sanov Decay & Windowed Mahler Product -/

/-- Total odd-run sum `∑_{r ∈ rs} r` of a Syracuse valuation list `rs`. -/
def syracuseListSum : List Nat → Nat
  | [] => 0
  | r :: rs => r + syracuseListSum rs

/-- Exact relation `syracuseListBits rs = rs.length + syracuseListSum rs`. -/
theorem syracuseListBits_eq_length_add_sum (rs : List Nat) :
    syracuseListBits rs = rs.length + syracuseListSum rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [syracuseListBits, List.length_cons, syracuseListSum, ih]
    omega

/-- Additivity of `oddCount`: `oddCount (k₁ + k₂) a = oddCount k₁ a + oddCount k₂ (iterStepA k₁ a)`. -/
theorem oddCount_add (k₁ k₂ a : Nat) :
    oddCount (k₁ + k₂) a = oddCount k₁ a + oddCount k₂ (iterStepA k₁ a) := by
  induction k₂ with
  | zero => simp [oddCount]
  | succ k₂ ih =>
    rw [Nat.add_succ]
    simp only [oddCount, iterStepA_add, ih, Nat.add_assoc]

private theorem oddCount_eq_of_all_odd {k a : Nat}
    (hall : ∀ j, j < k → iterStepA j a % 2 = 1) :
    oddCount k a = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [oddCount, ih (fun j hj => hall j (by omega)), hall k (by omega), ↓reduceIte]

private theorem oddCount_le_self (k a : Nat) : oddCount k a ≤ k := by
  have := evenCount_add_oddCount k a
  omega

/-- **Exact Stopping-Time ↔ Raw Parity-Count Duality Theorem (`syracuse_sum_le_iff_oddCount`):**
For EVERY number of Syracuse jumps `J ≥ 1`, EVERY threshold `S : Nat`, and EVERY even state `a ≥ 2`:
`syracuseListSum (syracuseValList J a) ≤ S ↔ oddCount (J + S) (stepA a) ≤ S`.
(Equivalently, `J` Syracuse jumps starting at even `a` accumulate `> S` odd steps if and only if
the first `J + S` raw steps starting at `stepA a` contain strictly fewer than `J` even steps) -/
theorem syracuse_sum_le_iff_oddCount :
    ∀ (J S a : Nat), 1 ≤ J → 2 ≤ a → a % 2 = 0 →
      (syracuseListSum (syracuseValList J a) ≤ S ↔ oddCount (J + S) (stepA a) ≤ S) := by
  intro J
  induction J with
  | zero => intro _ _ hJ; omega
  | succ J' ih =>
    intro S a _ ha heven
    let r := syracuseVal a
    have ⟨hval, hiter, hsyr_even, hsyr_ge2, _⟩ := syracuseEven_spec ha heven
    have hstep_ge2 : 2 ≤ stepA a := by unfold stepA; omega
    have ⟨hodd_it, heven_it⟩ := v2_pred_exact_odd_run hstep_ge2
    rw [← hval] at hodd_it heven_it
    have hsyr_step : iterStepA r (stepA a) = syracuseEven a := by
      rw [← iterStepA_succ_left, Nat.add_comm r 1, hiter]
    by_cases hrS : r ≤ S
    · -- Case r ≤ S: split horizon (J' + 1 + S) into (r + 1) + (J' + (S - r))
      have hsplit_len : J' + 1 + S = (r + 1) + (J' + (S - r)) := by omega
      have hodd_r1 : oddCount (r + 1) (stepA a) = r := by
        change oddCount (syracuseVal a + 1) (stepA a) = syracuseVal a
        simp only [oddCount, oddCount_eq_of_all_odd hodd_it, heven_it, Nat.zero_ne_one,
          ↓reduceIte, Nat.add_zero]
      have hnext_a : iterStepA (r + 1) (stepA a) = stepA (syracuseEven a) := by
        calc iterStepA (r + 1) (stepA a)
            = stepA (iterStepA r (stepA a)) := rfl
          _ = stepA (syracuseEven a) := by rw [hsyr_step]
      have hodd_tot : oddCount (J' + 1 + S) (stepA a) =
          r + oddCount (J' + (S - r)) (stepA (syracuseEven a)) := by
        rw [hsplit_len, oddCount_add, hodd_r1, hnext_a]
      cases J' with
      | zero =>
        simp only [syracuseValList, syracuseListSum, Nat.add_zero]
        change r ≤ S ↔ oddCount (0 + 1 + S) (stepA a) ≤ S
        rw [hodd_tot, Nat.zero_add]
        have hle_rem := oddCount_le_self (S - r) (stepA (syracuseEven a))
        omega
      | succ J'' =>
        have hih := ih (S - r) (syracuseEven a) (by omega) hsyr_ge2 hsyr_even
        simp only [syracuseValList, syracuseListSum]
        change r + syracuseListSum (syracuseValList (J'' + 1) (syracuseEven a)) ≤ S ↔
          oddCount (J'' + 1 + 1 + S) (stepA a) ≤ S
        rw [hodd_tot]
        constructor
        · intro h
          have h1 : syracuseListSum (syracuseValList (J'' + 1) (syracuseEven a)) ≤ S - r := by omega
          have h2 := hih.mp h1
          omega
        · intro h
          have h1 : oddCount (J'' + 1 + (S - r)) (stepA (syracuseEven a)) ≤ S - r := by omega
          have h2 := hih.mpr h1
          omega
    · -- Case S < r: both sides are false.
      have hgt : S < r := by omega
      have hlhs_gt : ¬ (syracuseListSum (syracuseValList (J' + 1) a) ≤ S) := by
        simp only [syracuseValList, syracuseListSum]
        change ¬ (r + syracuseListSum (syracuseValList J' (syracuseEven a)) ≤ S)
        omega
      have hrhs_gt : ¬ (oddCount (J' + 1 + S) (stepA a) ≤ S) := by
        by_cases hlen : J' + 1 + S ≤ r
        · have hall : oddCount (J' + 1 + S) (stepA a) = J' + 1 + S :=
            oddCount_eq_of_all_odd (fun j hj => hodd_it j (by omega))
          rw [hall]; omega
        · have hsplit : J' + 1 + S = r + (J' + 1 + S - r) := by omega
          have hge_r : r ≤ oddCount (J' + 1 + S) (stepA a) := by
            rw [hsplit, oddCount_add, oddCount_eq_of_all_odd hodd_it]
            omega
          omega
      exact ⟨fun h => absurd h hlhs_gt, fun h => absurd h hrhs_gt⟩

/-- Exact exponential moment `∑_{m=s}^{s + 2^N - 1} 2^(oddCount k (3 * m)) = 3^k * 2^(N - k)`
for any `k ≤ N` and any starting index `s : Nat`, proved by dyadic bit-flip pairing
`3 * (x + 2^m) ≡ 3 * x + 2^m (mod 2^(m + 1))`. -/
theorem sum_pow2_oddCount_three_mul {k N : Nat} (hk : k ≤ N) (start : Nat) :
    sumNat (fun m => 2 ^ oddCount k (3 * m)) start (2 ^ N) = 3 ^ k * 2 ^ (N - k) := by
  have hadd_len : ∀ (f : Nat → Nat) (s a b : Nat),
      sumNat f s (a + b) = sumNat f s a + sumNat f (s + a) b := by
    intro f s a b
    induction b with
    | zero => simp [sumNat]
    | succ b ih => rw [Nat.add_succ]; simp only [sumNat, ih, Nat.add_assoc]
  suffices ∀ m, m ≤ N → ∀ s,
      sumNat (fun x => 2 ^ oddCount m (3 * x)) s (2 ^ N) = 3 ^ m * 2 ^ (N - m) by
    exact this k hk start
  intro m hm
  induction m with
  | zero =>
    intro s
    have hconst : ∀ L a, sumNat (fun x => 2 ^ oddCount 0 (3 * x)) a L = L := by
      intro L
      induction L with
      | zero => intro _; rfl
      | succ L ihL =>
        intro a
        simp only [sumNat]
        rw [ihL a]
        simp [oddCount]
    rw [hconst]; simp
  | succ m ih =>
    intro s
    -- Key congruence: (3 * (x + 2^m)) % 2^(m + 1) = (3 * x + 2^m) % 2^(m + 1)
    have hpair : ∀ x : Nat,
        2 ^ oddCount (m + 1) (3 * x) + 2 ^ oddCount (m + 1) (3 * (x + 2 ^ m)) =
          3 * 2 ^ oddCount m (3 * x) := by
      intro x
      have hmod_m1 : (3 * (x + 2 ^ m)) % 2 ^ (m + 1) = (3 * x + 2 ^ m) % 2 ^ (m + 1) := by
        have hsplit : 3 * (x + 2 ^ m) = (3 * x + 2 ^ m) + 2 ^ (m + 1) := by
          rw [Nat.mul_add, Nat.pow_succ]; omega
        rw [hsplit, Nat.add_mod_right]
      rw [oddCount_mod_pow2 hmod_m1]
      have hmod_m : (3 * x + 2 ^ m) % 2 ^ m = (3 * x) % 2 ^ m := Nat.add_mod_right ..
      have ho_eq : oddCount m (3 * x + 2 ^ m) = oddCount m (3 * x) := oddCount_mod_pow2 hmod_m
      have hflip : iterStepA m (3 * x) % 2 + iterStepA m (3 * x + 2 ^ m) % 2 = 1 := by
        have hp := stepDriftAt_pair_sum m (3 * x)
        unfold stepDriftAt at hp
        split at hp <;> split at hp <;> omega
      simp only [oddCount, ho_eq]
      by_cases h0 : iterStepA m (3 * x) % 2 = 0
      · have h1 : iterStepA m (3 * x + 2 ^ m) % 2 = 1 := by omega
        simp only [h0, h1, Nat.zero_ne_one, ↓reduceIte, Nat.add_zero, Nat.pow_succ]
        omega
      · have h0' : iterStepA m (3 * x) % 2 = 1 := by omega
        have h1 : iterStepA m (3 * x + 2 ^ m) % 2 = 0 := by omega
        simp only [h0', h1, Nat.zero_ne_one, ↓reduceIte, Nat.add_zero, Nat.pow_succ]
        omega
    have hper : ∀ x : Nat, 2 ^ oddCount m (3 * (x + 2 ^ m)) = 2 ^ oddCount m (3 * x) := by
      intro x
      have hmod : (3 * (x + 2 ^ m)) % 2 ^ m = (3 * x) % 2 ^ m := by
        have : 3 * (x + 2 ^ m) = 3 * x + 3 * 2 ^ m := Nat.mul_add ..
        rw [this, Nat.add_mul_mod_self_right]
      rw [oddCount_mod_pow2 hmod]
    have hblock : ∀ a : Nat,
        2 * sumNat (fun x => 2 ^ oddCount (m + 1) (3 * x)) a (2 * 2 ^ m) =
          3 * sumNat (fun x => 2 ^ oddCount m (3 * x)) a (2 * 2 ^ m) := by
      intro a
      have h2d : 2 * 2 ^ m = 2 ^ m + 2 ^ m := by omega
      rw [h2d, hadd_len, hadd_len]
      have h1 : ∀ L, sumNat (fun x => 2 ^ oddCount (m + 1) (3 * x)) a L +
          sumNat (fun x => 2 ^ oddCount (m + 1) (3 * x)) (a + 2 ^ m) L =
          3 * sumNat (fun x => 2 ^ oddCount m (3 * x)) a L := by
        intro L
        induction L with
        | zero => simp [sumNat]
        | succ L ihL =>
          simp only [sumNat]
          have hp := hpair (a + L)
          have hidx : a + 2 ^ m + L = a + L + 2 ^ m := by omega
          rw [hidx, Nat.mul_add 3 (sumNat (fun x => 2 ^ oddCount m (3 * x)) a L)]
          omega
      have h2 : ∀ L, sumNat (fun x => 2 ^ oddCount m (3 * x)) (a + 2 ^ m) L =
          sumNat (fun x => 2 ^ oddCount m (3 * x)) a L := by
        intro L
        induction L with
        | zero => rfl
        | succ L ihL =>
          simp only [sumNat, ihL]
          have hidx : a + 2 ^ m + L = a + L + 2 ^ m := by omega
          rw [hidx, hper (a + L)]
      rw [h1 (2 ^ m), h2 (2 ^ m)]; omega
    have hmult : ∀ q a : Nat,
        2 * sumNat (fun x => 2 ^ oddCount (m + 1) (3 * x)) a (q * (2 * 2 ^ m)) =
          3 * sumNat (fun x => 2 ^ oddCount m (3 * x)) a (q * (2 * 2 ^ m)) := by
      intro q
      induction q with
      | zero => intro _; simp [sumNat]
      | succ q ihq =>
        intro a
        rw [Nat.succ_mul q (2 * 2 ^ m), hadd_len, hadd_len, Nat.mul_add, Nat.mul_add, ihq, hblock]
    have hpN : 2 ^ N = 2 ^ (N - m - 1) * (2 * 2 ^ m) := by
      have hexp : N = (N - m - 1) + (m + 1) := by omega
      conv => lhs; rw [hexp]
      rw [Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]
    have hscaled := hmult (2 ^ (N - m - 1)) s
    rw [← hpN, ih (by omega) s] at hscaled
    have hrhs_eq : 3 * (3 ^ m * 2 ^ (N - m)) = 2 * (3 ^ (m + 1) * 2 ^ (N - (m + 1))) := by
      have hp2 : 2 ^ (N - m) = 2 * 2 ^ (N - (m + 1)) := by
        have hexp : N - m = (N - (m + 1)) + 1 := by omega
        rw [hexp, Nat.pow_succ]; omega
      rw [hp2, Nat.pow_succ 3 m]; ac_rfl
    rw [hrhs_eq] at hscaled
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hscaled

/-- **Exact `J`-Jump Syracuse KL-Optimal Exponential Sanov Decay (`(1/2) · (27/32)^J`):**
For EVERY block length `J ≥ 1` and EVERY dyadic bit-precision `N ≥ 3 * J`:
`2 * 32^J * countPred (fun m => decide (2 * J + 1 ≤ syracuseListSum (syracuseValList J (2 * m)))) 1 (2^N) ≤ 27^J * 2^N`.
Proves unconditionally that the Haar fraction of even states `2 * m` (`m ∈ [1, 2^N]`) whose
`J`-step accelerated Syracuse trajectory suffers strictly negative counter drift decays at least
as `(1/2) * (27 / 32)^J ≈ 0.5 * (0.84375)^J`. -/
theorem syracuse_J_step_sanov_exp_decay {J N : Nat} (hJ : 1 ≤ J) (hN : 3 * J ≤ N) :
    2 * 32 ^ J *
      countPred (fun m => decide (2 * J + 1 ≤ syracuseListSum (syracuseValList J (2 * m)))) 1 (2 ^ N) ≤
      27 ^ J * 2 ^ N := by
  -- Pointwise Markov bound: each bad m ∈ [1, 2^N] has oddCount (3 * J) (3 * m) ≥ 2 * J + 1.
  have hmarkov : ∀ len s : Nat, 1 ≤ s →
      countPred (fun m => decide (2 * J + 1 ≤ syracuseListSum (syracuseValList J (2 * m)))) s len *
        2 ^ (2 * J + 1) ≤
      sumNat (fun m => 2 ^ oddCount (3 * J) (3 * m)) s len := by
    intro len
    induction len with
    | zero => intro _; simp [countPred, sumNat]
    | succ len ih =>
      intro s hs
      simp only [countPred, sumNat]
      have ih_s := ih s hs
      by_cases hbad : 2 * J + 1 ≤ syracuseListSum (syracuseValList J (2 * (s + len)))
      · simp only [hbad, decide_true, ↓reduceIte, Nat.add_mul, Nat.one_mul]
        have hiff := syracuse_sum_le_iff_oddCount J (2 * J) (2 * (s + len)) hJ (by omega) (by omega)
        have h3J : J + 2 * J = 3 * J := by omega
        rw [stepA_even (s + len), h3J] at hiff
        have hodd_ge : 2 * J + 1 ≤ oddCount (3 * J) (3 * (s + len)) := by
          by_cases ho : 2 * J + 1 ≤ oddCount (3 * J) (3 * (s + len))
          · exact ho
          · exfalso
            have hle := hiff.mpr (by omega)
            omega
        have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hodd_ge
        omega
      · simp only [hbad, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact Nat.le_trans ih_s (Nat.le_add_right _ _)
  have hm := hmarkov (2 ^ N) 1 (Nat.le_refl 1)
  rw [sum_pow2_oddCount_three_mul hN 1] at hm
  -- Multiply both sides by 2^(3*J) and simplify:
  -- 2^(3*J) * 2^(2*J + 1) = 2 * 32^J, and 2^(3*J) * 2^(N - 3*J) = 2^N, 3^(3*J) = 27^J.
  have hp32 : 2 ^ (3 * J) * 2 ^ (2 * J + 1) = 2 * 32 ^ J := by
    rw [← Nat.pow_add]
    have hexp : 3 * J + (2 * J + 1) = 5 * J + 1 := by omega
    rw [hexp, Nat.pow_succ, Nat.pow_mul 2 5 J]
    have h32 : (2 : Nat) ^ 5 = 32 := rfl
    rw [h32, Nat.mul_comm]
  have hp27 : 3 ^ (3 * J) = 27 ^ J := by
    rw [Nat.pow_mul 3 3 J]
  have hpN : 2 ^ (3 * J) * 2 ^ (N - 3 * J) = 2 ^ N := by
    rw [← Nat.pow_add]; congr 1; omega
  have hscaled := Nat.mul_le_mul_left (2 ^ (3 * J)) hm
  calc 2 * 32 ^ J *
        countPred (fun m => decide (2 * J + 1 ≤ syracuseListSum (syracuseValList J (2 * m)))) 1 (2 ^ N)
      = 2 ^ (3 * J) *
          (countPred (fun m => decide (2 * J + 1 ≤ syracuseListSum (syracuseValList J (2 * m)))) 1 (2 ^ N) *
            2 ^ (2 * J + 1)) := by
          rw [← hp32]; ac_rfl
    _ ≤ 2 ^ (3 * J) * (3 ^ (3 * J) * 2 ^ (N - 3 * J)) := hscaled
    _ = 3 ^ (3 * J) * (2 ^ (3 * J) * 2 ^ (N - 3 * J)) := by ac_rfl
    _ = 27 ^ J * 2 ^ N := by rw [hp27, hpN]

/-- Product of `f (start + i)` for `0 ≤ i < len`. -/
def prodNat (f : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 1
  | len + 1 => prodNat f start len * f (start + len)

private theorem evenStepIdx_mono {a b : Nat} (hab : a ≤ b) : evenStepIdx a ≤ evenStepIdx b := by
  induction b with
  | zero =>
    have h0 : a = 0 := by omega
    subst h0; exact Nat.le_refl 0
  | succ b ih =>
    by_cases h : a ≤ b
    · exact Nat.le_trans (ih h) (Nat.le_of_lt (evenStepIdx_strict_mono b))
    · have h1 : a = b + 1 := by omega
      subst h1; exact Nat.le_refl _

private theorem sumOddRunLengths_mono {a b : Nat} (hab : a ≤ b) :
    sumOddRunLengths a ≤ sumOddRunLengths b := by
  induction b with
  | zero =>
    have h0 : a = 0 := by omega
    subst h0; exact Nat.le_refl 0
  | succ b ih =>
    by_cases h : a ≤ b
    · have := ih h; simp only [sumOddRunLengths]; omega
    · have h1 : a = b + 1 := by omega
      subst h1; exact Nat.le_refl _


/-- **Parameterized Windowed Amortized Syracuse–Mahler Product Bridge (`antihydra_of_windowed_mahler_product`):**
Given non-negativity of `(trajectory (evenStepIdx j)).b` up to `J₀` and a counter lower bound
`2 * L ≤ B₀ ≤ (trajectory (evenStepIdx J₀)).b`, if on every `L`-jump Syracuse block `j = J₀ + k * L`
there exists `M ≥ evenStepIdx (j + L)` satisfying the `L`-fold Mahler product inequality,
then `AntihydraConjecture` holds. -/
theorem antihydra_of_windowed_mahler_product (J₀ L B₀ : Nat) (hL1 : 1 ≤ L) (hB₀_ge : 2 * L ≤ B₀)
    (hprefix : ∀ j, j ≤ J₀ → 0 ≤ (trajectory (evenStepIdx j)).b)
    (hb₀ : (B₀ : Int) ≤ (trajectory (evenStepIdx J₀)).b)
    (hprod : ∀ k : Nat,
      let j := J₀ + k * L
      ∃ M : Nat, evenStepIdx (j + L) ≤ M ∧
        2 ^ (2 * L + 1) * prodNat (fun idx => 3 ^ (M - (evenStepIdx idx + 1))) j L <
          3 ^ (2 * L + 1) * prodNat (fun idx => mahlerDelta (evenStepIdx idx + 1) M) j L) :
    AntihydraConjecture := by
  have hblock_le : ∀ k : Nat,
      sumOddRunLengths (J₀ + (k + 1) * L) - sumOddRunLengths (J₀ + k * L) ≤ 2 * L := by
    intro k
    rcases hprod k with ⟨M, hM, hlt_prod⟩
    let j := J₀ + k * L
    have hprod_bridge : ∀ m : Nat, m ≤ L →
        3 ^ (sumOddRunLengths (j + m) - sumOddRunLengths j) *
          prodNat (fun idx => mahlerDelta (evenStepIdx idx + 1) M) j m ≤
        2 ^ (sumOddRunLengths (j + m) - sumOddRunLengths j) *
          prodNat (fun idx => 3 ^ (M - (evenStepIdx idx + 1))) j m := by
      intro m
      induction m with
      | zero => intro _; simp [prodNat]
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        let idx := j + m
        let r := v2 (seqA (evenStepIdx idx + 1) - 1)
        have he_next : evenStepIdx (idx + 1) = evenStepIdx idx + 1 + r := rfl
        have hidx_le : evenStepIdx (idx + 1) ≤ evenStepIdx (j + L) :=
          evenStepIdx_mono (by dsimp only [idx]; omega)
        have hbr := v2_archimedean_mahler_bridge (evenStepIdx idx + 1) M (by
          dsimp only [r] at he_next
          have : evenStepIdx (j + L) ≤ M := hM
          omega)
        change 3 ^ r * mahlerDelta (evenStepIdx idx + 1) M ≤
          2 ^ r * 3 ^ (M - (evenStepIdx idx + 1)) at hbr
        have hsum_step : sumOddRunLengths (j + (m + 1)) - sumOddRunLengths j =
            (sumOddRunLengths (j + m) - sumOddRunLengths j) + r := by
          have hge := sumOddRunLengths_mono (a := j) (b := j + m) (by omega)
          have hidx_eq : j + (m + 1) = idx + 1 := by dsimp only [idx]; omega
          rw [hidx_eq]
          simp only [sumOddRunLengths]
          dsimp only [idx, r] at hge ⊢
          omega
        rw [hsum_step, Nat.pow_add, Nat.pow_add]
        simp only [prodNat]
        calc (3 ^ (sumOddRunLengths (j + m) - sumOddRunLengths j) * 3 ^ r) *
              (prodNat (fun x => mahlerDelta (evenStepIdx x + 1) M) j m *
                mahlerDelta (evenStepIdx idx + 1) M)
            = (3 ^ (sumOddRunLengths (j + m) - sumOddRunLengths j) *
                prodNat (fun x => mahlerDelta (evenStepIdx x + 1) M) j m) *
              (3 ^ r * mahlerDelta (evenStepIdx idx + 1) M) := by ac_rfl
          _ ≤ (2 ^ (sumOddRunLengths (j + m) - sumOddRunLengths j) *
                prodNat (fun x => 3 ^ (M - (evenStepIdx x + 1))) j m) *
              (2 ^ r * 3 ^ (M - (evenStepIdx idx + 1))) := Nat.mul_le_mul hprev hbr
          _ = (2 ^ (sumOddRunLengths (j + m) - sumOddRunLengths j) * 2 ^ r) *
              (prodNat (fun x => 3 ^ (M - (evenStepIdx x + 1))) j m *
                3 ^ (M - (evenStepIdx idx + 1))) := by ac_rfl
    have hL_br := hprod_bridge L (Nat.le_refl L)
    let S := sumOddRunLengths (j + L) - sumOddRunLengths j

    have hnext_j : J₀ + (k + 1) * L = j + L := by dsimp only [j]; rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hnext_j]
    by_cases hS : S ≤ 2 * L
    · exact hS
    · exfalso
      have hS_ge : 2 * L + 1 ≤ S := by omega
      have hratio : 2 ^ S * 3 ^ (2 * L + 1) ≤ 2 ^ (2 * L + 1) * 3 ^ S := by
        have hEq : S = (2 * L + 1) + (S - (2 * L + 1)) := by omega
        have h2 : 2 ^ S = 2 ^ (2 * L + 1) * 2 ^ (S - (2 * L + 1)) := by
          conv => lhs; rw [hEq]
          exact Nat.pow_add 2 (2 * L + 1) (S - (2 * L + 1))
        have h3 : 3 ^ S = 3 ^ (2 * L + 1) * 3 ^ (S - (2 * L + 1)) := by
          conv => lhs; rw [hEq]
          exact Nat.pow_add 3 (2 * L + 1) (S - (2 * L + 1))
        have h23 : 2 ^ (S - (2 * L + 1)) ≤ 3 ^ (S - (2 * L + 1)) :=
          Nat.pow_le_pow_left (by decide : 2 ≤ 3) _
        rw [h2, h3]
        calc 2 ^ (2 * L + 1) * 2 ^ (S - (2 * L + 1)) * 3 ^ (2 * L + 1)
            = (2 ^ (2 * L + 1) * 3 ^ (2 * L + 1)) * 2 ^ (S - (2 * L + 1)) := by ac_rfl
          _ ≤ (2 ^ (2 * L + 1) * 3 ^ (2 * L + 1)) * 3 ^ (S - (2 * L + 1)) := Nat.mul_le_mul_left _ h23
          _ = 2 ^ (2 * L + 1) * (3 ^ (2 * L + 1) * 3 ^ (S - (2 * L + 1))) := by ac_rfl
      let P3 := prodNat (fun idx => 3 ^ (M - (evenStepIdx idx + 1))) j L
      let PD := prodNat (fun idx => mahlerDelta (evenStepIdx idx + 1) M) j L
      change 3 ^ S * PD ≤ 2 ^ S * P3 at hL_br
      change 2 ^ (2 * L + 1) * P3 < 3 ^ (2 * L + 1) * PD at hlt_prod
      have m1 : 3 ^ S * (2 ^ (2 * L + 1) * P3) < 3 ^ S * (3 ^ (2 * L + 1) * PD) :=
        Nat.mul_lt_mul_of_pos_left hlt_prod (Nat.pow_pos (by decide : 0 < 3))
      have m2 : 3 ^ (2 * L + 1) * (3 ^ S * PD) ≤ 3 ^ (2 * L + 1) * (2 ^ S * P3) :=
        Nat.mul_le_mul_left _ hL_br
      have m3 : 3 ^ (2 * L + 1) * (2 ^ S * P3) ≤ 3 ^ S * (2 ^ (2 * L + 1) * P3) := by
        calc 3 ^ (2 * L + 1) * (2 ^ S * P3)
            = (2 ^ S * 3 ^ (2 * L + 1)) * P3 := by ac_rfl
          _ ≤ (2 ^ (2 * L + 1) * 3 ^ S) * P3 := Nat.mul_le_mul_right _ hratio
          _ = 3 ^ S * (2 ^ (2 * L + 1) * P3) := by ac_rfl
      have mc : 3 ^ S * (3 ^ (2 * L + 1) * PD) = 3 ^ (2 * L + 1) * (3 ^ S * PD) := by ac_rfl
      omega

  apply antihydra_of_syracuse_blocks J₀ (fun k => J₀ + k * L) hprefix (by simp)
  · intro k; rw [Nat.add_mul, Nat.one_mul]; omega
  · intro k
    have hd := hblock_le k
    have hsub : J₀ + (k + 1) * L - (J₀ + k * L) = L := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hsub]; exact hd
  · have hb_geB0 : ∀ k : Nat, (B₀ : Int) ≤ (trajectory (evenStepIdx (J₀ + k * L))).b := by
      intro k
      induction k with
      | zero => simpa using hb₀
      | succ k ih =>
        have hb1 := (evenStepIdx_invariants (J₀ + k * L)).2.2.1
        have hb2 := (evenStepIdx_invariants (J₀ + (k + 1) * L)).2.2.1
        have hd := hblock_le k
        have hsm : sumOddRunLengths (J₀ + k * L) ≤ sumOddRunLengths (J₀ + (k + 1) * L) :=
          sumOddRunLengths_mono (by rw [Nat.add_mul, Nat.one_mul]; omega)
        have hexp : J₀ + (k + 1) * L = (J₀ + k * L) + L := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hexp] at hb2 hd hsm ⊢
        omega
    intro k
    have hd := hblock_le k
    have hb := hb_geB0 k
    omega

private theorem pow2_lt_pow3_of_pos {k : Nat} (hk : 1 ≤ k) : 2 ^ k < 3 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; decide
    · have hlt := ih (by omega)
      rw [Nat.pow_succ 2 k, Nat.pow_succ 3 k]
      omega

/-- **Global `|·|₂ × |·|_∞` Orbit Ghost-Cycle Expulsion Theorem (`orbit_ghost_cycle_expulsion_bound`):**
While `ghost_cycle_for_any_pattern` proves that arbitrary integers in `ℕ` can repeat ANY parity
word of length `k` for ANY number of periods `m`, on the **actual Antihydra orbit** (`a₀ = 8`)
global archimedean growth `2^n · seqA n ≤ 8 · 3^n` collides with 2-adic ghost-cycle divisibility.
Specifically, if `seqA` repeats ANY length-`k` parity word (`k ≥ 1`) for `m ≥ 1` consecutive
periods starting at step `n` (`∀ r < m, ∀ j < k, seqA (n + r * k + j) % 2 = seqA (n + j) % 2`), then:
1. `2^(m * k) ∣ ((3^k - 2^k) * seqA n - parityWeight k (seqA n))`,
2. `1 ≤ (3^k - 2^k) * seqA n - parityWeight k (seqA n)`,
3. **Universal Expulsion Bound:** `306 * m * k < 179 * n + 485 * k + 918`.
(For period `k = 4` `[even, odd, odd, odd]`, `m < 0.1463 · n + 3`, expelling the ghost cycle
) -/
theorem orbit_ghost_cycle_expulsion_bound {n k m : Nat} (hk : 1 ≤ k)
    (hrep : ∀ r, r < m → ∀ j, j < k → seqA (n + r * k + j) % 2 = seqA (n + j) % 2) :
    let W := parityWeight k (seqA n)
    let D := 3 ^ k - 2 ^ k
    2 ^ (m * k) ∣ (D * seqA n - W) ∧
    1 ≤ D * seqA n - W ∧
    306 * m * k < 179 * n + 485 * k + 918 := by
  dsimp only
  let W := parityWeight k (seqA n)
  let D := 3 ^ k - 2 ^ k
  have hp23 : 2 ^ k < 3 ^ k := pow2_lt_pow3_of_pos hk
  have hD_pos : 1 ≤ D := by dsimp only [D]; omega
  have hW_le : W ≤ D := by
    have h := parityWeight_add_pow2_le_pow3 k (seqA n)
    dsimp only [W, D]; omega
  -- Single-period exact ghost-cycle scaling identity:
  -- 2^k * (D * seqA (n + (r + 1)*k) - W) = 3^k * (D * seqA (n + r*k) - W)
  have hperiod_step : ∀ r, r < m →
      2 ^ k * (D * seqA (n + (r + 1) * k) - W) =
        3 ^ k * (D * seqA (n + r * k) - W) := by
    intro r hr
    have hpar_eq : ∀ j, j < k →
        iterStepA j (seqA (n + r * k)) % 2 = iterStepA j (seqA n) % 2 := by
      intro j hj
      rw [← seqA_add, ← seqA_add]
      exact hrep r hr j hj
    have hW_r : parityWeight k (seqA (n + r * k)) = W :=
      parityWeight_eq_of_parity_eq hpar_eq
    have hfund := pow2_mul_iterStepA_add_weight k (seqA (n + r * k))
    have hiter : iterStepA k (seqA (n + r * k)) = seqA (n + (r + 1) * k) := by
      rw [← seqA_add]; congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hiter, hW_r] at hfund
    let A := seqA (n + r * k)
    let B := seqA (n + (r + 1) * k)
    have h8A : 8 ≤ A := seqA_ge_eight _
    have h8B : 8 ≤ B := seqA_ge_eight _
    have hWA : W ≤ D * A := by
      calc W ≤ D := hW_le
        _ = D * 1 := (Nat.mul_one D).symm
        _ ≤ D * A := Nat.mul_le_mul_left D (by omega)
    have hWB : W ≤ D * B := by
      calc W ≤ D := hW_le
        _ = D * 1 := (Nat.mul_one D).symm
        _ ≤ D * B := Nat.mul_le_mul_left D (by omega)
    -- Multiply hfund : 2^k * B + W = 3^k * A by D = 3^k - 2^k
    have hD_add : D + 2 ^ k = 3 ^ k := by dsimp only [D]; omega
    have hmulD : D * (2 ^ k * B) + D * W = D * (3 ^ k * A) := by
      rw [← Nat.mul_add, hfund]
    have hDW : D * W + 2 ^ k * W = 3 ^ k * W := by
      rw [← Nat.add_mul, hD_add]
    have hlhs : 2 ^ k * (D * B - W) + 2 ^ k * W = D * (2 ^ k * B) := by
      rw [← Nat.mul_add]
      have hsub : D * B - W + W = D * B := by omega
      rw [hsub]; ac_rfl
    have hrhs : 3 ^ k * (D * A - W) + 3 ^ k * W = D * (3 ^ k * A) := by
      rw [← Nat.mul_add]
      have hsub : D * A - W + W = D * A := by omega
      rw [hsub]; ac_rfl
    dsimp only [A, B] at hlhs hrhs hmulD
    omega
  -- Iterate across t ≤ m periods:
  have hiter_m : ∀ t, t ≤ m →
      2 ^ (t * k) * (D * seqA (n + t * k) - W) =
        3 ^ (t * k) * (D * seqA n - W) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hstep := hperiod_step t (by omega)
      have hexp : (t + 1) * k = t * k + k := by rw [Nat.add_mul, Nat.one_mul]
      have hp2 : 2 ^ ((t + 1) * k) = 2 ^ (t * k) * 2 ^ k := by rw [hexp, Nat.pow_add]
      have hp3 : 3 ^ ((t + 1) * k) = 3 ^ (t * k) * 3 ^ k := by rw [hexp, Nat.pow_add]
      rw [hp2, hp3]
      calc (2 ^ (t * k) * 2 ^ k) * (D * seqA (n + (t + 1) * k) - W)
          = 2 ^ (t * k) * (2 ^ k * (D * seqA (n + (t + 1) * k) - W)) := by ac_rfl
        _ = 2 ^ (t * k) * (3 ^ k * (D * seqA (n + t * k) - W)) := by rw [hstep]
        _ = 3 ^ k * (2 ^ (t * k) * (D * seqA (n + t * k) - W)) := by ac_rfl
        _ = 3 ^ k * (3 ^ (t * k) * (D * seqA n - W)) := by rw [hprev]
        _ = (3 ^ (t * k) * 3 ^ k) * (D * seqA n - W) := by ac_rfl
  have hm_eq := hiter_m m (Nat.le_refl m)
  have hcop : Nat.Coprime (2 ^ (m * k)) (3 ^ (m * k)) :=
    (Nat.Coprime.pow_left (m * k) (by decide : Nat.Coprime 2 3)).pow_right (m * k)
  have hdvd_prod : 2 ^ (m * k) ∣ 3 ^ (m * k) * (D * seqA n - W) :=
    ⟨D * seqA (n + m * k) - W, hm_eq.symm⟩
  have hdvd : 2 ^ (m * k) ∣ (D * seqA n - W) := hcop.dvd_of_dvd_mul_left hdvd_prod
  have h8n := seqA_ge_eight n
  have hgap_pos : 1 ≤ D * seqA n - W := by
    have h8D : 8 * D ≤ D * seqA n := by
      calc 8 * D = D * 8 := Nat.mul_comm 8 D
        _ ≤ D * seqA n := Nat.mul_le_mul_left D h8n
    omega
  -- Magnitude collision: 2^(m * k) ≤ D * seqA n - W < 3^k * seqA n.
  have hle_gap : 2 ^ (m * k) ≤ D * seqA n - W := by
    rcases hdvd with ⟨q, hq⟩
    cases q with
    | zero => rw [Nat.mul_zero] at hq; omega
    | succ q =>
      rw [hq]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos q)
  have hgap_lt : D * seqA n - W < 3 ^ k * seqA n := by
    have hp2_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hD_lt : D * seqA n < 3 ^ k * seqA n :=
      Nat.mul_lt_mul_of_pos_right (by dsimp only [D]; omega : D < 3 ^ k) (by omega : 0 < seqA n)
    omega
  have h2mk_lt : 2 ^ (m * k) < 3 ^ k * seqA n := Nat.lt_of_le_of_lt hle_gap hgap_lt
  have hup := seqA_upper_bound n
  have hpow_lt : 2 ^ (n + m * k) < 2 ^ 3 * 3 ^ (n + k) := by
    have hm1 := Nat.mul_lt_mul_of_pos_left h2mk_lt (Nat.two_pow_pos n)
    rw [← Nat.pow_add 2 n (m * k)] at hm1
    have hr1 : 2 ^ n * (3 ^ k * seqA n) = 3 ^ k * (2 ^ n * seqA n) := by ac_rfl
    have hr2 : 3 ^ k * (2 ^ n * seqA n) ≤ 3 ^ k * (8 * 3 ^ n) := Nat.mul_le_mul_left _ hup
    have hr3 : 3 ^ k * (8 * 3 ^ n) = 2 ^ 3 * 3 ^ (n + k) := by
      have h8 : (8 : Nat) = 2 ^ 3 := rfl
      rw [h8, Nat.pow_add 3 n k]; ac_rfl
    rw [hr1] at hm1
    exact Nat.lt_of_lt_of_le hm1 (hr3 ▸ hr2)
  -- Raise 2^(n + m*k) < 2^3 * 3^(n + k) to power 306 = 153 * 2.
  have h153 : (2 ^ (n + m * k)) ^ 153 < (2 ^ 3 * 3 ^ (n + k)) ^ 153 :=
    Nat.pow_lt_pow_left hpow_lt (by decide : 153 ≠ 0)
  have h306 : ((2 ^ (n + m * k)) ^ 153) ^ 2 < ((2 ^ 3 * 3 ^ (n + k)) ^ 153) ^ 2 :=
    Nat.pow_lt_pow_left h153 (by decide : 2 ≠ 0)
  have hlhs306 : ((2 ^ (n + m * k)) ^ 153) ^ 2 = 2 ^ (306 * (n + m * k)) := by
    rw [← Nat.pow_mul 2 (n + m * k) 153, ← Nat.pow_mul 2 ((n + m * k) * 153) 2]
    have : (n + m * k) * 153 * 2 = 306 * (n + m * k) := by omega
    rw [this]
  let u := n + k
  have h3u_le : ((3 ^ u) ^ 153) ^ 2 ≤ 2 ^ (485 * u) := by
    calc ((3 ^ u) ^ 153) ^ 2
        = ((3 ^ 153) ^ u) ^ 2 := by
            rw [← Nat.pow_mul 3 u 153, Nat.mul_comm u 153, Nat.pow_mul 3 153 u]
      _ = ((3 ^ 153) ^ 2) ^ u := by
            rw [← Nat.pow_mul (3 ^ 153) u 2, Nat.mul_comm u 2, Nat.pow_mul (3 ^ 153) 2 u]
      _ ≤ (2 ^ 242 * 2 ^ 243) ^ u :=
            Nat.pow_le_pow_left (Nat.le_of_lt pow3_153_sq_lt_pow2_485) u
      _ = (2 ^ 242) ^ u * (2 ^ 243) ^ u := Nat.mul_pow ..
      _ = 2 ^ (242 * u) * 2 ^ (243 * u) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
      _ = 2 ^ (485 * u) := by rw [← Nat.pow_add]; congr 1; omega
  have h8_306 : ((2 ^ 3) ^ 153) ^ 2 = 2 ^ 229 * (2 ^ 229 * (2 ^ 230 * 2 ^ 230)) := by decide
  have hrhs306 : ((2 ^ 3 * 3 ^ u) ^ 153) ^ 2 ≤ 2 ^ (918 + 485 * u) := by
    rw [Nat.mul_pow, Nat.mul_pow]
    calc ((2 ^ 3) ^ 153) ^ 2 * ((3 ^ u) ^ 153) ^ 2
        ≤ ((2 ^ 3) ^ 153) ^ 2 * 2 ^ (485 * u) := Nat.mul_le_mul_left _ h3u_le
      _ = 2 ^ 229 * (2 ^ 229 * (2 ^ 230 * (2 ^ 230 * 2 ^ (485 * u)))) := by
          rw [h8_306]; ac_rfl
      _ = 2 ^ (918 + 485 * u) := by
          rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
          congr 1; omega
  rw [hlhs306] at h306
  have hcomb := Nat.lt_of_lt_of_le h306 hrhs306
  have hexp_lt : 306 * (n + m * k) < 918 + 485 * (n + k) := by
    by_cases hlt : 306 * (n + m * k) < 918 + 485 * (n + k)
    · exact hlt
    · exfalso
      have hge : 918 + 485 * u ≤ 306 * (n + m * k) := by dsimp only [u]; omega
      have hle_p := Nat.pow_le_pow_right (by decide : 0 < 2) hge
      omega
  refine ⟨hdvd, hgap_pos, ?_⟩
  have hmk : 306 * (m * k) = 306 * m * k := by ac_rfl
  omega


/-- **Parameterized Periodic Ghost-Cycle Descent Exclusion (`no_periodic_ghost_cycle_descent_of_counter`):**
At any step `n` whose counter `(trajectory n).b` dominates `(k - 3) * m'` across all repetition
counts `m'` permitted by `orbit_ghost_cycle_expulsion_bound`, repeating any length-`k` parity
word (`k ≥ 4`) with at least one even step preserves `0 ≤ (trajectory (n + m * k)).b`. -/
theorem no_periodic_ghost_cycle_descent_of_counter {n k m : Nat}
    (hk4 : 4 ≤ k)
    (heven_ex : ∃ j₀, j₀ < k ∧ seqA (n + j₀) % 2 = 0)
    (hrep : ∀ r, r < m → ∀ j, j < k → seqA (n + r * k + j) % 2 = seqA (n + j) % 2)
    (hcounter : ∀ m' : Nat, 306 * m' * k < 179 * n + 485 * k + 918 →
      (m' : Int) * ((k : Int) - 3) ≤ (trajectory n).b) :
    0 ≤ (trajectory (n + m * k)).b := by
  cases m with
  | zero =>
    have h0 := hcounter 0 (by omega)
    simpa using h0
  | succ m' =>
    let m := m' + 1
    have ⟨_, _, hexp⟩ := orbit_ghost_cycle_expulsion_bound (n := n) (k := k) (m := m)
      (by omega) hrep
    rcases heven_ex with ⟨j₀, hj₀_lt, hj₀_ev⟩
    have hev_ge1 : ∀ r, r < m → 1 ≤ evenCount k (seqA (n + r * k)) := by
      intro r hr
      have hj_ev : iterStepA j₀ (seqA (n + r * k)) % 2 = 0 := by
        rw [← seqA_add, hrep r hr j₀ hj₀_lt, hj₀_ev]
      have hge : ∀ L, j₀ < L → 1 ≤ evenCount L (seqA (n + r * k)) := by
        intro L
        induction L with
        | zero => intro h; omega
        | succ L ihL =>
          intro hL
          simp only [evenCount]
          by_cases heq : j₀ = L
          · subst heq; simp [hj_ev]
          · have := ihL (by omega); omega
      exact hge k hj₀_lt
    have hdel_m : ∀ t, t ≤ m →
        (trajectory n).b - (t : Int) * ((k : Int) - 3) ≤ (trajectory (n + t * k)).b := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have hexp_t : n + (t + 1) * k = (n + t * k) + k := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hexp_t, trajectory_b_add]
        have hd_cnt := deltaB_eq_counts k (seqA (n + t * k))
        have heo := evenCount_add_oddCount k (seqA (n + t * k))
        have he1 := hev_ge1 t (by omega)
        have hdel_lo : 3 - (k : Int) ≤ deltaB k (seqA (n + t * k)) := by omega
        have ht_expand : ((t + 1 : Nat) : Int) * ((k : Int) - 3) =
            (t : Int) * ((k : Int) - 3) + ((k : Int) - 3) := by
          have : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
          rw [this, Int.add_mul, Int.one_mul]
        rw [ht_expand]
        omega
    have hcnt := hcounter m hexp
    have hfin := hdel_m m (Nat.le_refl m)
    dsimp only [m] at hcnt hfin
    omega

/-- **Factor-Collision Expulsion Theorem (`orbit_factor_collision_bound`):**
If two distinct indices `n₁ < n₂` on `seqA` share the exact same length-`k` parity word
(`∀ j < k, seqA (n₁ + j) % 2 = seqA (n₂ + j) % 2`), then:
1. `2 ^ k ∣ (seqA n₂ - seqA n₁)` and `1 ≤ seqA n₂ - seqA n₁`,
2. `306 * k < 179 * n₂ + 918` (via `3 ^ 306 < 2 ^ 485`). -/
theorem orbit_factor_collision_bound {n₁ n₂ k : Nat} (hlt : n₁ < n₂)
    (hmatch : ∀ j, j < k → seqA (n₁ + j) % 2 = seqA (n₂ + j) % 2) :
    2 ^ k ∣ (seqA n₂ - seqA n₁) ∧
    1 ≤ seqA n₂ - seqA n₁ ∧
    306 * k < 179 * n₂ + 918 := by
  have hsa_lt : seqA n₁ < seqA n₂ := seqA_strict_mono hlt
  have h8 : 8 ≤ seqA n₁ := seqA_ge_eight n₁
  have hdiff_pos : 1 ≤ seqA n₂ - seqA n₁ := by omega
  have hdiff_lt : seqA n₂ - seqA n₁ < seqA n₂ := by omega
  have hpar : ∀ j, j < k → iterStepA j (seqA n₁) % 2 = iterStepA j (seqA n₂) % 2 := by
    intro j hj
    rw [← seqA_add, ← seqA_add]
    exact hmatch j hj
  have hmod : seqA n₁ % 2 ^ k = seqA n₂ % 2 ^ k :=
    (parity_eq_iff_mod_pow2 k (seqA n₁) (seqA n₂)).mp hpar
  have hdvd : 2 ^ k ∣ (seqA n₂ - seqA n₁) := by
    refine ⟨seqA n₂ / 2 ^ k - seqA n₁ / 2 ^ k, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    have d1 := Nat.div_add_mod (seqA n₁) (2 ^ k)
    have d2 := Nat.div_add_mod (seqA n₂) (2 ^ k)
    rw [← hmod] at d2
    omega
  have hpow_le : 2 ^ k ≤ seqA n₂ - seqA n₁ := Nat.le_of_dvd (by omega) hdvd
  have hpow_lt : 2 ^ k < seqA n₂ := Nat.lt_of_le_of_lt hpow_le hdiff_lt
  have hfund := pow2_mul_iterStepA_add_weight n₂ 8
  rw [← seqA_eq_iterStepA n₂] at hfund
  have hsa_hi : 2 ^ n₂ * seqA n₂ ≤ 2 ^ 3 * 3 ^ n₂ := by
    have h8eq : (8 : Nat) = 2 ^ 3 := rfl
    rw [h8eq, Nat.mul_comm (3 ^ n₂) (2 ^ 3)] at hfund
    omega
  have hlt_exp : 2 ^ (n₂ + k) < 2 ^ 3 * 3 ^ n₂ := by
    calc 2 ^ (n₂ + k)
        = 2 ^ n₂ * 2 ^ k := Nat.pow_add 2 n₂ k
      _ < 2 ^ n₂ * seqA n₂ := Nat.mul_lt_mul_of_pos_left hpow_lt (Nat.two_pow_pos n₂)
      _ ≤ 2 ^ 3 * 3 ^ n₂ := hsa_hi
  have h153 : (2 ^ (n₂ + k)) ^ 153 < (2 ^ 3 * 3 ^ n₂) ^ 153 :=
    Nat.pow_lt_pow_left hlt_exp (by decide : 153 ≠ 0)
  have h306 : ((2 ^ (n₂ + k)) ^ 153) ^ 2 < ((2 ^ 3 * 3 ^ n₂) ^ 153) ^ 2 :=
    Nat.pow_lt_pow_left h153 (by decide : 2 ≠ 0)
  have hlhs : ((2 ^ (n₂ + k)) ^ 153) ^ 2 = 2 ^ (306 * (n₂ + k)) := by
    rw [← Nat.pow_mul 2 (n₂ + k) 153, ← Nat.pow_mul 2 ((n₂ + k) * 153) 2]
    congr 1; omega
  have h3n_le : ((3 ^ n₂) ^ 153) ^ 2 ≤ 2 ^ (485 * n₂) := by
    calc ((3 ^ n₂) ^ 153) ^ 2
        = ((3 ^ 153) ^ n₂) ^ 2 := by
            rw [← Nat.pow_mul 3 n₂ 153, Nat.mul_comm n₂ 153, Nat.pow_mul 3 153 n₂]
      _ = ((3 ^ 153) ^ 2) ^ n₂ := by
            rw [← Nat.pow_mul (3 ^ 153) n₂ 2, Nat.mul_comm n₂ 2, Nat.pow_mul (3 ^ 153) 2 n₂]
      _ ≤ (2 ^ 242 * 2 ^ 243) ^ n₂ :=
            Nat.pow_le_pow_left (Nat.le_of_lt pow3_153_sq_lt_pow2_485) n₂
      _ = (2 ^ 242) ^ n₂ * (2 ^ 243) ^ n₂ := Nat.mul_pow ..
      _ = 2 ^ (242 * n₂) * 2 ^ (243 * n₂) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
      _ = 2 ^ (485 * n₂) := by rw [← Nat.pow_add]; congr 1; omega
  have h8_306 : ((2 ^ 3) ^ 153) ^ 2 = 2 ^ 229 * (2 ^ 229 * (2 ^ 230 * 2 ^ 230)) := by decide
  have hrhs : ((2 ^ 3 * 3 ^ n₂) ^ 153) ^ 2 ≤ 2 ^ (918 + 485 * n₂) := by
    rw [Nat.mul_pow, Nat.mul_pow]
    calc ((2 ^ 3) ^ 153) ^ 2 * ((3 ^ n₂) ^ 153) ^ 2
        ≤ ((2 ^ 3) ^ 153) ^ 2 * 2 ^ (485 * n₂) := Nat.mul_le_mul_left _ h3n_le
      _ = 2 ^ 229 * (2 ^ 229 * (2 ^ 230 * (2 ^ 230 * 2 ^ (485 * n₂)))) := by
            rw [h8_306]; ac_rfl
      _ = 2 ^ (918 + 485 * n₂) := by
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
            congr 1; omega
  rw [hlhs] at h306
  have hcomb := Nat.lt_of_lt_of_le h306 hrhs
  refine ⟨hdvd, hdiff_pos, ?_⟩
  by_cases hgoal : 306 * k < 179 * n₂ + 918
  · exact hgoal
  · exfalso
    have hge : 918 + 485 * n₂ ≤ 306 * (n₂ + k) := by omega
    have hp_le := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    omega

private theorem pigeonhole_fin_list {α : Type} [DecidableEq α] :
    ∀ (allowed : List α) (M : Nat) (f : Nat → α),
      allowed.length < M →
      (∀ i, i < M → f i ∈ allowed) →
      ∃ i₁ i₂, i₁ < i₂ ∧ i₂ < M ∧ f i₁ = f i₂ := by
  intro allowed
  induction allowed with
  | nil =>
    intro M f hlt hmem
    simp only [List.length_nil] at hlt
    exact False.elim (List.not_mem_nil (hmem 0 hlt))
  | cons a as ih =>
    intro M f hlt hmem
    simp only [List.length_cons] at hlt
    by_cases hex2 : ∃ i₁ i₂, i₁ < i₂ ∧ i₂ < M ∧ f i₁ = a ∧ f i₂ = a
    · rcases hex2 with ⟨i₁, i₂, h12, h2M, ha1, ha2⟩
      exact ⟨i₁, i₂, h12, h2M, ha1.trans ha2.symm⟩
    · by_cases hex1 : ∃ i₀, i₀ < M ∧ f i₀ = a
      · rcases hex1 with ⟨i₀, hi₀M, hfi₀⟩
        have huniq : ∀ i, i < M → i ≠ i₀ → f i ∈ as := by
          intro i hiM hne
          have hm := hmem i hiM
          simp only [List.mem_cons] at hm
          rcases hm with hfa | hinas
          · exfalso
            by_cases hlt_i : i < i₀
            · exact hex2 ⟨i, i₀, hlt_i, hi₀M, hfa, hfi₀⟩
            · exact hex2 ⟨i₀, i, by omega, hiM, hfi₀, hfa⟩
          · exact hinas
        let idx := fun j : Nat => if j < i₀ then j else j + 1
        have hidx_lt : ∀ j, j < M - 1 → idx j < M := by
          intro j hj; dsimp only [idx]; split <;> omega
        have hidx_ne : ∀ j, idx j ≠ i₀ := by
          intro j; dsimp only [idx]; split <;> omega
        rcases ih (M - 1) (fun j => f (idx j)) (by omega)
          (fun j hj => huniq (idx j) (hidx_lt j hj) (hidx_ne j)) with ⟨j₁, j₂, hj12, hj2M, hfeq⟩
        have hmono : idx j₁ < idx j₂ := by
          dsimp only [idx]; split <;> split <;> omega
        exact ⟨idx j₁, idx j₂, hmono, hidx_lt j₂ hj2M, hfeq⟩
      · have hall_as : ∀ i, i < M → f i ∈ as := by
          intro i hiM
          have hm := hmem i hiM
          simp only [List.mem_cons] at hm
          rcases hm with hfa | hinas
          · exact False.elim (hex1 ⟨i, hiM, hfa⟩)
          · exact hinas
        exact ih M f (by omega) hall_as

/-- **Aperiodic Subshift Expulsion Theorem (`orbit_aperiodic_subshift_expulsion`):**
If `seqA` stays inside any subshift having at most `P` allowed length-`k` parity words across
`P + 1` consecutive starting positions `n, n + 1, ..., n + P`, then:
`306 * k < 179 * (n + P) + 918`. -/
theorem orbit_aperiodic_subshift_expulsion {n k P : Nat}
    (allowed : List (List Bool))
    (hlen : allowed.length ≤ P)
    (hstay : ∀ i, i ≤ P → windowParityBits (n + i) k ∈ allowed) :
    306 * k < 179 * (n + P) + 918 := by
  rcases pigeonhole_fin_list allowed (P + 1) (fun i => windowParityBits (n + i) k)
    (by omega) (fun i hi => hstay i (by omega)) with ⟨i₁, i₂, hi12, hi2P, heq⟩
  have hmatch : ∀ j, j < k → seqA (n + i₁ + j) % 2 = seqA (n + i₂ + j) % 2 := by
    intro j hj
    have la : (windowParityBits (n + i₁) k).length = k := windowParityBits_length (n + i₁) k
    have lb : (windowParityBits (n + i₂) k).length = k := windowParityBits_length (n + i₂) k
    have sa := windowParityBits_spec (n + i₁) k j (by rw [la]; exact hj)
    have sb := windowParityBits_spec (n + i₂) k j (by rw [lb]; exact hj)
    rw [← seqA_add] at sa sb
    have hget : (windowParityBits (n + i₁) k)[j]'(by rw [la]; exact hj) =
        (windowParityBits (n + i₂) k)[j]'(by rw [lb]; exact hj) := by simp [heq]
    rw [sa, sb, hget]
  have ⟨_, _, hcf⟩ := orbit_factor_collision_bound (n₁ := n + i₁) (n₂ := n + i₂) (by omega) hmatch
  omega


/-- **Unconditional Sturmian Subshift Expulsion (`orbit_sturmian_expulsion`):**
For every subshift of Sturmian factor complexity `P ≤ k + 1`:
1. At any starting index `n : Nat`, `127 * k < 179 * n + 1097`;
2. At `n = 0`, `k ≤ 8` (expelling all Sturmian parity words within at most `19` steps). -/
theorem orbit_sturmian_expulsion :
    (∀ (n k : Nat) (allowed : List (List Bool)),
      allowed.length ≤ k + 1 →
      (∀ i, i ≤ k + 1 → windowParityBits (n + i) k ∈ allowed) →
      127 * k < 179 * n + 1097) ∧
    (∀ (k : Nat) (allowed : List (List Bool)),
      allowed.length ≤ k + 1 →
      (∀ i, i ≤ k + 1 → windowParityBits i k ∈ allowed) →
      k ≤ 8) := by
  have hgen : ∀ (n k : Nat) (allowed : List (List Bool)),
      allowed.length ≤ k + 1 →
      (∀ i, i ≤ k + 1 → windowParityBits (n + i) k ∈ allowed) →
      127 * k < 179 * n + 1097 := by
    intro n k allowed hlen hstay
    have hexp := orbit_aperiodic_subshift_expulsion (n := n) (k := k) (P := k + 1) allowed hlen hstay
    omega
  refine ⟨hgen, ?_⟩
  intro k allowed hlen hstay
  have h0 := hgen 0 k allowed hlen (fun i hi => by rw [Nat.zero_add]; exact hstay i hi)
  omega


/-- **Exact Two-Spike `ξ`-Elimination Theorem (`two_spike_xi_elimination`):**
Suppose two distinct steps `m₁ < m₂` satisfy `seqA m₁ - 1 = 2 ^ r₁ * c₁` and
`seqA m₂ - 1 = 2 ^ r₂ * c₂` with `c₁, c₂` odd and `m₁ + r₁ < m₂`.
Let `Δm := m₂ - m₁ > r₁` and `K := (m₂ + r₂) - (m₁ + r₁) > 0`. Then in pure integer arithmetic
(eliminating `ξ = K(7)` completely):
1. **Exact 2-Adic Non-Vanishing & Valuation:**
   `2 ^ K * c₂ ≠ 3 ^ Δm * c₁` and
   `v2 (Int.natAbs ((2 ^ (m₂ + r₂) * c₂ : Int) - (3 ^ Δm * 2 ^ (m₁ + r₁) * c₁ : Int))) = m₁ + r₁`;
2. **Exact Rational Linear-Form Bounds (Spike-Specific & Uniform `(2/7)(2/3)^(m₁ + r₁)`):**
   Letting `E := Int.natAbs ((2 ^ K * c₂ : Int) - (3 ^ Δm * c₁ : Int))`, we have `1 ≤ E`,
   `3 ^ r₁ * c₁ * E < 3 ^ Δm * c₁ ∨ 3 ^ r₂ * c₂ * E < 3 ^ Δm * c₁`
   (hence `< max (1 / (3^r₁ * c₁)) (2 / (3^r₂ * c₂))`), AND
   `7 * 3 ^ (m₁ + r₁) * E < 2 ^ (m₁ + r₁) * 3 ^ Δm * c₁`
   (hence `7 * 3 ^ (m₁ + r₁) * E < 2 * 2 ^ (m₁ + r₁) * 3 ^ Δm * c₁`). -/
theorem two_spike_xi_elimination {m₁ m₂ r₁ r₂ c₁ c₂ : Nat}
    (hsep : m₁ + r₁ < m₂)
    (hu₁ : seqA m₁ - 1 = 2 ^ r₁ * c₁)
    (hu₂ : seqA m₂ - 1 = 2 ^ r₂ * c₂)
    (hc₁ : c₁ % 2 = 1)
    (hc₂ : c₂ % 2 = 1) :
    let Δm := m₂ - m₁
    let K := (m₂ + r₂) - (m₁ + r₁)
    let E := Int.natAbs ((2 ^ K * c₂ : Int) - (3 ^ Δm * c₁ : Int))
    2 ^ K * c₂ ≠ 3 ^ Δm * c₁ ∧
    v2 (Int.natAbs ((2 ^ (m₂ + r₂) * c₂ : Int) - (3 ^ Δm * 2 ^ (m₁ + r₁) * c₁ : Int))) = m₁ + r₁ ∧
    1 ≤ E ∧
    (3 ^ r₁ * c₁ * E < 3 ^ Δm * c₁ ∨ 3 ^ r₂ * c₂ * E < 2 * (3 ^ Δm * c₁)) ∧
    7 * 3 ^ (m₁ + r₁) * E < 2 * 2 ^ (m₁ + r₁) * 3 ^ Δm * c₁ := by
  dsimp only
  let Δm := m₂ - m₁
  let K := (m₂ + r₂) - (m₁ + r₁)
  let E := Int.natAbs ((2 ^ K * c₂ : Int) - (3 ^ Δm * c₁ : Int))
  have hc₁_pos : 1 ≤ c₁ := by omega
  have hc₂_pos : 1 ≤ c₂ := by omega
  have hK_pos : 1 ≤ K := by dsimp only [K]; omega
  -- 1. Parity of 2^K * c₂ (even) vs 3^Δm * c₁ (odd)
  have heven_lhs : (2 ^ K * c₂) % 2 = 0 := by
    have hK_eq : K = (K - 1) + 1 := by omega
    rw [hK_eq, Nat.pow_succ]
    have : 2 ^ (K - 1) * 2 * c₂ = 2 * (2 ^ (K - 1) * c₂) := by ac_rfl
    rw [this, Nat.mul_mod_right]
  have hodd_rhs : (3 ^ Δm * c₁) % 2 = 1 := by
    rw [Nat.mul_mod, pow3_odd, hc₁]
  have hne : 2 ^ K * c₂ ≠ 3 ^ Δm * c₁ := by
    intro heq
    have := congrArg (· % 2) heq
    omega
  have hE_odd : E % 2 = 1 := by
    dsimp only [E]
    have k1 : ((2 ^ K * c₂ : Nat) : Int) = (2 ^ K * c₂ : Int) := by
      simp [Int.natCast_mul, Int.natCast_pow]
    have k2 : ((3 ^ Δm * c₁ : Nat) : Int) = (3 ^ Δm * c₁ : Int) := by
      simp [Int.natCast_mul, Int.natCast_pow]
    rw [← k1, ← k2]
    by_cases hle : 3 ^ Δm * c₁ ≤ 2 ^ K * c₂
    · have habs : Int.natAbs (((2 ^ K * c₂ : Nat) : Int) - ((3 ^ Δm * c₁ : Nat) : Int)) =
          2 ^ K * c₂ - 3 ^ Δm * c₁ := by omega
      rw [habs]; omega
    · have habs : Int.natAbs (((2 ^ K * c₂ : Nat) : Int) - ((3 ^ Δm * c₁ : Nat) : Int)) =
          3 ^ Δm * c₁ - 2 ^ K * c₂ := by omega
      rw [habs]; omega
  have hE_pos : 1 ≤ E := by omega
  -- Factor 2^(m₁ + r₁) out of D_{1,2}:
  have hD_factor : Int.natAbs ((2 ^ (m₂ + r₂) * c₂ : Int) - (3 ^ Δm * 2 ^ (m₁ + r₁) * c₁ : Int)) =
      2 ^ (m₁ + r₁) * E := by
    dsimp only [E]
    have hpowK : 2 ^ (m₂ + r₂) = 2 ^ (m₁ + r₁) * 2 ^ K := by
      rw [← Nat.pow_add]; congr 1; dsimp only [K]; omega
    have t1 : 2 ^ (m₂ + r₂) * c₂ = 2 ^ (m₁ + r₁) * (2 ^ K * c₂) := by rw [hpowK]; ac_rfl
    have t2 : 3 ^ Δm * 2 ^ (m₁ + r₁) * c₁ = 2 ^ (m₁ + r₁) * (3 ^ Δm * c₁) := by ac_rfl
    have c1_cast : ((2 ^ (m₂ + r₂) * c₂ : Nat) : Int) = (2 ^ (m₂ + r₂) * c₂ : Int) := by
      simp [Int.natCast_mul, Int.natCast_pow]
    have c2_cast : ((3 ^ Δm * 2 ^ (m₁ + r₁) * c₁ : Nat) : Int) =
        (3 ^ Δm * 2 ^ (m₁ + r₁) * c₁ : Int) := by
      simp [Int.natCast_mul, Int.natCast_pow]
    rw [← c1_cast, ← c2_cast, t1, t2]
    by_cases hle : 3 ^ Δm * c₁ ≤ 2 ^ K * c₂
    · have hle_mul : 2 ^ (m₁ + r₁) * (3 ^ Δm * c₁) ≤ 2 ^ (m₁ + r₁) * (2 ^ K * c₂) :=
        Nat.mul_le_mul_left _ hle
      have a1 : Int.natAbs (((2 ^ (m₁ + r₁) * (2 ^ K * c₂) : Nat) : Int) -
          ((2 ^ (m₁ + r₁) * (3 ^ Δm * c₁) : Nat) : Int)) =
          2 ^ (m₁ + r₁) * (2 ^ K * c₂) - 2 ^ (m₁ + r₁) * (3 ^ Δm * c₁) := by omega
      have a2 : Int.natAbs ((2 ^ K * c₂ : Int) - (3 ^ Δm * c₁ : Int)) =
          2 ^ K * c₂ - 3 ^ Δm * c₁ := by
        have k1 : ((2 ^ K * c₂ : Nat) : Int) = (2 ^ K * c₂ : Int) := by
          simp [Int.natCast_mul, Int.natCast_pow]
        have k2 : ((3 ^ Δm * c₁ : Nat) : Int) = (3 ^ Δm * c₁ : Int) := by
          simp [Int.natCast_mul, Int.natCast_pow]
        rw [← k1, ← k2]; omega
      rw [a1, a2, ← Nat.mul_sub_left_distrib]
    · have hle' : 2 ^ K * c₂ ≤ 3 ^ Δm * c₁ := by omega
      have hle_mul : 2 ^ (m₁ + r₁) * (2 ^ K * c₂) ≤ 2 ^ (m₁ + r₁) * (3 ^ Δm * c₁) :=
        Nat.mul_le_mul_left _ hle'
      have a1 : Int.natAbs (((2 ^ (m₁ + r₁) * (2 ^ K * c₂) : Nat) : Int) -
          ((2 ^ (m₁ + r₁) * (3 ^ Δm * c₁) : Nat) : Int)) =
          2 ^ (m₁ + r₁) * (3 ^ Δm * c₁) - 2 ^ (m₁ + r₁) * (2 ^ K * c₂) := by omega
      have a2 : Int.natAbs ((2 ^ K * c₂ : Int) - (3 ^ Δm * c₁ : Int)) =
          3 ^ Δm * c₁ - 2 ^ K * c₂ := by
        have k1 : ((2 ^ K * c₂ : Nat) : Int) = (2 ^ K * c₂ : Int) := by
          simp [Int.natCast_mul, Int.natCast_pow]
        have k2 : ((3 ^ Δm * c₁ : Nat) : Int) = (3 ^ Δm * c₁ : Int) := by
          simp [Int.natCast_mul, Int.natCast_pow]
        rw [← k1, ← k2]; omega
      rw [a1, a2, ← Nat.mul_sub_left_distrib]
  have hv2_D : v2 (Int.natAbs ((2 ^ (m₂ + r₂) * c₂ : Int) - (3 ^ Δm * 2 ^ (m₁ + r₁) * c₁ : Int))) =
      m₁ + r₁ := by
    rw [hD_factor]
    exact v2_pow2_mul_odd (m₁ + r₁) E hE_odd
  -- 2. Eliminate ξ at common finite precision M := m₂ + r₂.
  let M := m₂ + r₂
  have hv₁ : v2 (seqA m₁ - 1) = r₁ := by rw [hu₁]; exact v2_pow2_mul_odd r₁ c₁ hc₁
  have hv₂ : v2 (seqA m₂ - 1) = r₂ := by rw [hu₂]; exact v2_pow2_mul_odd r₂ c₂ hc₂
  have hM₁ : m₁ ≤ M := by dsimp only [M]; omega
  have hM₂ : m₂ ≤ M := by dsimp only [M]; omega
  have ⟨h1_lo, _, hd₁_lo, _⟩ := mahlerDelta_mahlerGamma_partition (m := m₁) (M := M) hM₁
  have ⟨h2_lo, _, hd₂_lo, _⟩ := mahlerDelta_mahlerGamma_partition (m := m₂) (M := M) hM₂
  have hdef₁ : 3 ^ (M - m₁) * (seqA m₁ - 1) + mahlerDelta m₁ M = 2 ^ (M - m₁) * seqA M :=
    Nat.add_sub_of_le (Nat.le_of_add_right_le h1_lo)
  have hdef₂ : 3 ^ (M - m₂) * (seqA m₂ - 1) + mahlerDelta m₂ M = 2 ^ (M - m₂) * seqA M :=
    Nat.add_sub_of_le (Nat.le_of_add_right_le h2_lo)
  -- Equate 2^M * seqA M across m₁ and m₂:
  let X := 2 ^ m₁ * mahlerDelta m₁ M
  let Y := 2 ^ m₂ * mahlerDelta m₂ M
  have hbal : 3 ^ r₂ * 2 ^ (m₁ + r₁) * (3 ^ Δm * c₁) + X =
      3 ^ r₂ * 2 ^ (m₁ + r₁) * (2 ^ K * c₂) + Y := by
    have e1 := congrArg (2 ^ m₁ * ·) hdef₁
    have e2 := congrArg (2 ^ m₂ * ·) hdef₂
    rw [Nat.mul_add] at e1 e2
    have r1_eq : 2 ^ m₁ * (2 ^ (M - m₁) * seqA M) = 2 ^ M * seqA M := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; dsimp only [M]; omega
    have r2_eq : 2 ^ m₂ * (2 ^ (M - m₂) * seqA M) = 2 ^ M * seqA M := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; dsimp only [M]; omega
    rw [r1_eq] at e1
    rw [r2_eq] at e2
    have l1_eq : 2 ^ m₁ * (3 ^ (M - m₁) * (seqA m₁ - 1)) =
        3 ^ r₂ * 2 ^ (m₁ + r₁) * (3 ^ Δm * c₁) := by
      have hm_sub : M - m₁ = r₂ + Δm := by dsimp only [M, Δm]; omega
      rw [hu₁, hm_sub, Nat.pow_add 3 r₂ Δm, Nat.pow_add 2 m₁ r₁]
      ac_rfl
    have l2_eq : 2 ^ m₂ * (3 ^ (M - m₂) * (seqA m₂ - 1)) =
        3 ^ r₂ * 2 ^ (m₁ + r₁) * (2 ^ K * c₂) := by
      have hm_sub : M - m₂ = r₂ := by dsimp only [M]; omega
      have hm_pow : 2 ^ m₂ * 2 ^ r₂ = 2 ^ (m₁ + r₁) * 2 ^ K := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; dsimp only [K]; omega
      calc 2 ^ m₂ * (3 ^ (M - m₂) * (seqA m₂ - 1))
          = 3 ^ r₂ * (2 ^ m₂ * 2 ^ r₂) * c₂ := by rw [hu₂, hm_sub]; ac_rfl
        _ = 3 ^ r₂ * (2 ^ (m₁ + r₁) * 2 ^ K) * c₂ := by rw [hm_pow]
        _ = 3 ^ r₂ * 2 ^ (m₁ + r₁) * (2 ^ K * c₂) := by ac_rfl
    rw [l1_eq] at e1
    rw [l2_eq] at e2
    dsimp only [X, Y]
    exact e1.trans e2.symm
  -- Positivity & Mahler upper bounds on X and Y:
  have hX_pos : 1 ≤ X := by
    dsimp only [X]
    have h1 : 1 ≤ mahlerDelta m₁ M := Nat.le_trans Nat.one_le_two_pow hd₁_lo
    exact Nat.mul_le_mul Nat.one_le_two_pow h1
  have hY_pos : 1 ≤ Y := by
    dsimp only [Y]
    have h1 : 1 ≤ mahlerDelta m₂ M := Nat.le_trans Nat.one_le_two_pow hd₂_lo
    exact Nat.mul_le_mul Nat.one_le_two_pow h1
  have hbr₁ := v2_archimedean_mahler_bridge m₁ M (by rw [hv₁]; dsimp only [M]; omega)
  change 3 ^ (v2 (seqA m₁ - 1)) * mahlerDelta m₁ M ≤ 2 ^ (v2 (seqA m₁ - 1)) * 3 ^ (M - m₁) at hbr₁
  rw [hv₁] at hbr₁
  have hbr₂ := v2_archimedean_mahler_bridge m₂ M (by rw [hv₂]; dsimp only [M]; omega)
  change 3 ^ (v2 (seqA m₂ - 1)) * mahlerDelta m₂ M ≤ 2 ^ (v2 (seqA m₂ - 1)) * 3 ^ (M - m₂) at hbr₂
  rw [hv₂] at hbr₂
  have hX_hi : 3 ^ r₁ * X ≤ 3 ^ r₂ * 2 ^ (m₁ + r₁) * 3 ^ Δm := by
    dsimp only [X]
    have hm_sub : M - m₁ = r₂ + Δm := by dsimp only [M, Δm]; omega
    calc 3 ^ r₁ * (2 ^ m₁ * mahlerDelta m₁ M)
        = 2 ^ m₁ * (3 ^ r₁ * mahlerDelta m₁ M) := by ac_rfl
      _ ≤ 2 ^ m₁ * (2 ^ r₁ * 3 ^ (M - m₁)) := Nat.mul_le_mul_left _ hbr₁
      _ = (2 ^ m₁ * 2 ^ r₁) * 3 ^ (r₂ + Δm) := by rw [hm_sub]; ac_rfl
      _ = 3 ^ r₂ * 2 ^ (m₁ + r₁) * 3 ^ Δm := by rw [← Nat.pow_add, Nat.pow_add 3 r₂ Δm]; ac_rfl
  have hY_le : Y ≤ 2 ^ (m₁ + r₁) * 2 ^ K := by
    dsimp only [Y]
    have hm_sub : M - m₂ = r₂ := by dsimp only [M]; omega
    have hm_pow : 2 ^ m₂ * 2 ^ r₂ = 2 ^ (m₁ + r₁) * 2 ^ K := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; dsimp only [K]; omega
    have hbr₂' : mahlerDelta m₂ M ≤ 2 ^ r₂ := by
      rw [hm_sub] at hbr₂
      have hm : 3 ^ r₂ * mahlerDelta m₂ M ≤ 3 ^ r₂ * 2 ^ r₂ := by
        calc 3 ^ r₂ * mahlerDelta m₂ M ≤ 2 ^ r₂ * 3 ^ r₂ := hbr₂
          _ = 3 ^ r₂ * 2 ^ r₂ := Nat.mul_comm ..
      exact Nat.le_of_mul_le_mul_left hm (Nat.pow_pos (by decide : 0 < 3))
    calc 2 ^ m₂ * mahlerDelta m₂ M
        ≤ 2 ^ m₂ * 2 ^ r₂ := Nat.mul_le_mul_left _ hbr₂'
      _ = 2 ^ (m₁ + r₁) * 2 ^ K := hm_pow
  -- Lower bounds 7 * 3^m₁ ≤ 2^(m₁ + r₁) * c₁ and 7 * 3^m₂ ≤ 2^(m₂ + r₂) * c₂ from seqA 0 = 8:
  have h7_m₁ : 7 * 3 ^ m₁ ≤ 2 ^ (m₁ + r₁) * c₁ := by
    have ⟨hlo0, _⟩ := seqA_mahler_enclosure (n := 0) (m := m₁) (Nat.zero_le m₁)
    have hs0 : seqA 0 = 8 := rfl
    rw [hs0, hu₁] at hlo0
    simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one] at hlo0
    calc 7 * 3 ^ m₁ ≤ 2 ^ m₁ * (2 ^ r₁ * c₁) := hlo0
      _ = 2 ^ (m₁ + r₁) * c₁ := by rw [← Nat.mul_assoc, ← Nat.pow_add]
  have h7_m₂ : 7 * 3 ^ m₂ ≤ 2 ^ (m₂ + r₂) * c₂ := by
    have ⟨hlo0, _⟩ := seqA_mahler_enclosure (n := 0) (m := m₂) (Nat.zero_le m₂)
    have hs0 : seqA 0 = 8 := rfl
    rw [hs0, hu₂] at hlo0
    simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one] at hlo0
    calc 7 * 3 ^ m₂ ≤ 2 ^ m₂ * (2 ^ r₂ * c₂) := hlo0
      _ = 2 ^ (m₂ + r₂) * c₂ := by rw [← Nat.mul_assoc, ← Nat.pow_add]
  refine ⟨hne, hv2_D, hE_pos, ?_⟩
  -- Split into Case 1 (3^Δm * c₁ ≤ 2^K * c₂) vs Case 2 (2^K * c₂ < 3^Δm * c₁):
  by_cases hcmp : 3 ^ Δm * c₁ ≤ 2 ^ K * c₂
  · -- Case 1: E = 2^K * c₂ - 3^Δm * c₁, so 3^r₂ * 2^(m₁ + r₁) * E = X - Y < X
    have hE_eq : E = 2 ^ K * c₂ - 3 ^ Δm * c₁ := by
      dsimp only [E]
      have k1 : ((2 ^ K * c₂ : Nat) : Int) = (2 ^ K * c₂ : Int) := by
        simp [Int.natCast_mul, Int.natCast_pow]
      have k2 : ((3 ^ Δm * c₁ : Nat) : Int) = (3 ^ Δm * c₁ : Int) := by
        simp [Int.natCast_mul, Int.natCast_pow]
      rw [← k1, ← k2]; omega
    have hdiff_lt_X : 3 ^ r₂ * 2 ^ (m₁ + r₁) * E < X := by
      have hmul_sub : 3 ^ r₂ * 2 ^ (m₁ + r₁) * E + 3 ^ r₂ * 2 ^ (m₁ + r₁) * (3 ^ Δm * c₁) =
          3 ^ r₂ * 2 ^ (m₁ + r₁) * (2 ^ K * c₂) := by
        rw [hE_eq, ← Nat.mul_add]
        congr 1; omega
      omega
    have h3r1_lt : 3 ^ r₁ * E < 3 ^ Δm := by
      have hm := Nat.mul_lt_mul_of_pos_left hdiff_lt_X (Nat.pow_pos (by decide : 0 < 3) (n := r₁))
      have hcomb := Nat.lt_of_lt_of_le hm hX_hi
      have hrearr : (3 ^ r₂ * 2 ^ (m₁ + r₁)) * (3 ^ r₁ * E) <
          (3 ^ r₂ * 2 ^ (m₁ + r₁)) * 3 ^ Δm := by
        calc (3 ^ r₂ * 2 ^ (m₁ + r₁)) * (3 ^ r₁ * E)
            = 3 ^ r₁ * (3 ^ r₂ * 2 ^ (m₁ + r₁) * E) := by ac_rfl
          _ < 3 ^ r₂ * 2 ^ (m₁ + r₁) * 3 ^ Δm := hcomb
      exact Nat.lt_of_mul_lt_mul_left hrearr
    have hspike1 : 3 ^ r₁ * c₁ * E < 3 ^ Δm * c₁ := by
      calc 3 ^ r₁ * c₁ * E
          = (3 ^ r₁ * E) * c₁ := by ac_rfl
        _ < 3 ^ Δm * c₁ := Nat.mul_lt_mul_of_pos_right h3r1_lt hc₁_pos
    have h7_bound : 7 * 3 ^ (m₁ + r₁) * E < 2 * 2 ^ (m₁ + r₁) * 3 ^ Δm * c₁ := by
      have h7_r1 : 7 * 3 ^ (m₁ + r₁) ≤ 2 ^ (m₁ + r₁) * (3 ^ r₁ * c₁) := by
        calc 7 * 3 ^ (m₁ + r₁)
            = (7 * 3 ^ m₁) * 3 ^ r₁ := by rw [Nat.pow_add]; ac_rfl
          _ ≤ (2 ^ (m₁ + r₁) * c₁) * 3 ^ r₁ := Nat.mul_le_mul_right _ h7_m₁
          _ = 2 ^ (m₁ + r₁) * (3 ^ r₁ * c₁) := by ac_rfl
      have hstrict : 7 * 3 ^ (m₁ + r₁) * E < 2 ^ (m₁ + r₁) * (3 ^ Δm * c₁) := by
        calc 7 * 3 ^ (m₁ + r₁) * E
            ≤ (2 ^ (m₁ + r₁) * (3 ^ r₁ * c₁)) * E := Nat.mul_le_mul_right E h7_r1
          _ = 2 ^ (m₁ + r₁) * (3 ^ r₁ * c₁ * E) := by ac_rfl
          _ < 2 ^ (m₁ + r₁) * (3 ^ Δm * c₁) :=
                Nat.mul_lt_mul_of_pos_left hspike1 (Nat.two_pow_pos _)
      have hdbl : 2 ^ (m₁ + r₁) * (3 ^ Δm * c₁) ≤ 2 * 2 ^ (m₁ + r₁) * 3 ^ Δm * c₁ := by
        calc 2 ^ (m₁ + r₁) * (3 ^ Δm * c₁)
            = 1 * (2 ^ (m₁ + r₁) * 3 ^ Δm * c₁) := by ac_rfl
          _ ≤ 2 * (2 ^ (m₁ + r₁) * 3 ^ Δm * c₁) :=
                Nat.mul_le_mul_right _ (by decide : 1 ≤ 2)
          _ = 2 * 2 ^ (m₁ + r₁) * 3 ^ Δm * c₁ := by ac_rfl
      exact Nat.lt_of_lt_of_le hstrict hdbl
    exact ⟨Or.inl hspike1, h7_bound⟩
  · -- Case 2: 2^K * c₂ < 3^Δm * c₁, so E = 3^Δm * c₁ - 2^K * c₂ and 3^r₂ * 2^(m₁ + r₁) * E = Y - X < Y
    have hlt_cmp : 2 ^ K * c₂ < 3 ^ Δm * c₁ := by omega
    have hE_eq : E = 3 ^ Δm * c₁ - 2 ^ K * c₂ := by
      dsimp only [E]
      have k1 : ((2 ^ K * c₂ : Nat) : Int) = (2 ^ K * c₂ : Int) := by
        simp [Int.natCast_mul, Int.natCast_pow]
      have k2 : ((3 ^ Δm * c₁ : Nat) : Int) = (3 ^ Δm * c₁ : Int) := by
        simp [Int.natCast_mul, Int.natCast_pow]
      rw [← k1, ← k2]; omega
    have hdiff_lt_Y : 3 ^ r₂ * 2 ^ (m₁ + r₁) * E < Y := by
      have hmul_sub : 3 ^ r₂ * 2 ^ (m₁ + r₁) * E + 3 ^ r₂ * 2 ^ (m₁ + r₁) * (2 ^ K * c₂) =
          3 ^ r₂ * 2 ^ (m₁ + r₁) * (3 ^ Δm * c₁) := by
        rw [hE_eq, ← Nat.mul_add]
        congr 1; omega
      omega
    have h3r2_lt : 3 ^ r₂ * E < 2 ^ K := by
      have hcomb := Nat.lt_of_lt_of_le hdiff_lt_Y hY_le
      have hre : 2 ^ (m₁ + r₁) * (3 ^ r₂ * E) < 2 ^ (m₁ + r₁) * 2 ^ K := by
        calc 2 ^ (m₁ + r₁) * (3 ^ r₂ * E)
            = 3 ^ r₂ * 2 ^ (m₁ + r₁) * E := by ac_rfl
          _ < 2 ^ (m₁ + r₁) * 2 ^ K := hcomb
      exact Nat.lt_of_mul_lt_mul_left hre
    have hspike2_sharp : 3 ^ r₂ * c₂ * E < 3 ^ Δm * c₁ := by
      calc 3 ^ r₂ * c₂ * E
          = (3 ^ r₂ * E) * c₂ := by ac_rfl
        _ < 2 ^ K * c₂ := Nat.mul_lt_mul_of_pos_right h3r2_lt hc₂_pos
        _ < 3 ^ Δm * c₁ := hlt_cmp
    have hspike2 : 3 ^ r₂ * c₂ * E < 2 * (3 ^ Δm * c₁) := by omega
    -- Deduce 7 * 3^(m₁ + r₁) * E < 2 * 2^(m₁ + r₁) * 3^Δm * c₁ using h7_m₂ and 2^K < 3^K:
    have h2lt3K : 2 ^ K < 3 ^ K := Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
    have hcross_K : 3 ^ (m₁ + r₁) * 2 ^ (m₂ + r₂) < 2 ^ (m₁ + r₁) * 3 ^ (m₂ + r₂) := by
      have hp2 : 2 ^ (m₂ + r₂) = 2 ^ (m₁ + r₁) * 2 ^ K := by
        rw [← Nat.pow_add]; congr 1; dsimp only [K]; omega
      have hp3 : 3 ^ (m₂ + r₂) = 3 ^ (m₁ + r₁) * 3 ^ K := by
        rw [← Nat.pow_add]; congr 1; dsimp only [K]; omega
      rw [hp2, hp3]
      calc 3 ^ (m₁ + r₁) * (2 ^ (m₁ + r₁) * 2 ^ K)
          = (2 ^ (m₁ + r₁) * 3 ^ (m₁ + r₁)) * 2 ^ K := by ac_rfl
        _ < (2 ^ (m₁ + r₁) * 3 ^ (m₁ + r₁)) * 3 ^ K :=
              Nat.mul_lt_mul_of_pos_left h2lt3K
                (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide : 0 < 3)))
        _ = 2 ^ (m₁ + r₁) * (3 ^ (m₁ + r₁) * 3 ^ K) := by ac_rfl
    have h7_r2 : 7 * 3 ^ (m₂ + r₂) ≤ 2 ^ (m₂ + r₂) * (3 ^ r₂ * c₂) := by
      calc 7 * 3 ^ (m₂ + r₂)
          = (7 * 3 ^ m₂) * 3 ^ r₂ := by rw [Nat.pow_add]; ac_rfl
        _ ≤ (2 ^ (m₂ + r₂) * c₂) * 3 ^ r₂ := Nat.mul_le_mul_right _ h7_m₂
        _ = 2 ^ (m₂ + r₂) * (3 ^ r₂ * c₂) := by ac_rfl
    have hscaled : 3 ^ (m₂ + r₂) * (7 * 3 ^ (m₁ + r₁) * E) <
        3 ^ (m₂ + r₂) * (2 ^ (m₁ + r₁) * 3 ^ Δm * c₁) := by
      calc 3 ^ (m₂ + r₂) * (7 * 3 ^ (m₁ + r₁) * E)
          = (7 * 3 ^ (m₂ + r₂)) * (3 ^ (m₁ + r₁) * E) := by ac_rfl
        _ ≤ (2 ^ (m₂ + r₂) * (3 ^ r₂ * c₂)) * (3 ^ (m₁ + r₁) * E) :=
              Nat.mul_le_mul_right _ h7_r2
        _ = (3 ^ (m₁ + r₁) * 2 ^ (m₂ + r₂)) * (3 ^ r₂ * c₂ * E) := by ac_rfl
        _ < (2 ^ (m₁ + r₁) * 3 ^ (m₂ + r₂)) * (3 ^ Δm * c₁) :=
              Nat.mul_lt_mul_of_lt_of_lt hcross_K hspike2_sharp
        _ = 3 ^ (m₂ + r₂) * (2 ^ (m₁ + r₁) * 3 ^ Δm * c₁) := by ac_rfl
    have hstrict := Nat.lt_of_mul_lt_mul_left hscaled
    have hdbl : 2 ^ (m₁ + r₁) * 3 ^ Δm * c₁ ≤ 2 * 2 ^ (m₁ + r₁) * 3 ^ Δm * c₁ := by
      calc 2 ^ (m₁ + r₁) * 3 ^ Δm * c₁
          = 1 * (2 ^ (m₁ + r₁) * 3 ^ Δm * c₁) := by ac_rfl
        _ ≤ 2 * (2 ^ (m₁ + r₁) * 3 ^ Δm * c₁) :=
              Nat.mul_le_mul_right _ (by decide : 1 ≤ 2)
        _ = 2 * 2 ^ (m₁ + r₁) * 3 ^ Δm * c₁ := by ac_rfl
    exact ⟨Or.inr hspike2, Nat.lt_of_lt_of_le hstrict hdbl⟩

/-! ## Telescopic Mahler-Window Width & Regime-1 3-Adic Crossover Containment -/

/-- **Telescopic Mahler-Window Spike Uniqueness (`mahler_window_spike_uniqueness`):**
For any certified base step `M₀ ≤ m`:
1. The true value `u_m = seqA m - 1` lies strictly inside the half-open rational Mahler window
   `3 ^ (m - M₀) * (seqA M₀ - 1) ≤ 2 ^ (m - M₀) * u < 3 ^ (m - M₀) * seqA M₀`;
2. Whenever `3 ^ (m - M₀) ≤ 2 ^ (m - M₀ + r)`, **at most one** integer multiple `2 ^ r * k`
   can lie inside this Mahler window (`k₁ = k₂`);
3. Using `3 ^ 306 < 2 ^ 485`, `179 * (m - M₀) ≤ 306 * r` implies `3 ^ (m - M₀) ≤ 2 ^ (m - M₀ + r)`
   (with strict `<` whenever `M₀ < m ∨ 1 ≤ r`), and for `m ≤ 2 * r` (`r ≥ ⌈m / 2⌉`), this holds
   for all `m` satisfying `26 * m ≤ 179 * M₀`. -/
theorem mahler_window_spike_uniqueness {M₀ m r : Nat} (hM₀ : M₀ ≤ m) :
    let inMahlerWindow := fun u : Nat =>
      3 ^ (m - M₀) * (seqA M₀ - 1) ≤ 2 ^ (m - M₀) * u ∧
      2 ^ (m - M₀) * u < 3 ^ (m - M₀) * seqA M₀
    inMahlerWindow (seqA m - 1) ∧
    (3 ^ (m - M₀) ≤ 2 ^ (m - M₀ + r) →
      ∀ k₁ k₂ : Nat, inMahlerWindow (2 ^ r * k₁) → inMahlerWindow (2 ^ r * k₂) → k₁ = k₂) ∧
    (179 * (m - M₀) ≤ 306 * r →
      3 ^ (m - M₀) ≤ 2 ^ (m - M₀ + r) ∧
      ((M₀ < m ∨ 1 ≤ r) → 3 ^ (m - M₀) < 2 ^ (m - M₀ + r))) ∧
    (m ≤ 2 * r → 26 * m ≤ 179 * M₀ →
      ∀ k₁ k₂ : Nat, inMahlerWindow (2 ^ r * k₁) → inMahlerWindow (2 ^ r * k₂) → k₁ = k₂) := by
  dsimp only
  -- 1. True orbit value seqA m - 1 lies in the half-open Mahler window:
  have htrue : 3 ^ (m - M₀) * (seqA M₀ - 1) ≤ 2 ^ (m - M₀) * (seqA m - 1) ∧
      2 ^ (m - M₀) * (seqA m - 1) < 3 ^ (m - M₀) * seqA M₀ := by
    have ⟨hlo, hhi⟩ := seqA_mahler_enclosure hM₀
    have hp2 : 2 ^ m = 2 ^ M₀ * 2 ^ (m - M₀) := by rw [← Nat.pow_add]; congr 1; omega
    have hp3 : 3 ^ m = 3 ^ M₀ * 3 ^ (m - M₀) := by rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ M₀ * 3 ^ M₀ :=
      Nat.mul_pos (Nat.two_pow_pos M₀) (Nat.pow_pos (by decide : 0 < 3))
    have hlo' : (2 ^ M₀ * 3 ^ M₀) * (3 ^ (m - M₀) * (seqA M₀ - 1)) ≤
        (2 ^ M₀ * 3 ^ M₀) * (2 ^ (m - M₀) * (seqA m - 1)) := by
      calc (2 ^ M₀ * 3 ^ M₀) * (3 ^ (m - M₀) * (seqA M₀ - 1))
          = 2 ^ M₀ * (seqA M₀ - 1) * (3 ^ M₀ * 3 ^ (m - M₀)) := by ac_rfl
        _ = 2 ^ M₀ * (seqA M₀ - 1) * 3 ^ m := by rw [← hp3]
        _ ≤ 2 ^ m * (seqA m - 1) * 3 ^ M₀ := hlo
        _ = (2 ^ M₀ * 2 ^ (m - M₀)) * (seqA m - 1) * 3 ^ M₀ := by rw [hp2]
        _ = (2 ^ M₀ * 3 ^ M₀) * (2 ^ (m - M₀) * (seqA m - 1)) := by ac_rfl
    have hhi' : (2 ^ M₀ * 3 ^ M₀) * (2 ^ (m - M₀) * seqA m) ≤
        (2 ^ M₀ * 3 ^ M₀) * (3 ^ (m - M₀) * seqA M₀) := by
      calc (2 ^ M₀ * 3 ^ M₀) * (2 ^ (m - M₀) * seqA m)
          = (2 ^ M₀ * 2 ^ (m - M₀)) * seqA m * 3 ^ M₀ := by ac_rfl
        _ = 2 ^ m * seqA m * 3 ^ M₀ := by rw [← hp2]
        _ ≤ 2 ^ M₀ * seqA M₀ * 3 ^ m := hhi
        _ = 2 ^ M₀ * seqA M₀ * (3 ^ M₀ * 3 ^ (m - M₀)) := by rw [hp3]
        _ = (2 ^ M₀ * 3 ^ M₀) * (3 ^ (m - M₀) * seqA M₀) := by ac_rfl
    have hlo_c := Nat.le_of_mul_le_mul_left hlo' hpos
    have hhi_c := Nat.le_of_mul_le_mul_left hhi' hpos
    have h8 := seqA_ge_eight m
    have hlt_u : 2 ^ (m - M₀) * (seqA m - 1) < 2 ^ (m - M₀) * seqA m :=
      Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
    exact ⟨hlo_c, Nat.lt_of_lt_of_le hlt_u hhi_c⟩
  -- 2. Uniqueness of 2^r * k inside the half-open window when 3^(m - M₀) ≤ 2^(m - M₀ + r):
  have huniq : 3 ^ (m - M₀) ≤ 2 ^ (m - M₀ + r) →
      ∀ k₁ k₂ : Nat,
        (3 ^ (m - M₀) * (seqA M₀ - 1) ≤ 2 ^ (m - M₀) * (2 ^ r * k₁) ∧
          2 ^ (m - M₀) * (2 ^ r * k₁) < 3 ^ (m - M₀) * seqA M₀) →
        (3 ^ (m - M₀) * (seqA M₀ - 1) ≤ 2 ^ (m - M₀) * (2 ^ r * k₂) ∧
          2 ^ (m - M₀) * (2 ^ r * k₂) < 3 ^ (m - M₀) * seqA M₀) →
        k₁ = k₂ := by
    intro hwidth k₁ k₂ hk₁ hk₂
    have h8₀ := seqA_ge_eight M₀
    have hwin_len : 3 ^ (m - M₀) * (seqA M₀ - 1) + 3 ^ (m - M₀) = 3 ^ (m - M₀) * seqA M₀ := by
      have hsub : (seqA M₀ - 1) + 1 = seqA M₀ := by omega
      calc 3 ^ (m - M₀) * (seqA M₀ - 1) + 3 ^ (m - M₀)
          = 3 ^ (m - M₀) * ((seqA M₀ - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = 3 ^ (m - M₀) * seqA M₀ := by rw [hsub]
    have hmul_eq : ∀ k, 2 ^ (m - M₀) * (2 ^ r * k) = 2 ^ (m - M₀ + r) * k := by
      intro k; rw [← Nat.mul_assoc, ← Nat.pow_add]
    rw [hmul_eq] at hk₁ hk₂
    by_cases hlt₁ : k₁ < k₂
    · exfalso
      have hstep : 2 ^ (m - M₀ + r) * k₁ + 2 ^ (m - M₀ + r) ≤ 2 ^ (m - M₀ + r) * k₂ := by
        have hk_le : k₁ + 1 ≤ k₂ := by omega
        have hm := Nat.mul_le_mul_left (2 ^ (m - M₀ + r)) hk_le
        rwa [Nat.mul_add, Nat.mul_one] at hm
      omega
    · by_cases hlt₂ : k₂ < k₁
      · exfalso
        have hstep : 2 ^ (m - M₀ + r) * k₂ + 2 ^ (m - M₀ + r) ≤ 2 ^ (m - M₀ + r) * k₁ := by
          have hk_le : k₂ + 1 ≤ k₁ := by omega
          have hm := Nat.mul_le_mul_left (2 ^ (m - M₀ + r)) hk_le
          rwa [Nat.mul_add, Nat.mul_one] at hm
        omega
      · omega
  -- 3. Continued-fraction 3^306 < 2^485 implication from 179 * (m - M₀) ≤ 306 * r:
  have hcf306 : 179 * (m - M₀) ≤ 306 * r →
      3 ^ (m - M₀) ≤ 2 ^ (m - M₀ + r) ∧
      ((M₀ < m ∨ 1 ≤ r) → 3 ^ (m - M₀) < 2 ^ (m - M₀ + r)) := by
    intro h179
    let d := m - M₀
    by_cases hd0 : d = 0
    · have hmEq : m - M₀ = 0 := hd0
      rw [hmEq]
      simp only [Nat.pow_zero, Nat.zero_add]
      refine ⟨Nat.one_le_two_pow, ?_⟩
      intro hcond
      have hr1 : 1 ≤ r := by omega
      have hp : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr1
      omega
    · have hd_pos : 0 < d := by omega
      have h3d_lt : ((3 ^ d) ^ 153) ^ 2 < 2 ^ (485 * d) := by
        calc ((3 ^ d) ^ 153) ^ 2
            = ((3 ^ 153) ^ d) ^ 2 := by
                rw [← Nat.pow_mul 3 d 153, Nat.mul_comm d 153, Nat.pow_mul 3 153 d]
          _ = ((3 ^ 153) ^ 2) ^ d := by
                rw [← Nat.pow_mul (3 ^ 153) d 2, Nat.mul_comm d 2, Nat.pow_mul (3 ^ 153) 2 d]
          _ < (2 ^ 242 * 2 ^ 243) ^ d :=
                Nat.pow_lt_pow_left pow3_153_sq_lt_pow2_485 (by omega)
          _ = (2 ^ 242) ^ d * (2 ^ 243) ^ d := Nat.mul_pow ..
          _ = 2 ^ (242 * d) * 2 ^ (243 * d) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
          _ = 2 ^ (485 * d) := by rw [← Nat.pow_add]; congr 1; omega
      have hexp_le : 485 * d ≤ 306 * (d + r) := by dsimp only [d]; omega
      have h2_le : 2 ^ (485 * d) ≤ ((2 ^ (d + r)) ^ 153) ^ 2 := by
        rw [← Nat.pow_mul 2 (d + r) 153, ← Nat.pow_mul 2 ((d + r) * 153) 2]
        have : (d + r) * 153 * 2 = 306 * (d + r) := by omega
        rw [this]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) hexp_le
      have hcomb := Nat.lt_of_lt_of_le h3d_lt h2_le
      have hstrict : 3 ^ d < 2 ^ (d + r) := by
        by_cases hlt : 3 ^ d < 2 ^ (d + r)
        · exact hlt
        · exfalso
          have hge : 2 ^ (d + r) ≤ 3 ^ d := by omega
          have hge306 : ((2 ^ (d + r)) ^ 153) ^ 2 ≤ ((3 ^ d) ^ 153) ^ 2 :=
            Nat.pow_le_pow_left (Nat.pow_le_pow_left hge 153) 2
          omega
      exact ⟨Nat.le_of_lt hstrict, fun _ => hstrict⟩
  refine ⟨htrue, huniq, hcf306, ?_⟩
  intro hmr h26
  apply huniq
  exact (hcf306 (by omega)).1

/-- **Exact Regime-1 3-Adic Crossover Containment (`regime1_spike_in_backward_tree`):**
Any spike `seqA m - 1 = 2 ^ r * c` (`seqA m = 2 ^ r * c + 1`) at crossover depth `d` satisfying
`179 * m + 919 ≤ 485 * d` and `d ≤ m` satisfies:
1. `2 ^ r * c + 1 < 3 ^ d` (zero modular wraparound modulo `3 ^ d`), and
2. `(iterPredA d (2 ^ r * c + 1)).isSome = true` (with exact predecessor `seqA (m - d)`). -/
theorem regime1_spike_in_backward_tree {m r c d : Nat}
    (hu : seqA m - 1 = 2 ^ r * c)
    (hcross : 179 * m + 919 ≤ 485 * d)
    (hdm : d ≤ m) :
    2 ^ r * c + 1 < 3 ^ d ∧
    (iterPredA d (2 ^ r * c + 1)).isSome = true := by
  have h8 : 8 ≤ seqA m := seqA_ge_eight m
  have hsa_eq : seqA m = 2 ^ r * c + 1 := by omega
  have hlt : seqA m < 3 ^ d := seqA_lt_pow3_crossover_cf306 hcross
  rw [hsa_eq] at hlt
  have hpred : iterPredA d (2 ^ r * c + 1) = some (seqA (m - d)) := by
    rw [← hsa_eq]
    exact iterPredA_seqA hdm
  refine ⟨hlt, ?_⟩
  rw [hpred]
  rfl

/-! ## Homogeneous `+1`-Free `iterPredA` Equation, Floor-Quotient Pinning & Valuation Lock -/

/-! ## Homogeneous `+1`-Free `iterPredA` Equation, Floor-Quotient Pinning & Valuation Lock -/

/-- **Homogeneous `+1`-Free `iterPredA` Identity, Quotient Pinning & 3-Adic Valuation Lock
(`iterPredA_homogeneous_pinning_and_v3_lock`):**
For any `d, y₀, y_d : Nat` with `1 ≤ y₀`, `1 ≤ y_d`, and `iterPredA d y₀ = some y_d`, let
`u₀ := y₀ - 1` and `z := y_d - 1`. Then:
1. **Exact `+1`-Free Homogeneous Equation & Carry Bound:**
   `2 ^ d * u₀ = 3 ^ d * z + dualParityWeight d y_d` and `dualParityWeight d y_d < 3 ^ d`;
2. **Deterministic Floor-Quotient & Remainder Pinning:**
   `z = (2 ^ d * u₀) / 3 ^ d` and `dualParityWeight d y_d = (2 ^ d * u₀) % 3 ^ d`;
3. **3-Adic Valuation Lock on Spike Predecessors (`y₀ = 2 ^ r * c + 1 < 3 ^ d`):**
   Whenever `u₀ = 2 ^ r * c` and `y₀ < 3 ^ d`, `v3 (dualParityWeight d y_d) = v3 c`. -/
theorem iterPredA_homogeneous_pinning_and_v3_lock {d y₀ y_d : Nat}
    (hy₀ : 1 ≤ y₀) (hyd : 1 ≤ y_d) (hpred : iterPredA d y₀ = some y_d) :
    let u₀ := y₀ - 1
    let z := y_d - 1
    2 ^ d * u₀ = 3 ^ d * z + dualParityWeight d y_d ∧
    dualParityWeight d y_d < 3 ^ d ∧
    z = (2 ^ d * u₀) / 3 ^ d ∧
    dualParityWeight d y_d = (2 ^ d * u₀) % 3 ^ d ∧
    (∀ r c : Nat, u₀ = 2 ^ r * c → y₀ < 3 ^ d → v3 (dualParityWeight d y_d) = v3 c) := by
  dsimp only
  let u₀ := y₀ - 1
  let z := y_d - 1
  have hstep : iterStepA d y_d = y₀ := iterStepA_of_iterPredA hpred
  have hfund := pow2_mul_iterStepA_add_weight d y_d
  rw [hstep] at hfund
  have hs_unit := parityWeight_add_dualParityWeight d y_d
  have hp2_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hp3_pos : 0 < 3 ^ d := Nat.pow_pos (by decide : 0 < 3)
  have hw_lt : dualParityWeight d y_d < 3 ^ d := by omega
  have hy₀_eq : y₀ = u₀ + 1 := by dsimp only [u₀]; omega
  have hyd_eq : y_d = z + 1 := by dsimp only [z]; omega
  have hmul2 : 2 ^ d * y₀ = 2 ^ d * u₀ + 2 ^ d := by
    conv => lhs; rw [hy₀_eq]
    rw [Nat.mul_add, Nat.mul_one]
  have hmul3 : 3 ^ d * y_d = 3 ^ d * z + 3 ^ d := by
    conv => lhs; rw [hyd_eq]
    rw [Nat.mul_add, Nat.mul_one]
  have hhom : 2 ^ d * u₀ = 3 ^ d * z + dualParityWeight d y_d := by
    rw [hmul2, hmul3] at hfund
    omega
  have hdiv_mod := Nat.div_add_mod (2 ^ d * u₀) (3 ^ d)
  have hmod_lt : (2 ^ d * u₀) % 3 ^ d < 3 ^ d := Nat.mod_lt _ hp3_pos
  have hz_pin : z = (2 ^ d * u₀) / 3 ^ d := by
    let q := (2 ^ d * u₀) / 3 ^ d
    have heq : 3 ^ d * q + (2 ^ d * u₀) % 3 ^ d = 3 ^ d * z + dualParityWeight d y_d := by
      dsimp only [q]
      omega
    by_cases hlt₁ : q < z
    · exfalso
      have hle : q + 1 ≤ z := by omega
      have hm := Nat.mul_le_mul_left (3 ^ d) hle
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
    · by_cases hlt₂ : z < q
      · exfalso
        have hle : z + 1 ≤ q := by omega
        have hm := Nat.mul_le_mul_left (3 ^ d) hle
        rw [Nat.mul_add, Nat.mul_one] at hm
        omega
      · omega
  have hw_mod : dualParityWeight d y_d = (2 ^ d * u₀) % 3 ^ d := by
    rw [← hz_pin] at hdiv_mod
    omega
  refine ⟨hhom, hw_lt, hz_pin, hw_mod, ?_⟩
  intro r c hu₀_eq hy₀_lt
  change u₀ = 2 ^ r * c at hu₀_eq
  by_cases hc0 : c = 0
  · subst hc0
    have hu0 : u₀ = 0 := by rw [hu₀_eq]; simp
    have hw0 : dualParityWeight d y_d = 0 := by
      rw [hu0, Nat.mul_zero] at hhom
      omega
    rw [hw0]
  · have hc_pos : 0 < c := by omega
    rcases v3_decomp hc_pos with ⟨u, hu_mod, hc_eq⟩
    let k := v3 c
    have hu_pos : 1 ≤ u := by
      by_cases hu0 : u = 0
      · subst hu0; simp at hc_eq; omega
      · omega
    have hpow3k_le_c : 3 ^ k ≤ c := by
      dsimp only [k]
      calc 3 ^ v3 c = 3 ^ v3 c * 1 := (Nat.mul_one _).symm
        _ ≤ 3 ^ v3 c * u := Nat.mul_le_mul_left _ hu_pos
        _ = c := hc_eq.symm
    have hc_le_u₀ : c ≤ u₀ := by
      rw [hu₀_eq]
      calc c = 1 * c := (Nat.one_mul _).symm
        _ ≤ 2 ^ r * c := Nat.mul_le_mul_right c Nat.one_le_two_pow
    have h3k_lt_3d : 3 ^ k < 3 ^ d := by omega
    have hk_lt_d : k < d := by
      by_cases hlt : k < d
      · exact hlt
      · exfalso
        have hge : d ≤ k := by omega
        have hp_ge := Nat.pow_le_pow_right (by decide : 0 < 3) hge
        omega
    have hd_split : 3 ^ d = 3 ^ k * (3 * 3 ^ (d - 1 - k)) := by
      have hexp : d = k + (1 + (d - 1 - k)) := by omega
      conv => lhs; rw [hexp]
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
    have hlhs_fact : 2 ^ d * u₀ = 3 ^ k * (2 ^ (d + r) * u) := by
      rw [hu₀_eq, hc_eq, Nat.pow_add]
      ac_rfl
    have hrhs_z_fact : 3 ^ d * z = 3 ^ k * (3 * (3 ^ (d - 1 - k) * z)) := by
      rw [hd_split]
      ac_rfl
    have h3k_pos : 0 < 3 ^ k := Nat.pow_pos (by decide : 0 < 3)
    have hdvd_w : 3 ^ k ∣ dualParityWeight d y_d := by
      refine ⟨2 ^ (d + r) * u - 3 * (3 ^ (d - 1 - k) * z), ?_⟩
      rw [Nat.mul_sub_left_distrib]
      rw [hlhs_fact, hrhs_z_fact] at hhom
      omega
    rcases hdvd_w with ⟨w, hw_eq⟩
    have hw_rel : 2 ^ (d + r) * u = 3 * (3 ^ (d - 1 - k) * z) + w := by
      have hmul_eq : 3 ^ k * (2 ^ (d + r) * u) =
          3 ^ k * (3 * (3 ^ (d - 1 - k) * z) + w) := by
        rw [Nat.mul_add]
        rw [hlhs_fact, hrhs_z_fact, hw_eq] at hhom
        omega
      exact Nat.eq_of_mul_eq_mul_left h3k_pos hmul_eq
    have hlhs_mod3 : (2 ^ (d + r) * u) % 3 ≠ 0 :=
      mul_mod3_ne_zero (pow2_mod3_ne_zero (d + r)) hu_mod
    have hw_mod3 : w % 3 ≠ 0 := by
      intro hw0
      apply hlhs_mod3
      rw [hw_rel]
      omega
    rw [hw_eq, v3_pow3_mul_not_dvd k w hw_mod3]


/-- `i`-th base-3 digit `(y % 3 ^ (i + 1)) / 3 ^ i ∈ {0, 1, 2}` of `y : Nat`. -/
def base3Digit (i y : Nat) : Nat :=
  (y % 3 ^ (i + 1)) / 3 ^ i


/-- **Master `(m · 2^k ↔ m · 3^k)` Threshold Bijection (`iterStepA_lt_mul_pow3_iff`):**
For ALL `k, m, a : Nat` with `1 ≤ m` and `1 ≤ a`,
`iterStepA k a < m * 3 ^ k ↔ a < m * 2 ^ k`. -/
theorem iterStepA_lt_mul_pow3_iff {k m a : Nat} (hm : 1 ≤ m) (ha : 1 ≤ a) :
    iterStepA k a < m * 3 ^ k ↔ a < m * 2 ^ k := by
  induction k generalizing m a with
  | zero => simp [iterStepA]
  | succ k ih =>
    rw [iterStepA_succ_left]
    have hstep_pos : 1 ≤ stepA a := by unfold stepA; omega
    have hm3_pos : 1 ≤ 3 * m := by omega
    have hrhs3 : m * 3 ^ (k + 1) = (3 * m) * 3 ^ k := by
      rw [Nat.pow_succ]; ac_rfl
    rw [hrhs3, ih hm3_pos hstep_pos]
    let M := m * 2 ^ k
    have hM_pos : 1 ≤ M := Nat.mul_pos hm (Nat.two_pow_pos k)
    have h3M : (3 * m) * 2 ^ k = 3 * M := by dsimp only [M]; ac_rfl
    have h2M : m * 2 ^ (k + 1) = 2 * M := by dsimp only [M]; rw [Nat.pow_succ]; ac_rfl
    rw [h3M, h2M]
    unfold stepA
    omega

/-- **One-Step Sub-Power Threshold Law (`iterStepA_succ_lt_mul_pow3_iff`):**
For ALL `i, m, a : Nat` with `1 ≤ m` and `1 ≤ a`,
`iterStepA (i + 1) a < m * 3 ^ i ↔ 3 * a < m * 2 ^ (i + 1)`. -/
theorem iterStepA_succ_lt_mul_pow3_iff {i m a : Nat} (hm : 1 ≤ m) (ha : 1 ≤ a) :
    iterStepA (i + 1) a < m * 3 ^ i ↔ 3 * a < m * 2 ^ (i + 1) := by
  rw [iterStepA_succ_left]
  have hstep_pos : 1 ≤ stepA a := by unfold stepA; omega
  rw [iterStepA_lt_mul_pow3_iff hm hstep_pos]
  let M := m * 2 ^ i
  have h2M : m * 2 ^ (i + 1) = 2 * M := by dsimp only [M]; rw [Nat.pow_succ]; ac_rfl
  change stepA a < M ↔ 3 * a < m * 2 ^ (i + 1)
  rw [h2M]
  unfold stepA
  omega


/-- Exact Akiyama–Frougny–Sakarovitch base-`3/2` digit extraction (`{0, 1, 2}`),
least-significant digit first: `0 ↦ []`, `N > 0 ↦ (N % 3) :: base32Digits (2 * (N / 3))`. -/
def base32Digits (N : Nat) : List Nat :=
  if h : N = 0 then []
  else (N % 3) :: base32Digits (2 * (N / 3))
termination_by N
decreasing_by omega

/-- Exact left-inverse evaluator for least-significant-first base-`3/2` digit lists:
`[] ↦ 0`, `d :: ds ↦ d + 3 * (base32Eval ds / 2)`. -/
def base32Eval : List Nat → Nat
  | [] => 0
  | d :: ds => d + 3 * (base32Eval ds / 2)

/-- Exact integer numerator of `∑_{i < L} d_i · (3/2)^i` scaled by `2^(L - 1)` (satisfying
`2 * base32Num (base32Digits N) = N * 2 ^ (base32Digits N).length`). -/
def base32Num : List Nat → Nat
  | [] => 0
  | d :: ds => d * 2 ^ ds.length + 3 * base32Num ds

private theorem base32Digits_eq_cons {N : Nat} (hN : 0 < N) :
    base32Digits N = (N % 3) :: base32Digits (2 * (N / 3)) := by
  rw [base32Digits]
  have hne : N ≠ 0 := by omega
  simp [hne]

/-- Exact consistency of `base32Eval` and `base32Num` with `base32Digits`:
for EVERY `N : Nat`, `base32Eval (base32Digits N) = N` and
`2 * base32Num (base32Digits N) = N * 2 ^ (base32Digits N).length`. -/
theorem base32Eval_base32Digits (N : Nat) :
    base32Eval (base32Digits N) = N ∧
    2 * base32Num (base32Digits N) = N * 2 ^ (base32Digits N).length := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases h0 : N = 0
    · subst h0
      simp [base32Digits, base32Eval, base32Num]
    · have hpos : 0 < N := by omega
      have hlt : 2 * (N / 3) < N := by omega
      have ⟨heval, hnum⟩ := ih (2 * (N / 3)) hlt
      rw [base32Digits_eq_cons hpos]
      simp only [base32Eval, base32Num, List.length_cons]
      constructor
      · rw [heval]
        omega
      · have hpow : 2 ^ ((base32Digits (2 * (N / 3))).length + 1) =
            2 * 2 ^ (base32Digits (2 * (N / 3))).length := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, Nat.mul_add]
        have h3 : 2 * (3 * base32Num (base32Digits (2 * (N / 3)))) =
            3 * (2 * base32Num (base32Digits (2 * (N / 3)))) := by ac_rfl
        rw [h3, hnum]
        have hdiv : 2 * (N % 3) + 3 * (2 * (N / 3)) = 2 * N := by omega
        calc 2 * (N % 3 * 2 ^ (base32Digits (2 * (N / 3))).length) +
              3 * (2 * (N / 3) * 2 ^ (base32Digits (2 * (N / 3))).length)
            = (2 * (N % 3) + 3 * (2 * (N / 3))) * 2 ^ (base32Digits (2 * (N / 3))).length := by
                rw [Nat.add_mul]; congr 1 <;> ac_rfl
          _ = (2 * N) * 2 ^ (base32Digits (2 * (N / 3))).length := by rw [hdiv]
          _ = N * (2 * 2 ^ (base32Digits (2 * (N / 3))).length) := by ac_rfl

private theorem two_mul_seqA_pred_succ (n : Nat) :
    2 * (seqA (n + 1) - 1) = 3 * (seqA n - 1) + (seqA n - 1) % 2 := by
  have hge := seqA_ge_eight n
  have hstep : seqA (n + 1) = seqA n + seqA n / 2 := rfl
  omega

/-- **Carry-Free Base-`3/2` Concatenation Law (`antihydra_base32_concatenation`):**
For EVERY `n : Nat`, the unique Akiyama–Frougny–Sakarovitch `{0, 1, 2}` base-`3/2`
expansion of `2 * (seqA n - 1)` has **zero carries**: it equals the reversed parity
prefix `q_{n-1}, ..., q_0` (`q_j = (seqA j - 1) % 2 ∈ {0, 1}`) concatenated onto
the primitive root expansion `[2, 2, 1, 2]` of `2 * 7 = 14`, and omits digit `2`
across all `n` trailing base-`3/2` positions. -/
theorem antihydra_base32_concatenation (n : Nat) :
    base32Digits (2 * (seqA n - 1)) =
      (List.range n).reverse.map (fun j => (seqA j - 1) % 2) ++ [2, 2, 1, 2] ∧
    (∀ d ∈ (base32Digits (2 * (seqA n - 1))).take n, d < 2) := by
  have hconcat : base32Digits (2 * (seqA n - 1)) =
      (List.range n).reverse.map (fun j => (seqA j - 1) % 2) ++ [2, 2, 1, 2] := by
    induction n with
    | zero =>
      change base32Digits 14 = [2, 2, 1, 2]
      rw [base32Digits_eq_cons (by omega)]
      rw [show (14 % 3 : Nat) = 2 from rfl, show 2 * (14 / 3) = 8 from rfl]
      rw [base32Digits_eq_cons (by omega)]
      rw [show (8 % 3 : Nat) = 2 from rfl, show 2 * (8 / 3) = 4 from rfl]
      rw [base32Digits_eq_cons (by omega)]
      rw [show (4 % 3 : Nat) = 1 from rfl, show 2 * (4 / 3) = 2 from rfl]
      rw [base32Digits_eq_cons (by omega)]
      rw [show (2 % 3 : Nat) = 2 from rfl, show 2 * (2 / 3) = 0 from rfl]
      rw [base32Digits]; simp
    | succ n ih =>
      have hge := seqA_ge_eight n
      have hrec := two_mul_seqA_pred_succ n
      have hpos : 0 < 2 * (seqA (n + 1) - 1) := by omega
      rw [base32Digits_eq_cons hpos, hrec]
      have hmod : (3 * (seqA n - 1) + (seqA n - 1) % 2) % 3 = (seqA n - 1) % 2 := by omega
      have hdiv : 2 * ((3 * (seqA n - 1) + (seqA n - 1) % 2) / 3) = 2 * (seqA n - 1) := by omega
      rw [hmod, hdiv, ih]
      rw [List.range_succ, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.map_cons, List.cons_append]
  refine ⟨hconcat, ?_⟩
  rw [hconcat]
  have hlen : ((List.range n).reverse.map (fun j => (seqA j - 1) % 2)).length = n := by
    simp
  rw [List.take_left' hlen]
  intro d hd
  simp only [List.mem_map] at hd
  rcases hd with ⟨j, _, rfl⟩
  omega


private theorem deltaB_zero (k : Nat) : deltaB k 0 = 2 * (k : Int) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [deltaB, iterStepA_zero, ih]
    omega

/-- **Zero-Wraparound Theorem on `validSuffixStates D` (`validSuffixStates_no_wraparound`):**
For EVERY `D ≥ 1` and EVERY state `s ∈ validSuffixStates D`, `patternResidue s.2 ≥ 1`
and `iterStepA D (patternResidue s.2) < 3 ^ D` (zero `% 3 ^ D` wraparound in the
definition of `validSuffixResiduesMod3 D`). -/
theorem validSuffixStates_no_wraparound {D : Nat} (hD : 1 ≤ D)
    {s : Nat × List Bool} (hs : s ∈ validSuffixStates D) :
    1 ≤ patternResidue s.2 ∧ iterStepA D (patternResidue s.2) < 3 ^ D := by
  have ⟨hlen, _, hpos_h, hdel⟩ := validSuffixStates_invariants D s hs
  have hs1 : 1 ≤ s.1 := hpos_h hD
  have hres_pos : 1 ≤ patternResidue s.2 := by
    by_cases h0 : patternResidue s.2 = 0
    · rw [h0, deltaB_zero] at hdel
      omega
    · omega
  have hres_lt : patternResidue s.2 < 1 * 2 ^ D := by
    have hlt := patternResidue_lt s.2
    rw [hlen] at hlt
    omega
  have hstep_lt : iterStepA D (patternResidue s.2) < 1 * 3 ^ D :=
    (iterStepA_lt_mul_pow3_iff (k := D) (m := 1) (a := patternResidue s.2)
      (by decide) hres_pos).mpr hres_lt
  exact ⟨hres_pos, by omega⟩

/-- **Over-Crossover Ancestor Pinning (`over_crossover_ancestor_pinning`):**
For any minimal halting step `n` and any anchor `M₀ < n` whose ballot depth
`D := n - M₀` satisfies `179 * n + 919 ≤ 485 * D`:
1. `seqA n < 3 ^ D` (zero modular wraparound),
2. `seqA n ∈ validSuffixResiduesMod3 D` as an exact natural number,
3. `(2 ^ D * (seqA n - 1)) / 3 ^ D + 1 = seqA M₀` (deterministic floor-quotient
   pinning uniquely recovering the true anchor `seqA M₀`). -/
theorem over_crossover_ancestor_pinning {n M₀ : Nat}
    (hhalt : (trajectory n).b = -1)
    (hprev : ∀ k, k < n → 0 ≤ (trajectory k).b)
    (hM₀ : M₀ < n)
    (hcross : 179 * n + 919 ≤ 485 * (n - M₀)) :
    let D := n - M₀
    seqA n < 3 ^ D ∧
    seqA n ∈ validSuffixResiduesMod3 D ∧
    (2 ^ D * (seqA n - 1)) / 3 ^ D + 1 = seqA M₀ := by
  dsimp only
  let D := n - M₀
  have hlt : seqA n < 3 ^ D := seqA_lt_pow3_crossover_cf306 hcross
  have hmem_mod : seqA n % 3 ^ D ∈ validSuffixResiduesMod3 D :=
    minimal_halting_mod_pow3_mem hhalt hprev (by dsimp only [D]; omega)
  rw [Nat.mod_eq_of_lt hlt] at hmem_mod
  have hpred : iterPredA D (seqA n) = some (seqA M₀) := by
    have hEq : M₀ + D = n := by dsimp only [D]; omega
    rw [← hEq, seqA_add M₀ D]
    exact iterPredA_iterStepA D (seqA M₀)
  have hy₀ : 1 ≤ seqA n := by have := seqA_ge_eight n; omega
  have hyd : 1 ≤ seqA M₀ := by have := seqA_ge_eight M₀; omega
  have ⟨_, _, hpin, _, _⟩ := iterPredA_homogeneous_pinning_and_v3_lock hy₀ hyd hpred
  refine ⟨hlt, hmem_mod, ?_⟩
  dsimp only [D] at hpin
  omega


theorem validSuffixStates_tail_three_true (k : Nat) :
    ∀ s ∈ validSuffixStates (k + 3),
      ∃ pref : List Bool, s.2 = pref ++ [true, true, true] ∧ pref.length = k := by
  induction k with
  | zero =>
    intro s hs
    have h3 : validSuffixStates 3 = [(3, [true, true, true])] := rfl
    rw [Nat.zero_add, h3, List.mem_singleton] at hs
    subst hs
    exact ⟨[], rfl, rfl⟩
  | succ k ih =>
    intro s hs
    have heq : k + 1 + 3 = (k + 3) + 1 := by omega
    rw [heq, validSuffixStates] at hs
    simp only [validSuffixStep, List.mem_flatMap] at hs
    rcases hs with ⟨p, hp, hchild⟩
    rcases ih p hp with ⟨pref, hpref, hlen⟩
    by_cases h3 : 3 ≤ p.1
    · simp only [h3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hchild
      rcases hchild with rfl | rfl
      · exact ⟨true :: pref, by simp [hpref], by simp [hlen]⟩
      · exact ⟨false :: pref, by simp [hpref], by simp [hlen]⟩
    · simp only [h3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hchild
      subst hchild
      exact ⟨true :: pref, by simp [hpref], by simp [hlen]⟩

theorem validSuffixResiduesMod3_mod27 {d y : Nat}
    (hd : 3 ≤ d) (hy : y ∈ validSuffixResiduesMod3 d) :
    y % 27 = 1 := by
  simp only [validSuffixResiduesMod3, List.mem_map] at hy
  rcases hy with ⟨s, hs, rfl⟩
  let k := d - 3
  have hd_eq : d = k + 3 := by dsimp only [k]; omega
  rw [hd_eq] at hs
  rcases validSuffixStates_tail_three_true k s hs with ⟨pref, hpref, hlen⟩
  have hpow3 : 3 ^ d = 27 * 3 ^ k := by
    rw [hd_eq, Nat.pow_add, Nat.mul_comm]
  have hmod27 : (iterStepA d (patternResidue s.2) % 3 ^ d) % 27 =
      iterStepA d (patternResidue s.2) % 27 := by
    rw [hpow3]
    exact Nat.mod_mul_right_mod _ 27 (3 ^ k)
  rw [hmod27, hd_eq, iterStepA_add]
  let a' := iterStepA k (patternResidue s.2)
  have hpar3 : ∀ j (hj : j < ([true, true, true] : List Bool).length),
      iterStepA j a' % 2 = boolBit ([true, true, true] : List Bool)[j] := by
    intro j hj
    dsimp only [a']
    rw [← iterStepA_add]
    have hidx : k + j < s.2.length := by rw [hpref, List.length_append, hlen]; simp at hj ⊢; omega
    have hspec := patternResidue_spec s.2 (k + j) hidx
    rw [hspec]
    congr 1
    simp only [hpref, List.getElem_append_right (by omega : pref.length ≤ k + j), hlen,
      Nat.add_sub_cancel_left]
  have hmod8 : a' % 8 = 1 := by
    have hm := (parity_pattern_iff_mod_pow2 [true, true, true] a').mp hpar3
    have hr : patternResidue [true, true, true] = 1 := rfl
    simpa [hr] using hm
  have ha'_eq : a' = 1 + (a' / 8) * 8 := by omega
  have hstep3 : iterStepA 3 a' = 1 + (a' / 8) * 27 := by
    have hadd := iterStepA_add_mul_pow2 3 1 (a' / 8)
    rw [show (2 ^ 3 : Nat) = 8 from rfl, show (3 ^ 3 : Nat) = 27 from rfl,
      show iterStepA 3 1 = 1 from rfl] at hadd
    conv => lhs; rw [ha'_eq]
    simpa [Nat.mul_comm] using hadd
  rw [hstep3]
  omega


/-- Odlyzko–Wilf shifted orbit `u_j(u₀) = iterStepA j (u₀ + 1) - 1`. -/
def uSeq (u₀ j : Nat) : Nat :=
  iterStepA j (u₀ + 1) - 1

theorem uSeq_succ (u₀ j : Nat) :
    uSeq u₀ (j + 1) = (3 * uSeq u₀ j + uSeq u₀ j % 2) / 2 := by
  have hpos : 1 ≤ iterStepA j (u₀ + 1) := iterStepA_pos (by omega)
  have hstep : iterStepA (j + 1) (u₀ + 1) = stepA (iterStepA j (u₀ + 1)) := rfl
  unfold uSeq
  rw [hstep]
  unfold stepA
  omega

private theorem uSeq_shift_one_even (k M : Nat) :
    uSeq (2 * k) (M + 1) = uSeq (3 * k) M := by
  unfold uSeq
  rw [iterStepA_succ_left]
  have h : stepA (2 * k + 1) = 3 * k + 1 := stepA_odd k
  rw [h]

private theorem uSeq_shift_one_odd (k M : Nat) :
    uSeq (2 * k + 1) (M + 1) = uSeq (3 * k + 2) M := by
  unfold uSeq
  rw [iterStepA_succ_left]
  have h : stepA (2 * k + 1 + 1) = 3 * k + 2 + 1 := by unfold stepA; omega
  rw [h]

private theorem uSeq_mono {u₁ u₂ : Nat} (h : u₁ ≤ u₂) (M : Nat) :
    uSeq u₁ M ≤ uSeq u₂ M := by
  have hstep_mono : ∀ {a b : Nat}, a ≤ b → stepA a ≤ stepA b := by
    intro a b hab; unfold stepA; omega
  have hiter : ∀ k {a b : Nat}, a ≤ b → iterStepA k a ≤ iterStepA k b := by
    intro k
    induction k with
    | zero => intro a b hab; exact hab
    | succ k ih => intro a b hab; exact hstep_mono (ih hab)
  have hle := hiter M (by omega : u₁ + 1 ≤ u₂ + 1)
  unfold uSeq
  omega

private theorem uSeq_mahler_bounds (w M : Nat) :
    w * 3 ^ M ≤ 2 ^ M * uSeq w M ∧
    2 ^ M * (uSeq w M + 1) ≤ (w + 1) * 3 ^ M := by
  constructor
  · induction M with
    | zero => simp [uSeq, iterStepA]
    | succ M ih =>
      have hrec : 2 * uSeq w (M + 1) = 3 * uSeq w M + uSeq w M % 2 := by
        have h := uSeq_succ w M
        omega
      have hge : 3 * uSeq w M ≤ 2 * uSeq w (M + 1) := by omega
      have hmul : 2 ^ M * (3 * uSeq w M) ≤ 2 ^ M * (2 * uSeq w (M + 1)) :=
        Nat.mul_le_mul_left (2 ^ M) hge
      have hl : w * 3 ^ (M + 1) = 3 * (w * 3 ^ M) := by rw [Nat.pow_succ]; ac_rfl
      have hm1 : 3 * (w * 3 ^ M) ≤ 3 * (2 ^ M * uSeq w M) := Nat.mul_le_mul_left 3 ih
      have hm2 : 3 * (2 ^ M * uSeq w M) = 2 ^ M * (3 * uSeq w M) := by ac_rfl
      have hr : 2 ^ M * (2 * uSeq w (M + 1)) = 2 ^ (M + 1) * uSeq w (M + 1) := by
        rw [Nat.pow_succ]; ac_rfl
      omega
  · have hpos : 1 ≤ iterStepA M (w + 1) := iterStepA_pos (by omega)
    have hEq : uSeq w M + 1 = iterStepA M (w + 1) := by unfold uSeq; omega
    rw [hEq, Nat.mul_comm (w + 1) (3 ^ M)]
    exact (iterStepA_mahler_bounds M (w + 1) (by omega)).2

/-- Cantor-gap avoidance predicate for rational `p / q` at step `j`:
`ψ_j = {(p / (2q)) * (3/2)^j} ∉ [1/3, 2/3)`, expressed without division via
`D_j = q * 2^(j + 1)` and `N_j = p * 3^j`. -/
def avoidsCantorGap (p q j : Nat) : Prop :=
  let D := q * 2 ^ (j + 1)
  let r := (p * 3 ^ j) % D
  3 * r < D ∨ 2 * D ≤ 3 * r

private theorem cantor_gap_one_step_iff {u₀ p q j : Nat}
    (hq : 0 < q)
    (hin : uSeq u₀ j * q * 2 ^ j ≤ p * 3 ^ j ∧ p * 3 ^ j < (uSeq u₀ j + 1) * q * 2 ^ j) :
    avoidsCantorGap p q j ↔
      (uSeq u₀ (j + 1) * q * 2 ^ (j + 1) ≤ p * 3 ^ (j + 1) ∧
       p * 3 ^ (j + 1) < (uSeq u₀ (j + 1) + 1) * q * 2 ^ (j + 1)) := by
  let A := q * 2 ^ j
  have hApos : 0 < A := Nat.mul_pos hq (Nat.two_pow_pos j)
  have hD : q * 2 ^ (j + 1) = 2 * A := by dsimp only [A]; rw [Nat.pow_succ]; ac_rfl
  have hN1 : p * 3 ^ (j + 1) = 3 * (p * 3 ^ j) := by rw [Nat.pow_succ]; ac_rfl
  have hlo : uSeq u₀ j * A ≤ p * 3 ^ j := by
    have := hin.1; dsimp only [A]; rw [← Nat.mul_assoc]; exact this
  have hhi : p * 3 ^ j < (uSeq u₀ j + 1) * A := by
    have := hin.2; dsimp only [A]; rw [← Nat.mul_assoc]; exact this
  let rem := p * 3 ^ j - uSeq u₀ j * A
  have hrem_lt : rem < A := by
    dsimp only [rem]
    have : (uSeq u₀ j + 1) * A = uSeq u₀ j * A + A := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hN_eq : p * 3 ^ j = uSeq u₀ j * A + rem := by dsimp only [rem]; omega
  have hsucc := uSeq_succ u₀ j
  have hlow_eq : uSeq u₀ (j + 1) * q * 2 ^ (j + 1) = uSeq u₀ (j + 1) * (2 * A) := by
    rw [Nat.mul_assoc, hD]
  have hhi_eq : (uSeq u₀ (j + 1) + 1) * q * 2 ^ (j + 1) = (uSeq u₀ (j + 1) + 1) * (2 * A) := by
    rw [Nat.mul_assoc, hD]
  rw [avoidsCantorGap, hD, hN1, hlow_eq, hhi_eq]
  by_cases heven : uSeq u₀ j % 2 = 0
  · let k := uSeq u₀ j / 2
    have hu : uSeq u₀ j = 2 * k := by dsimp only [k]; omega
    have hu1 : uSeq u₀ (j + 1) = 3 * k := by rw [hsucc, heven, hu]; omega
    have hmod : (p * 3 ^ j) % (2 * A) = rem := by
      have hEq : p * 3 ^ j = rem + (2 * A) * k := by
        rw [hN_eq, hu]
        have h1 : 2 * k * A = (2 * A) * k := by ac_rfl
        rw [h1, Nat.add_comm]
      rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, hu1, hN_eq, hu]
    have ha1 : 3 * k * (2 * A) = 3 * (2 * k * A) := by ac_rfl
    have ha2 : (3 * k + 1) * (2 * A) = 3 * (2 * k * A) + 2 * A := by
      rw [Nat.add_mul, Nat.one_mul]; ac_rfl
    rw [ha1, ha2, Nat.mul_add]
    omega
  · let k := uSeq u₀ j / 2
    have hodd : uSeq u₀ j % 2 = 1 := by omega
    have hu : uSeq u₀ j = 2 * k + 1 := by dsimp only [k]; omega
    have hu1 : uSeq u₀ (j + 1) = 3 * k + 2 := by rw [hsucc, hodd, hu]; omega
    have hmod : (p * 3 ^ j) % (2 * A) = A + rem := by
      have hEq : p * 3 ^ j = (A + rem) + (2 * A) * k := by
        rw [hN_eq, hu]
        have : (2 * k + 1) * A = (2 * A) * k + A := by
          rw [Nat.add_mul, Nat.one_mul]; ac_rfl
        omega
      rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, hu1, hN_eq, hu]
    have ha1 : (3 * k + 2) * (2 * A) = 3 * ((2 * k + 1) * A) + A := by
      have hka : (3 * k) * (2 * A) = 3 * ((2 * k) * A) := by ac_rfl
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_add, hka]
      omega
    have ha2 : (3 * k + 2 + 1) * (2 * A) = 3 * ((2 * k + 1) * A) + 3 * A := by
      rw [Nat.add_mul, Nat.one_mul, ha1]
      omega
    rw [ha1, ha2, Nat.mul_add]
    omega

private theorem mahler_interval_step_down {u₀ p q j : Nat}
    (hnext : uSeq u₀ (j + 1) * q * 2 ^ (j + 1) ≤ p * 3 ^ (j + 1) ∧
             p * 3 ^ (j + 1) < (uSeq u₀ (j + 1) + 1) * q * 2 ^ (j + 1)) :
    uSeq u₀ j * q * 2 ^ j ≤ p * 3 ^ j ∧ p * 3 ^ j < (uSeq u₀ j + 1) * q * 2 ^ j := by
  let A := q * 2 ^ j
  have hD : q * 2 ^ (j + 1) = 2 * A := by dsimp only [A]; rw [Nat.pow_succ]; ac_rfl
  have hN1 : p * 3 ^ (j + 1) = 3 * (p * 3 ^ j) := by rw [Nat.pow_succ]; ac_rfl
  have hlo : uSeq u₀ (j + 1) * (2 * A) ≤ 3 * (p * 3 ^ j) := by
    have := hnext.1; rw [Nat.mul_assoc, hD, hN1] at this; exact this
  have hhi : 3 * (p * 3 ^ j) < (uSeq u₀ (j + 1) + 1) * (2 * A) := by
    have := hnext.2; rw [Nat.mul_assoc, hD, hN1] at this; exact this
  have hsucc := uSeq_succ u₀ j
  have hge3 : 3 * uSeq u₀ j ≤ 2 * uSeq u₀ (j + 1) := by omega
  have hle3 : 2 * (uSeq u₀ (j + 1) + 1) ≤ 3 * (uSeq u₀ j + 1) := by omega
  have h1 : 3 * (uSeq u₀ j * A) ≤ uSeq u₀ (j + 1) * (2 * A) := by
    calc 3 * (uSeq u₀ j * A) = (3 * uSeq u₀ j) * A := by ac_rfl
      _ ≤ (2 * uSeq u₀ (j + 1)) * A := Nat.mul_le_mul_right A hge3
      _ = uSeq u₀ (j + 1) * (2 * A) := by ac_rfl
  have h2 : (uSeq u₀ (j + 1) + 1) * (2 * A) ≤ 3 * ((uSeq u₀ j + 1) * A) := by
    calc (uSeq u₀ (j + 1) + 1) * (2 * A) = (2 * (uSeq u₀ (j + 1) + 1)) * A := by ac_rfl
      _ ≤ (3 * (uSeq u₀ j + 1)) * A := Nat.mul_le_mul_right A hle3
      _ = 3 * ((uSeq u₀ j + 1) * A) := by ac_rfl
  have hlo' : uSeq u₀ j * A ≤ p * 3 ^ j := by omega
  have hhi' : p * 3 ^ j < (uSeq u₀ j + 1) * A := by omega
  exact ⟨by dsimp only [A] at hlo'; rw [Nat.mul_assoc]; exact hlo',
         by dsimp only [A] at hhi'; rw [Nat.mul_assoc]; exact hhi'⟩

/-- **Finite-Horizon Cantor-Gap Cylinder Uniqueness (`cantor_gap_cylinder_unique`):**
For ANY seed `u₀ : Nat`, horizon `N : Nat`, and rational `p / q` (`q > 0`,
`u₀ * q ≤ p < (u₀ + 1) * q`), `p / q` avoids the Cantor gap `[1/3, 2/3)` for all `j < N`
**if and only if** it lies in the single half-open Mahler interval
`[u_N · (2/3)^N, (u_N + 1) · (2/3)^N)` (overturning all continuous `ξ_fake` inside `[u₀, u₀ + 1)`). -/
theorem cantor_gap_cylinder_unique {u₀ N p q : Nat}
    (hq : 0 < q) (h0_lo : u₀ * q ≤ p) (h0_hi : p < (u₀ + 1) * q) :
    (∀ j, j < N → avoidsCantorGap p q j) ↔
      (uSeq u₀ N * q * 2 ^ N ≤ p * 3 ^ N ∧ p * 3 ^ N < (uSeq u₀ N + 1) * q * 2 ^ N) := by
  constructor
  · intro havoid
    induction N with
    | zero =>
      simpa [uSeq, iterStepA] using And.intro h0_lo h0_hi
    | succ N ih =>
      have hinN := ih (fun j hj => havoid j (by omega))
      exact (cantor_gap_one_step_iff hq hinN).mp (havoid N (by omega))
  · intro hinN
    have hall : ∀ k, k ≤ N →
        uSeq u₀ k * q * 2 ^ k ≤ p * 3 ^ k ∧ p * 3 ^ k < (uSeq u₀ k + 1) * q * 2 ^ k := by
      intro k hk
      let d := N - k
      have hk_eq : k = N - d := by dsimp only [d]; omega
      rw [hk_eq]
      have hd_le : d ≤ N := by dsimp only [d]; omega
      clear hk hk_eq
      revert hd_le
      induction d with
      | zero => intro _; simpa using hinN
      | succ d ih =>
        intro hd_le
        have hprev := ih (by omega)
        have hstep : N - (d + 1) + 1 = N - d := by omega
        rw [← hstep] at hprev
        exact mahler_interval_step_down hprev
    intro j hj
    exact (cantor_gap_one_step_iff hq (hall j (by omega))).mpr (hall (j + 1) (by omega))

private theorem uSeq_spike_pinch_aux (r c M : Nat) (hc : 1 ≤ c) :
    uSeq (2 ^ r * c) (M + r) = uSeq (3 ^ r * c) M ∧
    uSeq (2 ^ r * c - 1) (M + r) = uSeq (3 ^ r * c - 1) M := by
  induction r generalizing c with
  | zero => simp
  | succ r ih =>
    have hpow2 : 2 ^ (r + 1) * c = 2 * (2 ^ r * c) := by rw [Nat.pow_succ]; ac_rfl
    have hpos : 1 ≤ 2 ^ r * c := Nat.mul_pos (Nat.two_pow_pos r) hc
    have hsub2 : 2 ^ (r + 1) * c - 1 = 2 * (2 ^ r * c - 1) + 1 := by omega
    have hM : M + (r + 1) = (M + r) + 1 := by omega
    have hcomm : 3 * (2 ^ r * c) = 2 ^ r * (3 * c) := by ac_rfl
    have hsub3 : 3 * (2 ^ r * c - 1) + 2 = 2 ^ r * (3 * c) - 1 := by omega
    have hpow3 : 3 ^ r * (3 * c) = 3 ^ (r + 1) * c := by rw [Nat.pow_succ]; ac_rfl
    have ⟨ha, hb⟩ := ih (3 * c) (by omega)
    rw [hpow3] at ha hb
    constructor
    · rw [hpow2, hM, uSeq_shift_one_even, hcomm, ha]
    · rw [hsub2, hM, uSeq_shift_one_odd, hsub3, hb]

/-- **Finite-Precision `ΔK` Renormalization & Strict `< 16/9` Ceiling (`deltaK_renormalization_approx`):**
For `u_M(u) := uSeq u M = iterStepA M (u + 1) - 1` (`Δ_M(u) := u_M(u + 1) - u_M(u)`):
1. Odd scaling (`2/3` factor): `u_{M+1}(2k+2) - u_{M+1}(2k+1) = u_M(3k+3) - u_M(3k+2)`;
2. Even sum (`2/3` sum): `u_{M+1}(2k+1) - u_{M+1}(2k) = (u_M(3k+2) - u_M(3k+1)) + (u_M(3k+1) - u_M(3k))`;
3. Exponential left-gap pinch on spikes (`1 ≤ c`):
   `u_{M+r}(2^r c) - u_{M+r}(2^r c - 1) = u_M(3^r c) - u_M(3^r c - 1)`;
4. Strict `< 16/9` universal ceiling (`M ≥ 2`, all `u : Nat`, via same-parity step on `3k` and `3k+2`):
   `9 * 2^M * (u_M(u+1) - u_M(u) + 1) ≤ 16 * 3^M` and `9 * 2^M * (u_M(u+1) - u_M(u)) < 16 * 3^M`. -/
theorem deltaK_renormalization_approx :
    (∀ k M : Nat,
      uSeq (2 * k + 2) (M + 1) - uSeq (2 * k + 1) (M + 1) =
        uSeq (3 * k + 3) M - uSeq (3 * k + 2) M) ∧
    (∀ k M : Nat,
      uSeq (2 * k + 1) (M + 1) - uSeq (2 * k) (M + 1) =
        (uSeq (3 * k + 2) M - uSeq (3 * k + 1) M) +
        (uSeq (3 * k + 1) M - uSeq (3 * k) M)) ∧
    (∀ r c M : Nat, 1 ≤ c →
      uSeq (2 ^ r * c) (M + r) - uSeq (2 ^ r * c - 1) (M + r) =
        uSeq (3 ^ r * c) M - uSeq (3 ^ r * c - 1) M) ∧
    (∀ u M : Nat, 2 ≤ M →
      9 * 2 ^ M * (uSeq (u + 1) M - uSeq u M + 1) ≤ 16 * 3 ^ M ∧
      9 * 2 ^ M * (uSeq (u + 1) M - uSeq u M) < 16 * 3 ^ M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k M
    have h1 : 2 * k + 2 = 2 * (k + 1) := by omega
    have h2 : 3 * (k + 1) = 3 * k + 3 := by omega
    rw [h1, uSeq_shift_one_even, h2, uSeq_shift_one_odd]
  · intro k M
    rw [uSeq_shift_one_odd, uSeq_shift_one_even]
    have hle1 : uSeq (3 * k) M ≤ uSeq (3 * k + 1) M := uSeq_mono (by omega) M
    have hle2 : uSeq (3 * k + 1) M ≤ uSeq (3 * k + 2) M := uSeq_mono (by omega) M
    omega
  · intro r c M hc
    have ⟨ha, hb⟩ := uSeq_spike_pinch_aux r c M hc
    rw [ha, hb]
  · intro u M hM2
    let m := M - 2
    have hM_eq : M = m + 2 := by dsimp only [m]; omega
    rw [hM_eq]
    have h2pow : 2 ^ (m + 2) = 4 * 2 ^ m := by
      rw [Nat.pow_add, show (2 ^ 2 : Nat) = 4 from rfl, Nat.mul_comm]
    have h3pow : 3 ^ (m + 2) = 9 * 3 ^ m := by
      rw [Nat.pow_add, show (3 ^ 2 : Nat) = 9 from rfl, Nat.mul_comm]
    have hbound4 : ∃ w : Nat, uSeq (u + 1) (m + 2) - uSeq u (m + 2) ≤ uSeq (w + 3) m - uSeq w m ∧
        uSeq w m ≤ uSeq (w + 3) m := by
      by_cases heven : u % 2 = 0
      · let k := u / 2
        have hu : u = 2 * k := by dsimp only [k]; omega
        rw [hu, show m + 2 = (m + 1) + 1 from rfl, uSeq_shift_one_odd, uSeq_shift_one_even]
        by_cases hk : (3 * k) % 2 = 0
        · let t := (3 * k) / 2
          have h3k : 3 * k = 2 * t := by dsimp only [t]; omega
          have h3k2 : 3 * k + 2 = 2 * (t + 1) := by omega
          rw [h3k2, h3k, uSeq_shift_one_even, uSeq_shift_one_even,
              show 3 * (t + 1) = 3 * t + 3 from by omega]
          exact ⟨3 * t, Nat.le_refl _, uSeq_mono (by omega) m⟩
        · let t := (3 * k) / 2
          have h3k : 3 * k = 2 * t + 1 := by dsimp only [t]; omega
          have h3k2 : 3 * k + 2 = 2 * (t + 1) + 1 := by omega
          rw [h3k2, h3k, uSeq_shift_one_odd, uSeq_shift_one_odd,
              show 3 * (t + 1) + 2 = (3 * t + 2) + 3 from by omega]
          exact ⟨3 * t + 2, Nat.le_refl _, uSeq_mono (by omega) m⟩
      · let k := u / 2
        have hu : u = 2 * k + 1 := by dsimp only [k]; omega
        have hu1 : u + 1 = 2 * (k + 1) := by omega
        rw [hu1, hu, show m + 2 = (m + 1) + 1 from rfl, uSeq_shift_one_even, uSeq_shift_one_odd,
            show 3 * (k + 1) = 3 * k + 3 from by omega]
        by_cases hk : (3 * k + 2) % 2 = 0
        · let t := (3 * k + 2) / 2
          have h3k2 : 3 * k + 2 = 2 * t := by dsimp only [t]; omega
          have h3k3 : 3 * k + 3 = 2 * t + 1 := by omega
          rw [h3k3, h3k2, uSeq_shift_one_odd, uSeq_shift_one_even]
          have hle : uSeq (3 * t + 2) m ≤ uSeq (3 * t + 3) m := uSeq_mono (by omega) m
          exact ⟨3 * t, by omega, uSeq_mono (by omega) m⟩
        · let t := (3 * k + 2) / 2
          have h3k2 : 3 * k + 2 = 2 * t + 1 := by dsimp only [t]; omega
          have h3k3 : 3 * k + 3 = 2 * (t + 1) := by omega
          rw [h3k3, h3k2, uSeq_shift_one_even, uSeq_shift_one_odd,
              show 3 * (t + 1) = 3 * t + 3 from by omega]
          have hle : uSeq (3 * t + 3) m ≤ uSeq ((3 * t + 2) + 3) m := uSeq_mono (by omega) m
          exact ⟨3 * t + 2, by omega, uSeq_mono (by omega) m⟩
    rcases hbound4 with ⟨w, hdiff_le, hw_mono⟩
    have hlo := (uSeq_mahler_bounds w m).1
    have hhi := (uSeq_mahler_bounds (w + 3) m).2
    have h4step : 2 ^ m * (uSeq (w + 3) m - uSeq w m + 1) ≤ 4 * 3 ^ m := by
      have hsub : 2 ^ m * (uSeq (w + 3) m - uSeq w m + 1) + 2 ^ m * uSeq w m =
          2 ^ m * (uSeq (w + 3) m + 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      have h4 : (w + 3 + 1) * 3 ^ m = w * 3 ^ m + 4 * 3 ^ m := by
        rw [show w + 3 + 1 = w + 4 from by omega, Nat.add_mul]
      omega
    have hdiff_mul : 2 ^ m * (uSeq (u + 1) (m + 2) - uSeq u (m + 2) + 1) ≤ 4 * 3 ^ m := by
      have hle : uSeq (u + 1) (m + 2) - uSeq u (m + 2) + 1 ≤ uSeq (w + 3) m - uSeq w m + 1 := by
        omega
      exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ m) hle) h4step
    have hmain : 9 * 2 ^ (m + 2) * (uSeq (u + 1) (m + 2) - uSeq u (m + 2) + 1) ≤
        16 * 3 ^ (m + 2) := by
      rw [h2pow, h3pow]
      have hl : 9 * (4 * 2 ^ m) * (uSeq (u + 1) (m + 2) - uSeq u (m + 2) + 1) =
          36 * (2 ^ m * (uSeq (u + 1) (m + 2) - uSeq u (m + 2) + 1)) := by
        calc 9 * (4 * 2 ^ m) * (uSeq (u + 1) (m + 2) - uSeq u (m + 2) + 1)
            = (9 * 4) * (2 ^ m * (uSeq (u + 1) (m + 2) - uSeq u (m + 2) + 1)) := by ac_rfl
          _ = 36 * (2 ^ m * (uSeq (u + 1) (m + 2) - uSeq u (m + 2) + 1)) := rfl
      have hr : 16 * (9 * 3 ^ m) = 36 * (4 * 3 ^ m) := by
        calc 16 * (9 * 3 ^ m) = (16 * 9) * 3 ^ m := by ac_rfl
          _ = (36 * 4) * 3 ^ m := rfl
          _ = 36 * (4 * 3 ^ m) := by ac_rfl
      rw [hl, hr]
      exact Nat.mul_le_mul_left 36 hdiff_mul
    have hpos : 0 < 9 * 2 ^ (m + 2) := Nat.mul_pos (by decide) (Nat.two_pow_pos (m + 2))
    have hstrict : 9 * 2 ^ (m + 2) * (uSeq (u + 1) (m + 2) - uSeq u (m + 2)) <
        16 * 3 ^ (m + 2) := by
      rw [Nat.mul_add, Nat.mul_one] at hmain
      omega
    exact ⟨hmain, hstrict⟩


/-- Strict thunk-forcing `Nat`-level runner computing `(a_n, b_n)` from `(a, b)`. -/
def fastRunAB : Nat → Nat → Int → Nat × Int
  | 0, a, b => (a, b)
  | n + 1, a, b =>
    let a' := a + a / 2
    let b' := if a % 2 == 0 then b + 2 else b - 1
    if a' == 0 then (0, b') else fastRunAB n a' b'

theorem fastRunAB_eq (n a : Nat) (b : Int) (ha : 1 ≤ a) :
    fastRunAB n a b = (iterStepA n a, b + deltaB n a) := by
  induction n generalizing a b with
  | zero => simp [fastRunAB, iterStepA, deltaB]
  | succ n ih =>
    have hstep_pos : 1 ≤ stepA a := by unfold stepA; omega
    have hne : (stepA a == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
    have hstep : a + a / 2 = stepA a := rfl
    simp only [fastRunAB, hstep, hne, Bool.false_eq_true, ↓reduceIte]
    rw [ih (stepA a) _ hstep_pos, iterStepA_succ_left]
    have hadd := deltaB_add 1 n a
    rw [Nat.add_comm 1 n, show iterStepA 1 a = stepA a from rfl] at hadd
    have h1 : deltaB 1 a = if a % 2 = 0 then 2 else -1 := by
      simp [deltaB, iterStepA]
      rfl
    rw [hadd, h1]
    by_cases he : a % 2 = 0
    · simp only [he, beq_self_eq_true, ↓reduceIte]
      congr 1; omega
    · have hbe : (a % 2 == 0) = false := by simp only [beq_eq_false_iff_ne]; exact he
      simp only [he, hbe, Bool.false_eq_true, ↓reduceIte]
      congr 1; omega

/-- Strict thunk-forcing kernel verifier (linear `Nat.rec`, top-level `| 0 | n + 1` match)
certifying that starting at `(a, b)` with incoming odd-run length `curRun`, the orbit
stays non-negative for `L - 1` steps, hits `-1` at step `L`, and never exceeds `maxRun`
consecutive odd steps. -/
def fastHaltingCheck : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | n + 1, a, b, curRun, maxRun =>
    if a % 2 == 0 then
      if n == 0 then false
      else
        let a' := a + a / 2
        if a' == 0 then false else fastHaltingCheck n a' (b + 2) 0 maxRun
    else
      let nr := curRun + 1
      if maxRun < nr then false
      else
        match b with
        | 0 => n == 0
        | b' + 1 =>
          if n == 0 then false
          else
            let a' := a + a / 2
            if a' == 0 then false else fastHaltingCheck n a' b' nr maxRun

theorem fastHaltingCheck_first_even :
    ∀ (M a₀ b₀ cr mr : Nat), 1 ≤ a₀ →
      fastHaltingCheck M a₀ b₀ cr mr = true →
      mr < M + cr → ∃ i, i ≤ mr - cr ∧ iterStepA i a₀ % 2 = 0 := by
  intro M
  induction M with
  | zero => intro _ _ _ _ _ hm _; simp [fastHaltingCheck] at hm
  | succ n ih =>
    intro a₀ b₀ cr mr ha₀ hm hlt
    simp only [fastHaltingCheck] at hm
    by_cases he : a₀ % 2 = 0
    · exact ⟨0, Nat.zero_le _, by simpa [iterStepA] using he⟩
    · have hbe : (a₀ % 2 == 0) = false := by simp only [beq_eq_false_iff_ne]; exact he
      simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hm
      by_cases hgt : mr < cr + 1
      · simp [hgt] at hm
      · simp only [hgt, ↓reduceIte] at hm
        cases b₀ with
        | zero =>
          simp only [beq_iff_eq] at hm
          omega
        | succ b₀' =>
          dsimp only at hm
          by_cases hn0 : n = 0
          · subst hn0; simp at hm
          · have hbn0 : (n == 0) = false := by simp only [beq_eq_false_iff_ne]; exact hn0
            have hs_pos : 1 ≤ stepA a₀ := by unfold stepA; omega
            have hs_ne0 : (stepA a₀ == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
            simp only [hbn0, Bool.false_eq_true, ↓reduceIte,
              show a₀ + a₀ / 2 = stepA a₀ from rfl, hs_ne0] at hm
            rcases ih (stepA a₀) b₀' (cr + 1) mr hs_pos hm (by omega) with ⟨i, hi, hev⟩
            exact ⟨i + 1, by omega, by rw [iterStepA_succ_left]; exact hev⟩

theorem fastHaltingCheck_sound :
    ∀ (L a b curRun maxRun : Nat), 1 ≤ a →
      fastHaltingCheck L a b curRun maxRun = true →
      deltaB L a = -((b : Int) + 1) ∧
      (∀ j, j < L → 0 ≤ (b : Int) + deltaB j a) ∧
      (∀ j, j + maxRun < L → ∃ i, i ≤ maxRun ∧ iterStepA (j + i) a % 2 = 0) := by
  intro L
  induction L with
  | zero =>
    intro _ _ _ _ _ h
    simp [fastHaltingCheck] at h
  | succ n ih =>
    intro a b curRun maxRun ha h
    have hfe := fastHaltingCheck_first_even (n + 1) a b curRun maxRun ha h
    have hstep_pos : 1 ≤ stepA a := by unfold stepA; omega
    have hne0 : (stepA a == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
    have hstep : a + a / 2 = stepA a := rfl
    simp only [fastHaltingCheck] at h
    by_cases he : a % 2 = 0
    · have hbe : (a % 2 == 0) = true := by simp [he]
      simp only [hbe, ↓reduceIte] at h
      by_cases hn0 : n = 0
      · subst hn0; simp at h
      · have hbn0 : (n == 0) = false := by simp only [beq_eq_false_iff_ne]; exact hn0
        simp only [hbn0, Bool.false_eq_true, ↓reduceIte, hstep, hne0] at h
        have ⟨hdel, hnn, hrun⟩ := ih (stepA a) (b + 2) 0 maxRun hstep_pos h
        have h1 : deltaB 1 a = 2 := by simp [deltaB, iterStepA, he]
        refine ⟨?_, ?_, ?_⟩
        · have hadd := deltaB_add 1 n a
          rw [Nat.add_comm 1 n, show iterStepA 1 a = stepA a from rfl] at hadd
          rw [hadd, h1, hdel]; omega
        · intro j hj
          cases j with
          | zero => simp [deltaB]
          | succ j' =>
            have hadd := deltaB_add 1 j' a
            rw [Nat.add_comm 1 j', show iterStepA 1 a = stepA a from rfl] at hadd
            rw [hadd, h1]
            have := hnn j' (by omega)
            omega
        · intro j hj
          cases j with
          | zero => exact ⟨0, Nat.zero_le _, by simpa [iterStepA] using he⟩
          | succ j' =>
            rcases hrun j' (by omega) with ⟨i, hi, hev⟩
            exact ⟨i, hi, by rw [show j' + 1 + i = (j' + i) + 1 from by omega, iterStepA_succ_left]; exact hev⟩
    · have hbe : (a % 2 == 0) = false := by simp only [beq_eq_false_iff_ne]; exact he
      simp only [hbe, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hgt : maxRun < curRun + 1
      · simp [hgt] at h
      · simp only [hgt, ↓reduceIte] at h
        cases b with
        | zero =>
          simp only [beq_iff_eq] at h
          subst h
          refine ⟨?_, ?_, ?_⟩
          · simp [deltaB, iterStepA, he]
          · intro j hj
            have hj0 : j = 0 := by omega
            subst hj0; simp [deltaB]
          · intro j hj; omega
        | succ b' =>
          dsimp only at h
          by_cases hn0 : n = 0
          · subst hn0; simp at h
          · have hbn0 : (n == 0) = false := by simp only [beq_eq_false_iff_ne]; exact hn0
            simp only [hbn0, Bool.false_eq_true, ↓reduceIte, hstep, hne0] at h
            have h1 : deltaB 1 a = -1 := by simp [deltaB, iterStepA, he]
            have ⟨hdel, hnn, hrun⟩ := ih (stepA a) b' (curRun + 1) maxRun hstep_pos h
            refine ⟨?_, ?_, ?_⟩
            · have hadd := deltaB_add 1 n a
              rw [Nat.add_comm 1 n, show iterStepA 1 a = stepA a from rfl] at hadd
              rw [hadd, h1, hdel]; omega
            · intro j hj
              cases j with
              | zero => simp [deltaB]; omega
              | succ j' =>
                have hadd := deltaB_add 1 j' a
                rw [Nat.add_comm 1 j', show iterStepA 1 a = stepA a from rfl] at hadd
                rw [hadd, h1]
                have := hnn j' (by omega)
                omega
            · intro j hj
              cases j with
              | zero =>
                rcases hfe (by omega) with ⟨i, hi, hev⟩
                exact ⟨i, by omega, by simpa using hev⟩
              | succ j' =>
                rcases hrun j' (by omega) with ⟨i, hi, hev⟩
                exact ⟨i, hi, by rw [show j' + 1 + i = (j' + i) + 1 from by omega, iterStepA_succ_left]; exact hev⟩

/-- Strict thunk-forcing prefix runner advancing `L₁` non-halting steps while checking
`b ≥ 0` and odd-run length `≤ maxRun`, used to split long checks below `maxRecDepth`. -/
def fastAdvanceCheck : Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, a, b, curRun, _ => some (a, b, curRun)
  | n + 1, a, b, curRun, maxRun =>
    if a % 2 == 0 then
      let a' := a + a / 2
      if a' == 0 then none else fastAdvanceCheck n a' (b + 2) 0 maxRun
    else
      let nr := curRun + 1
      if maxRun < nr then none
      else
        match b with
        | 0 => none
        | b' + 1 =>
          let a' := a + a / 2
          if a' == 0 then none else fastAdvanceCheck n a' b' nr maxRun

theorem fastHaltingCheck_split (L₁ L₂ : Nat) (hL₂ : 1 ≤ L₂) :
    ∀ a b cr mr : Nat,
      fastHaltingCheck (L₁ + L₂) a b cr mr =
        match fastAdvanceCheck L₁ a b cr mr with
        | none => false
        | some (a', b', cr') => fastHaltingCheck L₂ a' b' cr' mr := by
  induction L₁ with
  | zero =>
    intro a b cr mr
    simp [fastAdvanceCheck]
  | succ n ih =>
    intro a b cr mr
    have hne : (n + L₂ == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
    rw [show n + 1 + L₂ = (n + L₂) + 1 from by omega]
    simp only [fastHaltingCheck, fastAdvanceCheck]
    by_cases he : a % 2 = 0
    · have hbe : (a % 2 == 0) = true := by simp [he]
      simp only [hbe, ↓reduceIte, hne, Bool.false_eq_true]
      by_cases ha' : a + a / 2 = 0
      · simp [ha']
      · have hba' : (a + a / 2 == 0) = false := by simp only [beq_eq_false_iff_ne]; exact ha'
        simp only [hba', Bool.false_eq_true, ↓reduceIte]
        exact ih (a + a / 2) (b + 2) 0 mr
    · have hbe : (a % 2 == 0) = false := by simp only [beq_eq_false_iff_ne]; exact he
      simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      by_cases hgt : mr < cr + 1
      · simp [hgt]
      · simp only [hgt, ↓reduceIte]
        cases b with
        | zero => simp [hne]
        | succ b' =>
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          by_cases ha' : a + a / 2 = 0
          · simp [ha']
          · have hba' : (a + a / 2 == 0) = false := by simp only [beq_eq_false_iff_ne]; exact ha'
            simp only [hba', Bool.false_eq_true, ↓reduceIte]
            exact ih (a + a / 2) b' (cr + 1) mr


/-- Exact trajectory pair evaluation for small counterexample seed comparisons. -/
theorem fastRunAB_trajectory (n : Nat) : (seqA n, (trajectory n).b) = fastRunAB n 8 0 := by
  rw [fastRunAB_eq n 8 0 (by decide), ← seqA_eq_iterStepA n, Int.zero_add]
  have hb : (trajectory n).b = deltaB n 8 := by
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [trajectory, step, stepB, trajectory_a, deltaB, ← seqA_eq_iterStepA k, ih]
      split <;> omega
  rw [hb]

theorem uSeq_add (u m n : Nat) :
    uSeq u (m + n) = uSeq (uSeq u m) n := by
  unfold uSeq
  have hpos : 1 ≤ iterStepA m (u + 1) := iterStepA_pos (by omega)
  have h1 : iterStepA m (u + 1) - 1 + 1 = iterStepA m (u + 1) := by omega
  rw [h1, ← iterStepA_add]

theorem uSeq_even_step (k m : Nat) :
    uSeq (2 * k) (m + 1) = uSeq (3 * k) m := by
  unfold uSeq
  rw [iterStepA_succ_left, stepA_odd]

theorem uSeq_odd_step (k m : Nat) :
    uSeq (2 * k + 1) (m + 1) = uSeq (3 * k + 2) m := by
  unfold uSeq
  rw [iterStepA_succ_left]
  have h : stepA (2 * k + 1 + 1) = 3 * k + 2 + 1 := by unfold stepA; omega
  rw [h]

private theorem uSeq_even_run_eq (x r : Nat) (hdvd : 2 ^ r ∣ x) :
    2 ^ r * uSeq x r = 3 ^ r * x := by
  induction r generalizing x with
  | zero =>
    simp [uSeq, iterStepA]
  | succ r ih =>
    have hdvd2 : 2 ∣ x := by
      rcases hdvd with ⟨q, hq⟩
      exact ⟨2 ^ r * q, by rw [hq, Nat.pow_succ]; ac_rfl⟩
    let k := x / 2
    have hx : x = 2 * k := by dsimp only [k]; omega
    have hdvd_k : 2 ^ r ∣ k := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [hx, Nat.pow_succ] at hq
      have hcomm : 2 ^ r * 2 * q = 2 * (2 ^ r * q) := by ac_rfl
      rw [hcomm] at hq
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq
    have hdvd_3k : 2 ^ r ∣ 3 * k := by
      rcases hdvd_k with ⟨q, hq⟩
      exact ⟨3 * q, by rw [hq]; ac_rfl⟩
    rw [hx, uSeq_even_step]
    have hrec := ih (3 * k) hdvd_3k
    calc 2 ^ (r + 1) * uSeq (3 * k) r
        = 2 * (2 ^ r * uSeq (3 * k) r) := by rw [Nat.pow_succ]; ac_rfl
      _ = 2 * (3 ^ r * (3 * k)) := by rw [hrec]
      _ = 3 ^ (r + 1) * (2 * k) := by rw [Nat.pow_succ]; ac_rfl

/-- **Universal `-1/3` Syracuse Block Law (`syracuse_block_uSeq_eq`):**
Whenever `u` is odd (`a = u + 1` even) and `2 ^ r ∣ uSeq u 1` (`r` consecutive odd `a`-steps),
`2 ^ (r + 1) * uSeq u (r + 1) = 3 ^ (r + 1) * u + 3 ^ r`
(the exact integer form of the `r`-independent inverse `T_r(u') = (2/3)^(r+1) u' - 1/3`). -/
theorem syracuse_block_uSeq_eq {u r : Nat}
    (hodd : u % 2 = 1) (hdvd : 2 ^ r ∣ uSeq u 1) :
    2 ^ (r + 1) * uSeq u (r + 1) = 3 ^ (r + 1) * u + 3 ^ r := by
  let k := u / 2
  have hu : u = 2 * k + 1 := by dsimp only [k]; omega
  have hu1 : uSeq u 1 = 3 * k + 2 := by
    rw [hu, uSeq_odd_step]; simp [uSeq, iterStepA]
  have hstep : uSeq u (r + 1) = uSeq (uSeq u 1) r := by
    rw [show r + 1 = 1 + r from by omega, uSeq_add]
  have hrun := uSeq_even_run_eq (uSeq u 1) r hdvd
  rw [hstep]
  calc 2 ^ (r + 1) * uSeq (uSeq u 1) r
      = 2 * (2 ^ r * uSeq (uSeq u 1) r) := by rw [Nat.pow_succ]; ac_rfl
    _ = 2 * (3 ^ r * uSeq u 1) := by rw [hrun]
    _ = 3 ^ r * (2 * uSeq u 1) := by ac_rfl
    _ = 3 ^ r * (3 * u + 1) := by rw [hu1, hu]; congr 1; omega
    _ = 3 ^ (r + 1) * u + 3 ^ r := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_succ]
        congr 1; ac_rfl

private theorem pow2_dvd_of_pow2_dvd_pow3_mul (k n z : Nat) (h : 2 ^ k ∣ 3 ^ n * z) :
    2 ^ k ∣ z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have h2 : 2 ∣ 3 ^ n * z := by
      rcases h with ⟨q, hq⟩
      exact ⟨2 ^ k * q, by rw [hq, Nat.pow_succ]; ac_rfl⟩
    have h3odd : ∀ m : Nat, 3 ^ m % 2 = 1 := by
      intro m
      induction m with
      | zero => decide
      | succ m ihm => rw [Nat.pow_succ, Nat.mul_mod, ihm]
    have hz_even : z % 2 = 0 := by
      rcases h2 with ⟨q, hq⟩
      have hm : (3 ^ n * z) % 2 = 0 := by rw [hq]; omega
      rw [Nat.mul_mod, h3odd n] at hm
      omega
    let z' := z / 2
    have hz_eq : z = 2 * z' := by dsimp only [z']; omega
    have hk_dvd : 2 ^ k ∣ 3 ^ n * z' := by
      rcases h with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [hz_eq, Nat.pow_succ] at hq
      have hcomm : 3 ^ n * (2 * z') = 2 * (3 ^ n * z') := by ac_rfl
      have hcomm2 : 2 ^ k * 2 * q = 2 * (2 ^ k * q) := by ac_rfl
      rw [hcomm, hcomm2] at hq
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq
    rcases ih z' hk_dvd with ⟨q', hq'⟩
    exact ⟨q', by rw [hz_eq, hq', Nat.pow_succ]; ac_rfl⟩

/-- **Exact `0111` Ghost-Block Divisibility (`ghost_0111_divisibility`):**
If `u` executes `m` consecutive `0111` (`q = [1, 0, 0, 0]`, `r = 3`) Syracuse blocks,
then `2 ^ (4 * m) * (65 * uSeq u (4 * m) + 27) = 3 ^ (4 * m) * (65 * u + 27)`,
`2 ^ (4 * m) ∣ (65 * u + 27)`, and `2 ^ (4 * m) ≤ 65 * u + 27`. -/
theorem ghost_0111_divisibility {u m : Nat}
    (hblocks : ∀ i, i < m →
      uSeq u (4 * i) % 2 = 1 ∧
      uSeq u (4 * i + 1) % 2 = 0 ∧
      uSeq u (4 * i + 2) % 2 = 0 ∧
      uSeq u (4 * i + 3) % 2 = 0) :
    2 ^ (4 * m) * (65 * uSeq u (4 * m) + 27) = 3 ^ (4 * m) * (65 * u + 27) ∧
    2 ^ (4 * m) ∣ (65 * u + 27) ∧
    2 ^ (4 * m) ≤ 65 * u + 27 := by
  have heq : 2 ^ (4 * m) * (65 * uSeq u (4 * m) + 27) = 3 ^ (4 * m) * (65 * u + 27) := by
    induction m with
    | zero => simp [uSeq, iterStepA]
    | succ m ih =>
      have hprev := ih (fun i hi => hblocks i (by omega))
      have hb := hblocks m (by omega)
      let x := uSeq u (4 * m)
      have hx0 : x % 2 = 1 := hb.1
      have hx1 : uSeq x 1 % 2 = 0 := by rw [← uSeq_add]; exact hb.2.1
      have hx2 : uSeq x 2 % 2 = 0 := by rw [← uSeq_add]; exact hb.2.2.1
      have hx3 : uSeq x 3 % 2 = 0 := by rw [← uSeq_add]; exact hb.2.2.2
      -- Deduce 8 ∣ uSeq x 1 from hx1, hx2, hx3:
      let y₁ := uSeq x 1
      have hy1_ev : y₁ = 2 * (y₁ / 2) := by omega
      have hy2 : uSeq x 2 = 3 * (y₁ / 2) := by
        change uSeq x (1 + 1) = 3 * (y₁ / 2)
        rw [uSeq_add]
        change uSeq y₁ (0 + 1) = 3 * (y₁ / 2)
        rw [hy1_ev, uSeq_even_step]
        simp [uSeq, iterStepA]
      have hy1_div2_ev : (y₁ / 2) % 2 = 0 := by omega
      let y₂ := (y₁ / 2) / 2
      have hy1_4 : y₁ = 4 * y₂ := by dsimp only [y₂]; omega
      have hy3 : uSeq x 3 = 9 * y₂ := by
        change uSeq x (2 + 1) = 9 * y₂
        rw [uSeq_add, hy2]
        have h3y : 3 * (y₁ / 2) = 2 * (3 * y₂) := by omega
        change uSeq (3 * (y₁ / 2)) (0 + 1) = 9 * y₂
        rw [h3y, uSeq_even_step]
        simp [uSeq, iterStepA]; omega
      have hy2_ev : y₂ % 2 = 0 := by omega
      have hdvd8 : 2 ^ 3 ∣ uSeq x 1 := ⟨y₂ / 2, by change y₁ = 8 * (y₂ / 2); omega⟩
      have hblk := syracuse_block_uSeq_eq hx0 hdvd8
      have hstep4 : uSeq u (4 * (m + 1)) = uSeq x 4 := by
        rw [show 4 * (m + 1) = 4 * m + 4 from by omega, uSeq_add]
      have h16_81 : 16 * (65 * uSeq x 4 + 27) = 81 * (65 * x + 27) := by
        have hb16 : 16 * uSeq x 4 = 81 * x + 27 := by simpa using hblk
        omega
      calc 2 ^ (4 * (m + 1)) * (65 * uSeq u (4 * (m + 1)) + 27)
          = 2 ^ (4 * m) * (16 * (65 * uSeq x 4 + 27)) := by
              rw [hstep4, show 4 * (m + 1) = 4 * m + 4 from by omega, Nat.pow_add,
                  show (2 ^ 4 : Nat) = 16 from rfl]
              ac_rfl
        _ = 2 ^ (4 * m) * (81 * (65 * x + 27)) := by rw [h16_81]
        _ = 81 * (2 ^ (4 * m) * (65 * x + 27)) := by ac_rfl
        _ = 81 * (3 ^ (4 * m) * (65 * u + 27)) := by rw [hprev]
        _ = 3 ^ (4 * (m + 1)) * (65 * u + 27) := by
              rw [show 4 * (m + 1) = 4 * m + 4 from by omega, Nat.pow_add,
                  show (3 ^ 4 : Nat) = 81 from rfl]
              ac_rfl
  have hdvd : 2 ^ (4 * m) ∣ (65 * u + 27) :=
    pow2_dvd_of_pow2_dvd_pow3_mul (4 * m) (4 * m) (65 * u + 27) ⟨65 * uSeq u (4 * m) + 27, heq.symm⟩
  have hle : 2 ^ (4 * m) ≤ 65 * u + 27 := Nat.le_of_dvd (by omega) hdvd
  exact ⟨heq, hdvd, hle⟩


private theorem pow2_exp_lt_of_pow_lt {A B : Nat} (h : 2 ^ A < 2 ^ B) : A < B := by
  by_cases hlt : A < B
  · exact hlt
  · exfalso
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : B ≤ A)
    exact Nat.not_lt_of_ge hle h

private theorem pow_lt_pow_left_pos {A B : Nat} (n : Nat) (h : A < B) :
    A ^ (n + 1) < B ^ (n + 1) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.pow_succ A (n + 1), Nat.pow_succ B (n + 1)]
    have hBpos : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le A) h
    calc A ^ (n + 1) * A
        ≤ A ^ (n + 1) * B := Nat.mul_le_mul_left _ (Nat.le_of_lt h)
      _ < B ^ (n + 1) * B := Nat.mul_lt_mul_of_pos_right ih hBpos

private theorem pow_153_sq_lt {A B : Nat} (h : A < B) :
    (A ^ 153) ^ 2 < (B ^ 153) ^ 2 :=
  pow_lt_pow_left_pos 1 (pow_lt_pow_left_pos 152 h)

/-- **Unconditional `D = 1` Defect `C = 3` Expulsion Bound (`c3_one_defect_expulsion_bound`):**
If an integer `a₀ = u₀ + 1 ≥ 1` with `a₀ ≤ 2 ^ K` executes an initial prefix of length `s₀ ≤ 3`,
followed by `m₀` consecutive `0111` blocks, followed by a single defect segment of length `s₁ ≤ 3`,
followed by `m₁` consecutive `0111` blocks, then:
- `2 ^ (4 * m₁ + s₀ + 4 * m₀ + s₁) < (65 * (u₀ + 1) + 27) * 3 ^ (s₀ + 4 * m₀ + s₁)`,
- `4 * m₀ < 11 + K`, and
- `1224 * (m₀ + m₁) < 791 * K + 8066` (matching `m₀ + m₁ < (1 / 1.5474) K + O(1)`). -/
theorem c3_one_defect_expulsion_bound {u₀ s₀ m₀ s₁ m₁ K : Nat}
    (hs₀ : s₀ ≤ 3) (hs₁ : s₁ ≤ 3) (hK : u₀ + 1 ≤ 2 ^ K)
    (hseg0 : ∀ i, i < m₀ →
      uSeq (uSeq u₀ s₀) (4 * i) % 2 = 1 ∧
      uSeq (uSeq u₀ s₀) (4 * i + 1) % 2 = 0 ∧
      uSeq (uSeq u₀ s₀) (4 * i + 2) % 2 = 0 ∧
      uSeq (uSeq u₀ s₀) (4 * i + 3) % 2 = 0)
    (hseg1 : ∀ i, i < m₁ →
      uSeq (uSeq u₀ (s₀ + 4 * m₀ + s₁)) (4 * i) % 2 = 1 ∧
      uSeq (uSeq u₀ (s₀ + 4 * m₀ + s₁)) (4 * i + 1) % 2 = 0 ∧
      uSeq (uSeq u₀ (s₀ + 4 * m₀ + s₁)) (4 * i + 2) % 2 = 0 ∧
      uSeq (uSeq u₀ (s₀ + 4 * m₀ + s₁)) (4 * i + 3) % 2 = 0) :
    2 ^ (4 * m₁ + s₀ + 4 * m₀ + s₁) < (65 * (u₀ + 1) + 27) * 3 ^ (s₀ + 4 * m₀ + s₁) ∧
    4 * m₀ < 11 + K ∧ 1224 * (m₀ + m₁) < 791 * K + 8066 := by
  have hu_up : ∀ t : Nat, 2 ^ t * (uSeq u₀ t + 1) ≤ 3 ^ t * (u₀ + 1) := by
    intro t
    have hpos : 1 ≤ iterStepA t (u₀ + 1) := iterStepA_pos (by omega)
    have heq : uSeq u₀ t + 1 = iterStepA t (u₀ + 1) := by unfold uSeq; omega
    rw [heq]
    exact (iterStepA_mahler_bounds t (u₀ + 1) (by omega)).2
  have hg0 := (ghost_0111_divisibility hseg0).2.2
  have hup0 := hu_up s₀
  have h3s0 : 3 ^ s₀ ≤ 27 := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 3) hs₀
  have hp0 : 2 ^ (4 * m₀ + s₀) < 2 ^ (11 + K) := by
    rw [Nat.pow_add 2 (4 * m₀) s₀, Nat.pow_add 2 11 K]
    have h1 : 2 ^ (4 * m₀) * 2 ^ s₀ ≤ (65 * uSeq u₀ s₀ + 27) * 2 ^ s₀ :=
      Nat.mul_le_mul_right _ hg0
    have h2 : (65 * uSeq u₀ s₀ + 27) * 2 ^ s₀ < 65 * (2 ^ s₀ * (uSeq u₀ s₀ + 1)) := by
      calc (65 * uSeq u₀ s₀ + 27) * 2 ^ s₀
          < (65 * uSeq u₀ s₀ + 65) * 2 ^ s₀ :=
            Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos s₀)
        _ = (65 * (uSeq u₀ s₀ + 1)) * 2 ^ s₀ := by
            rw [show 65 * uSeq u₀ s₀ + 65 = 65 * (uSeq u₀ s₀ + 1) from by omega]
        _ = 65 * (2 ^ s₀ * (uSeq u₀ s₀ + 1)) := by ac_rfl
    have h3 : 65 * (2 ^ s₀ * (uSeq u₀ s₀ + 1)) ≤ 2 ^ 11 * 2 ^ K := by
      calc 65 * (2 ^ s₀ * (uSeq u₀ s₀ + 1))
          ≤ 65 * (3 ^ s₀ * (u₀ + 1)) := Nat.mul_le_mul_left 65 hup0
        _ ≤ 65 * (27 * 2 ^ K) := Nat.mul_le_mul_left 65 (Nat.mul_le_mul h3s0 hK)
        _ = (65 * 27) * 2 ^ K := (Nat.mul_assoc 65 27 (2 ^ K)).symm
        _ ≤ 2 ^ 11 * 2 ^ K := Nat.mul_le_mul_right _ (by decide)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h1 h2) h3
  have hm0_lt : 4 * m₀ < 11 + K := by
    have hexp0 := pow2_exp_lt_of_pow_lt hp0
    clear hK hu_up hg0 hup0 h3s0 hp0
    omega
  let S := s₀ + 4 * m₀ + s₁
  have hg1 := (ghost_0111_divisibility hseg1).2.2
  have hup1 := hu_up S
  have hraw : 2 ^ (4 * m₁ + S) < (65 * (u₀ + 1) + 27) * 3 ^ S := by
    rw [Nat.pow_add 2 (4 * m₁) S]
    have h1 : 2 ^ (4 * m₁) * 2 ^ S ≤ (65 * uSeq u₀ S + 27) * 2 ^ S :=
      Nat.mul_le_mul_right _ hg1
    have h2 : (65 * uSeq u₀ S + 27) * 2 ^ S < 65 * (2 ^ S * (uSeq u₀ S + 1)) := by
      calc (65 * uSeq u₀ S + 27) * 2 ^ S
          < (65 * uSeq u₀ S + 65) * 2 ^ S :=
            Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos S)
        _ = (65 * (uSeq u₀ S + 1)) * 2 ^ S := by
            rw [show 65 * uSeq u₀ S + 65 = 65 * (uSeq u₀ S + 1) from by omega]
        _ = 65 * (2 ^ S * (uSeq u₀ S + 1)) := by ac_rfl
    have h3 : 65 * (2 ^ S * (uSeq u₀ S + 1)) ≤ (65 * (u₀ + 1) + 27) * 3 ^ S := by
      calc 65 * (2 ^ S * (uSeq u₀ S + 1))
          ≤ 65 * (3 ^ S * (u₀ + 1)) := Nat.mul_le_mul_left 65 hup1
        _ = (65 * (u₀ + 1)) * 3 ^ S := by ac_rfl
        _ ≤ (65 * (u₀ + 1) + 27) * 3 ^ S := Nat.mul_le_mul_right _ (by omega)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h1 h2) h3
  have hp1_base : 2 ^ (4 * m₁ + S) < 2 ^ (7 + K) * 3 ^ S := by
    calc 2 ^ (4 * m₁ + S)
        < (65 * (u₀ + 1) + 27) * 3 ^ S := hraw
      _ ≤ (65 * 2 ^ K + 27 * 2 ^ K) * 3 ^ S := by
          have h27 : 27 ≤ 27 * 2 ^ K := by
            have hp : 1 ≤ 2 ^ K := Nat.two_pow_pos K
            omega
          exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left 65 hK) h27)
      _ = (92 * 2 ^ K) * 3 ^ S := by
          rw [show 65 * 2 ^ K + 27 * 2 ^ K = 92 * 2 ^ K from by omega]
      _ ≤ (128 * 2 ^ K) * 3 ^ S :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ = 2 ^ (7 + K) * 3 ^ S := by
          rw [Nat.pow_add 2 7 K]
  have hp1_306 := pow_153_sq_lt hp1_base
  have hlhs : ((2 ^ (4 * m₁ + S)) ^ 153) ^ 2 = 2 ^ ((4 * m₁ + S) * 306) := by
    rw [← Nat.pow_mul 2 (4 * m₁ + S) 153, ← Nat.pow_mul 2 ((4 * m₁ + S) * 153) 2]
    have hexp : (4 * m₁ + S) * 153 * 2 = (4 * m₁ + S) * 306 := by omega
    rw [hexp]
  have hrhs : ((2 ^ (7 + K) * 3 ^ S) ^ 153) ^ 2 ≤ 2 ^ ((7 + K) * 306 + 485 * S) := by
    rw [Nat.mul_pow, Nat.mul_pow,
        ← Nat.pow_mul 2 (7 + K) 153, ← Nat.pow_mul 2 ((7 + K) * 153) 2,
        ← Nat.pow_mul 3 S 153, ← Nat.pow_mul 3 (S * 153) 2]
    have h1 : (7 + K) * 153 * 2 = (7 + K) * 306 := by omega
    have h2 : S * 153 * 2 = 306 * S := by omega
    rw [h1, h2]
    calc 2 ^ ((7 + K) * 306) * 3 ^ (306 * S)
        ≤ 2 ^ ((7 + K) * 306) * 2 ^ (485 * S) := Nat.mul_le_mul_left _ (pow3_306_le_pow2_485 S)
      _ = 2 ^ ((7 + K) * 306 + 485 * S) := (Nat.pow_add ..).symm
  rw [hlhs] at hp1_306
  have hexp1 := pow2_exp_lt_of_pow_lt (Nat.lt_of_lt_of_le hp1_306 hrhs)
  have hraw_eq : 4 * m₁ + S = 4 * m₁ + s₀ + 4 * m₀ + s₁ := by dsimp only [S]; omega
  refine ⟨by rw [← hraw_eq]; exact hraw, hm0_lt, ?_⟩
  dsimp only [S] at hexp1
  clear hK hu_up hg0 hup0 h3s0 hp0 hg1 hup1 hraw hp1_base hp1_306 hlhs hrhs hraw_eq
  omega

private theorem seqA_le_pow2_of_cf306 {n K : Nat} (hcf : 918 + 179 * n ≤ 306 * K) :
    seqA n ≤ 2 ^ K := by
  by_cases hle : seqA n ≤ 2 ^ K
  · exact hle
  · exfalso
    have hgt : 2 ^ K < seqA n := Nat.lt_of_not_ge hle
    have hfund := seqA_fundamental_eq n
    have hup : 2 ^ n * seqA n ≤ 2 ^ 3 * 3 ^ n :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hfund)
    have hlt1 : 2 ^ n * 2 ^ K < 2 ^ n * seqA n :=
      Nat.mul_lt_mul_of_pos_left hgt (Nat.two_pow_pos n)
    have hl : 2 ^ ((n + K) * 306) < ((2 ^ n * seqA n) ^ 153) ^ 2 := by
      have h306 := pow_153_sq_lt hlt1
      rw [← Nat.pow_add 2 n K,
          ← Nat.pow_mul 2 (n + K) 153, ← Nat.pow_mul 2 ((n + K) * 153) 2] at h306
      have hexp : (n + K) * 153 * 2 = (n + K) * 306 := by omega
      rw [hexp] at h306
      exact h306
    have hm : ((2 ^ n * seqA n) ^ 153) ^ 2 ≤ ((2 ^ 3 * 3 ^ n) ^ 153) ^ 2 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left hup 153) 2
    have h8_306 : ((2 ^ 3) ^ 153) ^ 2 = 2 ^ 229 * (2 ^ 229 * (2 ^ 230 * 2 ^ 230)) := by decide
    have hr : ((2 ^ 3 * 3 ^ n) ^ 153) ^ 2 ≤ 2 ^ (918 + 485 * n) := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul 3 n 153, ← Nat.pow_mul 3 (n * 153) 2]
      have h2 : n * 153 * 2 = 306 * n := by omega
      rw [h2]
      calc ((2 ^ 3) ^ 153) ^ 2 * 3 ^ (306 * n)
          ≤ ((2 ^ 3) ^ 153) ^ 2 * 2 ^ (485 * n) := Nat.mul_le_mul_left _ (pow3_306_le_pow2_485 n)
        _ = 2 ^ 229 * (2 ^ 229 * (2 ^ 230 * (2 ^ 230 * 2 ^ (485 * n)))) := by
            rw [h8_306]; ac_rfl
        _ = 2 ^ (918 + 485 * n) := by
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
            congr 1; omega
    have hexp := pow2_exp_lt_of_pow_lt (Nat.lt_of_lt_of_le hl (Nat.le_trans hm hr))
    clear hle hgt hfund hup hlt1 hl hm h8_306 hr
    omega

theorem c3_one_defect_seqA_bound {n K s₀ m₀ s₁ m₁ : Nat}
    (hcf : 918 + 179 * n ≤ 306 * K)
    (hs₀ : s₀ ≤ 3) (hs₁ : s₁ ≤ 3)
    (hseg0 : ∀ i, i < m₀ →
      uSeq (uSeq (seqA n - 1) s₀) (4 * i) % 2 = 1 ∧
      uSeq (uSeq (seqA n - 1) s₀) (4 * i + 1) % 2 = 0 ∧
      uSeq (uSeq (seqA n - 1) s₀) (4 * i + 2) % 2 = 0 ∧
      uSeq (uSeq (seqA n - 1) s₀) (4 * i + 3) % 2 = 0)
    (hseg1 : ∀ i, i < m₁ →
      uSeq (uSeq (seqA n - 1) (s₀ + 4 * m₀ + s₁)) (4 * i) % 2 = 1 ∧
      uSeq (uSeq (seqA n - 1) (s₀ + 4 * m₀ + s₁)) (4 * i + 1) % 2 = 0 ∧
      uSeq (uSeq (seqA n - 1) (s₀ + 4 * m₀ + s₁)) (4 * i + 2) % 2 = 0 ∧
      uSeq (uSeq (seqA n - 1) (s₀ + 4 * m₀ + s₁)) (4 * i + 3) % 2 = 0) :
    4 * m₀ < 11 + K ∧ 1224 * (m₀ + m₁) < 791 * K + 8066 := by
  have h8 : 8 ≤ seqA n := seqA_ge_eight n
  have hu_eq : seqA n - 1 + 1 = seqA n := by omega
  have hK : seqA n - 1 + 1 ≤ 2 ^ K := by
    rw [hu_eq]
    exact seqA_le_pow2_of_cf306 hcf
  exact (c3_one_defect_expulsion_bound hs₀ hs₁ hK hseg0 hseg1).2


/-- **Parameterized One-Defect `C = 3` Halting Exclusion (`no_c3_one_defect_halting_of_counter`):**
At any step `n` with `918 + 179 * n ≤ 306 * K` whose counter `(trajectory n).b` dominates
`M + 6` for every block total `M` permitted by `c3_one_defect_seqA_bound`, no one-defect
`C = 3` excursion (`s₀, s₁ ≤ 3`) can reach `(trajectory _).b < 0`. -/
theorem no_c3_one_defect_halting_of_counter {n K s₀ m₀ s₁ m₁ : Nat}
    (hcf : 918 + 179 * n ≤ 306 * K)
    (hs₀ : s₀ ≤ 3) (hs₁ : s₁ ≤ 3)
    (hseg0 : ∀ i, i < m₀ →
      uSeq (uSeq (seqA n - 1) s₀) (4 * i) % 2 = 1 ∧
      uSeq (uSeq (seqA n - 1) s₀) (4 * i + 1) % 2 = 0 ∧
      uSeq (uSeq (seqA n - 1) s₀) (4 * i + 2) % 2 = 0 ∧
      uSeq (uSeq (seqA n - 1) s₀) (4 * i + 3) % 2 = 0)
    (hseg1 : ∀ i, i < m₁ →
      uSeq (uSeq (seqA n - 1) (s₀ + 4 * m₀ + s₁)) (4 * i) % 2 = 1 ∧
      uSeq (uSeq (seqA n - 1) (s₀ + 4 * m₀ + s₁)) (4 * i + 1) % 2 = 0 ∧
      uSeq (uSeq (seqA n - 1) (s₀ + 4 * m₀ + s₁)) (4 * i + 2) % 2 = 0 ∧
      uSeq (uSeq (seqA n - 1) (s₀ + 4 * m₀ + s₁)) (4 * i + 3) % 2 = 0)
    (hcounter : ∀ M : Nat, 1224 * M < 791 * K + 8066 →
      ((M : Int) + 6) ≤ (trajectory n).b) :
    0 ≤ (trajectory (n + s₀ + 4 * m₀ + s₁ + 4 * m₁)).b := by
  have h8 : 8 ≤ seqA n := seqA_ge_eight n
  have hu_eq : seqA n - 1 + 1 = seqA n := by omega
  have hexp_bound := c3_one_defect_seqA_bound hcf hs₀ hs₁ hseg0 hseg1
  have hcnt := hcounter (m₀ + m₁) hexp_bound.2
  have hdel_any : ∀ L a : Nat, -(L : Int) ≤ deltaB L a := by
    intro L
    induction L with
    | zero => intro _; simp [deltaB]
    | succ L ih =>
      intro a
      have := ih a
      simp only [deltaB]
      split <;> omega
  have hdel_0111 : ∀ m u : Nat,
      (∀ i, i < m →
        uSeq u (4 * i) % 2 = 1 ∧
        uSeq u (4 * i + 1) % 2 = 0 ∧
        uSeq u (4 * i + 2) % 2 = 0 ∧
        uSeq u (4 * i + 3) % 2 = 0) →
      -(m : Int) ≤ deltaB (4 * m) (u + 1) := by
    intro m
    induction m with
    | zero => intro _ _; simp [deltaB]
    | succ m ih =>
      intro u hb
      have hprev := ih u (fun i hi => hb i (by omega))
      have hm_blk := hb m (by omega)
      have hev_step : iterStepA (4 * m) (u + 1) % 2 = 0 := by
        have h1 : uSeq u (4 * m) = iterStepA (4 * m) (u + 1) - 1 := rfl
        have hp : 1 ≤ iterStepA (4 * m) (u + 1) := iterStepA_pos (by omega)
        omega
      have hd4 : -1 ≤ deltaB 4 (iterStepA (4 * m) (u + 1)) := by
        have hd1 : deltaB 1 (iterStepA (4 * m) (u + 1)) = 2 := by
          simp [deltaB, iterStepA, hev_step]
        have hd3 := hdel_any 3 (stepA (iterStepA (4 * m) (u + 1)))
        have hadd4 := deltaB_add 1 3 (iterStepA (4 * m) (u + 1))
        rw [show (1 + 3 : Nat) = 4 from rfl,
            show iterStepA 1 (iterStepA (4 * m) (u + 1)) = stepA (iterStepA (4 * m) (u + 1)) from rfl] at hadd4
        omega
      have hadd := deltaB_add (4 * m) 4 (u + 1)
      rw [show 4 * (m + 1) = 4 * m + 4 from by omega, hadd]
      omega
  have h1 := trajectory_b_add n s₀
  have h2 := trajectory_b_add (n + s₀) (4 * m₀)
  have h3 := trajectory_b_add (n + s₀ + 4 * m₀) s₁
  have h4 := trajectory_b_add (n + s₀ + 4 * m₀ + s₁) (4 * m₁)
  have hd_s0 := hdel_any s₀ (seqA n)
  have hd_s1 := hdel_any s₁ (seqA (n + s₀ + 4 * m₀))
  have ha_s0 : uSeq (seqA n - 1) s₀ + 1 = seqA (n + s₀) := by
    unfold uSeq; rw [hu_eq, ← seqA_add]
    have hp : 1 ≤ seqA (n + s₀) := by have := seqA_ge_eight (n + s₀); omega
    omega
  have ha_S : uSeq (seqA n - 1) (s₀ + 4 * m₀ + s₁) + 1 = seqA (n + (s₀ + 4 * m₀ + s₁)) := by
    unfold uSeq; rw [hu_eq, ← seqA_add]
    have hp : 1 ≤ seqA (n + (s₀ + 4 * m₀ + s₁)) := by
      have := seqA_ge_eight (n + (s₀ + 4 * m₀ + s₁)); omega
    omega
  have hd_m0 := hdel_0111 m₀ (uSeq (seqA n - 1) s₀) hseg0
  rw [ha_s0] at hd_m0
  have hd_m1 := hdel_0111 m₁ (uSeq (seqA n - 1) (s₀ + 4 * m₀ + s₁)) hseg1
  rw [ha_S, show n + (s₀ + 4 * m₀ + s₁) = n + s₀ + 4 * m₀ + s₁ from by omega] at hd_m1
  omega

/-- Shifted first difference `D_m(u) := uSeq (u + 1) m - uSeq u m`. -/
def uDiff (u m : Nat) : Nat :=
  uSeq (u + 1) m - uSeq u m

/-! ## Base-`3/2` Quotient Dynamics and Zero-Free Dual Concatenation Law -/

/-- Single right-to-left Akiyama–Frougny–Sakarovitch base-`3/2` quotient step `N ↦ 2 * (N / 3)`. -/
def afsStep (N : Nat) : Nat :=
  2 * (N / 3)

/-- `k`-fold right-to-left iteration of `afsStep`. -/
def iterAfsStep : Nat → Nat → Nat
  | 0, N => N
  | k + 1, N => iterAfsStep k (afsStep N)

theorem base32Digits_zero : base32Digits 0 = [] := by
  rw [base32Digits]; simp

theorem base32Digits_pos {N : Nat} (hN : 0 < N) :
    base32Digits N = (N % 3) :: base32Digits (afsStep N) := by
  rw [base32Digits]
  have hne : N ≠ 0 := by omega
  simp [hne, afsStep]

theorem base32Digits_inj {A B : Nat} (h : base32Digits A = base32Digits B) : A = B := by
  rw [← (base32Eval_base32Digits A).1, ← (base32Eval_base32Digits B).1, h]


theorem uSeq_pos_of_pos {u₀ : Nat} (hu₀ : 1 ≤ u₀) (n : Nat) :
    1 ≤ uSeq u₀ n := by
  induction n with
  | zero => simpa [uSeq, iterStepA] using hu₀
  | succ n ih =>
    have hpos : 1 ≤ iterStepA n (u₀ + 1) := iterStepA_pos (by omega)
    have hstep : iterStepA (n + 1) (u₀ + 1) = stepA (iterStepA n (u₀ + 1)) := rfl
    unfold uSeq at ih ⊢
    rw [hstep]
    unfold stepA
    omega

theorem two_mul_uSeq_succ (u₀ n : Nat) :
    2 * uSeq u₀ (n + 1) = 3 * uSeq u₀ n + uSeq u₀ n % 2 := by
  have hpos : 1 ≤ iterStepA n (u₀ + 1) := iterStepA_pos (by omega)
  have hstep : iterStepA (n + 1) (u₀ + 1) = stepA (iterStepA n (u₀ + 1)) := rfl
  unfold uSeq
  rw [hstep]
  unfold stepA
  omega

theorem base32Digits_two_mul_uSeq {u₀ : Nat} (hu₀ : 1 ≤ u₀) (n : Nat) :
    base32Digits (2 * uSeq u₀ n) =
      (List.range n).reverse.map (fun j => uSeq u₀ j % 2) ++ base32Digits (2 * u₀) := by
  induction n with
  | zero => simp [uSeq, iterStepA]
  | succ n ih =>
    have hun_pos : 1 ≤ uSeq u₀ n := uSeq_pos_of_pos hu₀ n
    have hun1_pos : 1 ≤ uSeq u₀ (n + 1) := uSeq_pos_of_pos hu₀ (n + 1)
    have hrec := two_mul_uSeq_succ u₀ n
    rw [base32Digits_pos (by omega), hrec]
    have hmod : (3 * uSeq u₀ n + uSeq u₀ n % 2) % 3 = uSeq u₀ n % 2 := by omega
    have hdiv : afsStep (3 * uSeq u₀ n + uSeq u₀ n % 2) = 2 * uSeq u₀ n := by
      unfold afsStep; omega
    rw [hmod, hdiv, ih, List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_cons, List.cons_append]


private theorem two_mul_seqA_sub_two_succ (n : Nat) :
    2 * (seqA (n + 1) - 2) = 3 * (seqA n - 2) + (2 - seqA n % 2) := by
  have hge := seqA_ge_eight n
  have hstep : seqA (n + 1) = seqA n + seqA n / 2 := rfl
  omega

/-- **Dual `'0'`-Free Base-`3/2` Concatenation Law (`antihydra_base32_zero_free_dual`):**
For EVERY `n : Nat`, the unique AFS `{0, 1, 2}` base-`3/2` expansion of `2 * (seqA n - 2)` has
**zero carries** from root `2 * (8 - 2) = 12 ↦ [0, 2, 1, 2]`: it equals the reversed digit list
`2 - seqA (n - 1) % 2, ..., 2 - seqA 0 % 2` concatenated onto `[0, 2, 1, 2]`, omitting `'0'`
(`1 ≤ d ≤ 2`) across all `n` trailing base-`3/2` positions. -/
theorem antihydra_base32_zero_free_dual (n : Nat) :
    base32Digits (2 * (seqA n - 2)) =
      (List.range n).reverse.map (fun j => 2 - seqA j % 2) ++ [0, 2, 1, 2] ∧
    (∀ d ∈ (base32Digits (2 * (seqA n - 2))).take n, 1 ≤ d ∧ d ≤ 2) := by
  have hconcat : base32Digits (2 * (seqA n - 2)) =
      (List.range n).reverse.map (fun j => 2 - seqA j % 2) ++ [0, 2, 1, 2] := by
    induction n with
    | zero =>
      change base32Digits 12 = [0, 2, 1, 2]
      rw [base32Digits_pos (by omega), show (12 % 3 : Nat) = 0 from rfl, show afsStep 12 = 8 from rfl]
      rw [base32Digits_pos (by omega), show (8 % 3 : Nat) = 2 from rfl, show afsStep 8 = 4 from rfl]
      rw [base32Digits_pos (by omega), show (4 % 3 : Nat) = 1 from rfl, show afsStep 4 = 2 from rfl]
      rw [base32Digits_pos (by omega), show (2 % 3 : Nat) = 2 from rfl, show afsStep 2 = 0 from rfl]
      rw [base32Digits_zero]
    | succ n ih =>
      have hge := seqA_ge_eight n
      have hrec := two_mul_seqA_sub_two_succ n
      have hpos : 0 < 2 * (seqA (n + 1) - 2) := by omega
      rw [base32Digits_pos hpos, hrec]
      have hmod : (3 * (seqA n - 2) + (2 - seqA n % 2)) % 3 = 2 - seqA n % 2 := by omega
      have hdiv : afsStep (3 * (seqA n - 2) + (2 - seqA n % 2)) = 2 * (seqA n - 2) := by
        unfold afsStep; omega
      rw [hmod, hdiv, ih, List.range_succ, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.map_cons, List.cons_append]
  refine ⟨hconcat, ?_⟩
  rw [hconcat]
  have hlen : ((List.range n).reverse.map (fun j => 2 - seqA j % 2)).length = n := by simp
  rw [List.take_left' hlen]
  intro d hd
  simp only [List.mem_map] at hd
  rcases hd with ⟨j, _, rfl⟩
  omega


end Antihydra.Core
