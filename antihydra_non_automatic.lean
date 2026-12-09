import antihydra_core

/-!
# Non-Automaticity and Bi-Place Mahler Structure of Antihydra and Rational Ceiling/Floor Orbits

Positive structural formalization for the Antihydra parity word `p_n = seqA n % 2` (`a_0 = 8`),
the Odlyzko–Wilf shifted dual `q_n = (seqA n - 1) % 2 = 1 - p_n` (`u_0 = 7`), the minimal
base-`3/2` word `g_{3/2}` (`u_0 = 1`, OEIS A061419), and all non-stationary coprime rational
ceiling and floor orbits (`1 < q < p`, `gcd(p, q) = 1`).

Developed in pure zero-Mathlib Lean 4 (`v4.36.0`) using exclusively standard kernel foundations
(`propext`, `Classical.choice`, `Quot.sound`), with zero escape hatches or extra postulates.

## Structure of This File
- **Part A (100% Unconditional):** Exact finite-horizon `r`-adic telescoping identities
  (`Q_r(q/p) = -p u_0` for ceiling orbits, `V_r(q/p) = +p a_0` for floor orbits), sharp
  Archimedean sign separation (`Q_2(2/3) = -21 < 0 < Q_∞(2/3) < 3` for Antihydra;
  `V_∞(q/p) < p a_0 = V_r(q/p)` above the exact threshold `(p - q) a_0 > q - 1`), and exact
  modulo-`m` remainder recovery (`v_n = (p a_n - q a_{n+1}) mod m` for all `m ≥ q`).
- **Part B (100% Unconditional):** Bugeaud–Kim repetition lower bound, prefix-stammering bounds,
  `C`-linear-recurrence expulsion (`C < log 2 / log(3/2)`), rationality and ultimate-periodicity
  expulsion (`t = 1`) for all non-stationary coprime `(p, q)` orbits, and a self-contained
  elementary rank-`2` `2`-adic Mahler lifting theorem ruling out every rank-`≤ 2` `M_k`-Mahler
  system for Antihydra, `g_{3/2}`, and every `(3, 2)` ceiling/floor orbit.
- **Part C (Conditional Reduction from `RAdicMahlerLifting : Prop`, Zero Axioms):**
  Clean definition of the one-variable `r`-adic linear-relation lifting theorem
  `RAdicMahlerLifting : Prop` and Becker's `k`-regular basis reduction
  `KRegularBasisReduction : Prop` (both proved analytically and algebraically in the companion
  monograph `non_automaticity_proof.md`), together with kernel-verified reductions to
  Bi-Place Value Equality and full non-`k`-regularity / non-`k`-automaticity (for all `k ≥ 2`)
  of Antihydra, `g_{3/2}`, every non-stationary coprime `(p, q)` orbit, and `(a_n mod m)_{n ≥ 0}`
  for every `m ≥ q` (every `m ≥ 2` for Antihydra).

## Provenance & Attribution
- **Prior / Classical Foundations:** Antihydra Turing machine and arithmetic map `stepA`/`stepB`
  (BBChallenge / `mxdys` / Racheline); shifted `Z`-numbers `K(u_0)` (Odlyzko–Wilf 1991);
  rational base-`3/2` numeration and `g_{3/2}` (Akiyama–Frougny–Sakarovitch 2008); complexity
  lower bound `P(w, n) > 1.7095 n` (Dubickas 2009); repetition function `r(L, p)` (Bugeaud–Kim
  2019); polynomial-matrix Mahler systems for `k`-regular series (Becker 1994); relation-matrix
  Mahler lifting architecture (Adamczewski–Faverjon, `arXiv:2210.14528` / *C. R. Math.* 2023);
  concurrent work on multivariate Mahler lifting (Enzo Brechler, `arXiv:2607.24877`, July 2026).
- **Direct Attribution for the `2`-Adic Value `Q_2(2/3) = -3 u_0`:** Ralf Stephan
  (`arXiv:2609.19007`, Sept 2026, Proposition 6.1) proved and Lean-formalized the `2`-adic
  evaluation `∑_{j ≥ 0} w_{n+j} (2/3)^j = -3 x_n` for ceiling orbits `x_{n+1} = ⌈(3/2) x_n⌉`,
  while leaving non-automaticity conditional on the algebraicity of `K(x_0)`.
- **Original Contributions Here:** Combining the `r`-adic identity with strict bi-place
  separation (`W_r(q/p) ≠ W_∞(q/p)`), self-contained elementary rank-`2` `2`-adic Mahler lifting
  in zero-Mathlib Lean 4, generalized `(p, q)` floor/ceiling thresholds and modulo-`m` recovery
  closure, and the complete algebraic reduction from `RAdicMahlerLifting` to unconditional
  non-`k`-automaticity and non-`k`-regularity across all `k ≥ 2` and `m ≥ q`.
-/

namespace Antihydra.NonAutomaticity

open Antihydra
open Antihydra.Core

/-!
================================================================================
PART A — EXACT BI-PLACE IDENTITIES, SIGN SEPARATION, AND MOD-m RECOVERY
(100% Unconditional)
================================================================================
-/

/-! ### A.1 General Coprime Rational Ceiling and Floor Orbits -/

/-- Single step of the rational ceiling map `u ↦ ⌈(p / q) · u⌉`. -/
def ceilStep (p q u : Nat) : Nat :=
  (p * u + (q - 1)) / q

/-- Rational ceiling orbit `u_{n+1} = ⌈(p / q) · u_n⌉` starting at `u₀`. -/
def ceilOrbit (p q u₀ : Nat) : Nat → Nat
  | 0 => u₀
  | n + 1 => ceilStep p q (ceilOrbit p q u₀ n)

/-- Ceiling remainder word `w_n = q · u_{n+1} - p · u_n ∈ {0, ..., q - 1}`. -/
def ceilRem (p q u₀ n : Nat) : Nat :=
  q * ceilOrbit p q u₀ (n + 1) - p * ceilOrbit p q u₀ n

/-- Single step of the rational floor map `a ↦ ⌊(p / q) · a⌋`. -/
def floorStep (p q a : Nat) : Nat :=
  (p * a) / q

/-- Rational floor orbit `a_{n+1} = ⌊(p / q) · a_n⌋` starting at `a₀`. -/
def floorOrbit (p q a₀ : Nat) : Nat → Nat
  | 0 => a₀
  | n + 1 => floorStep p q (floorOrbit p q a₀ n)

/-- Floor remainder word `v_n = p · a_n - q · a_{n+1} ∈ {0, ..., q - 1}`. -/
def floorRem (p q a₀ n : Nat) : Nat :=
  p * floorOrbit p q a₀ n - q * floorOrbit p q a₀ (n + 1)

/-- Arithmetic enclosure for a single ceiling step: `p u ≤ q ⌈(p/q) u⌉ < p u + q`. -/
theorem ceilStep_bounds (p q u : Nat) (hq : 1 ≤ q) :
    p * u ≤ q * ceilStep p q u ∧ q * ceilStep p q u < p * u + q := by
  unfold ceilStep
  have hdiv := Nat.div_add_mod (p * u + (q - 1)) q
  have hmod := Nat.mod_lt (p * u + (q - 1)) (by omega : 0 < q)
  omega

/-- Every ceiling remainder lies strictly below `q`. -/
theorem ceilRem_lt (p q u₀ n : Nat) (hq : 1 ≤ q) :
    ceilRem p q u₀ n < q := by
  unfold ceilRem
  have ⟨hlo, hhi⟩ := ceilStep_bounds p q (ceilOrbit p q u₀ n) hq
  change q * ceilStep p q (ceilOrbit p q u₀ n) - p * ceilOrbit p q u₀ n < q
  omega

/-- Exact linear recurrence `q · u_{n+1} = p · u_n + w_n` for ceiling orbits. -/
theorem ceilOrbit_rec (p q u₀ n : Nat) (hq : 1 ≤ q) :
    q * ceilOrbit p q u₀ (n + 1) = p * ceilOrbit p q u₀ n + ceilRem p q u₀ n := by
  unfold ceilRem
  have ⟨hlo, _⟩ := ceilStep_bounds p q (ceilOrbit p q u₀ n) hq
  change q * ceilStep p q (ceilOrbit p q u₀ n) =
    p * ceilOrbit p q u₀ n + (q * ceilStep p q (ceilOrbit p q u₀ n) - p * ceilOrbit p q u₀ n)
  omega

/-- Every floor remainder lies strictly below `q`. -/
theorem floorRem_lt (p q a₀ n : Nat) (hq : 1 ≤ q) :
    floorRem p q a₀ n < q := by
  unfold floorRem
  change p * floorOrbit p q a₀ n - q * ((p * floorOrbit p q a₀ n) / q) < q
  have hdiv := Nat.div_add_mod (p * floorOrbit p q a₀ n) q
  have hmod := Nat.mod_lt (p * floorOrbit p q a₀ n) (by omega : 0 < q)
  omega

/-- Exact linear recurrence `q · a_{n+1} + v_n = p · a_n` for floor orbits. -/
theorem floorOrbit_rec (p q a₀ n : Nat) :
    q * floorOrbit p q a₀ (n + 1) + floorRem p q a₀ n = p * floorOrbit p q a₀ n := by
  unfold floorRem
  change q * ((p * floorOrbit p q a₀ n) / q) +
    (p * floorOrbit p q a₀ n - q * ((p * floorOrbit p q a₀ n) / q)) = p * floorOrbit p q a₀ n
  have hdiv := Nat.div_add_mod (p * floorOrbit p q a₀ n) q
  omega

/-- Specialization `(p, q) = (3, 2)`: the ceiling orbit coincides identically with `uSeq`. -/
theorem ceilOrbit_3_2_eq_uSeq (u₀ n : Nat) :
    ceilOrbit 3 2 u₀ n = uSeq u₀ n := by
  induction n with
  | zero =>
    simp [ceilOrbit, uSeq, iterStepA]
  | succ n ih =>
    rw [ceilOrbit, ih, uSeq_succ]
    unfold ceilStep
    omega

/-- Specialization `(p, q) = (3, 2)`: the ceiling remainder equals `u_n mod 2`. -/
theorem ceilRem_3_2_eq_mod2 (u₀ n : Nat) :
    ceilRem 3 2 u₀ n = uSeq u₀ n % 2 := by
  have hrec := ceilOrbit_rec 3 2 u₀ n (by decide)
  rw [ceilOrbit_3_2_eq_uSeq, ceilOrbit_3_2_eq_uSeq] at hrec
  have hu := two_mul_uSeq_succ u₀ n
  omega

/-- Specialization `(p, q) = (3, 2)`: the floor orbit coincides identically with `iterStepA`. -/
theorem floorOrbit_3_2_eq_iterStepA (a₀ n : Nat) :
    floorOrbit 3 2 a₀ n = iterStepA n a₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [floorOrbit, floorStep, iterStepA, stepA, ih]
    omega

/-- Specialization to Antihydra (`a₀ = 8`): `floorOrbit 3 2 8 n = seqA n`. -/
theorem floorOrbit_3_2_8_eq_seqA (n : Nat) :
    floorOrbit 3 2 8 n = seqA n := by
  rw [floorOrbit_3_2_eq_iterStepA, seqA_eq_iterStepA]

/-- Specialization `(p, q) = (3, 2)`: the floor remainder equals `iterStepA n a₀ % 2`. -/
theorem floorRem_3_2_eq_mod2 (a₀ n : Nat) :
    floorRem 3 2 a₀ n = iterStepA n a₀ % 2 := by
  have hrec := floorOrbit_rec 3 2 a₀ n
  rw [floorOrbit_3_2_eq_iterStepA, floorOrbit_3_2_eq_iterStepA] at hrec
  have hstep := two_mul_stepA_add_mod (iterStepA n a₀)
  change 2 * stepA (iterStepA n a₀) + floorRem 3 2 a₀ n = 3 * iterStepA n a₀ at hrec
  omega

/-- For Antihydra (`a₀ = 8`, `u₀ = 7`), `uSeq 7 n = seqA n - 1` and `ceilRem 3 2 7 n = 1 - seqA n % 2`. -/
theorem antihydra_uSeq_and_dual_parity (n : Nat) :
    uSeq 7 n = seqA n - 1 ∧ ceilRem 3 2 7 n = 1 - seqA n % 2 := by
  have hu : uSeq 7 n = seqA n - 1 := by
    simp [uSeq, seqA_eq_iterStepA]
  have h8 : 8 ≤ seqA n := seqA_ge_eight n
  refine ⟨hu, ?_⟩
  rw [ceilRem_3_2_eq_mod2, hu]
  omega

/-! ### A.2 Exact Scaled Partial Sums, `r`-Adic Telescoping, and Archimedean Sign Separation -/

/-- Exact integer scaled partial sum
`scaledPartialSum c q p N = ∑_{n=0}^{N-1} c(n) · q^n · p^{N - 1 - n}`
(so for `N ≥ 1`, `scaledPartialSum c q p N / p^{N - 1} = ∑_{n=0}^{N-1} c(n) · (q / p)^n`). -/
def scaledPartialSum (c : Nat → Int) (q p : Nat) : Nat → Int
  | 0 => 0
  | N + 1 => (p : Int) * scaledPartialSum c q p N + c N * (q : Int) ^ N

/-- Helper: `scaledPartialSum` is linear in the sequence `c`. -/
theorem scaledPartialSum_add (c₁ c₂ : Nat → Int) (q p N : Nat) :
    scaledPartialSum (fun n => c₁ n + c₂ n) q p N =
      scaledPartialSum c₁ q p N + scaledPartialSum c₂ q p N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [scaledPartialSum, ih]
    have hmul : (p : Int) * (scaledPartialSum c₁ q p N + scaledPartialSum c₂ q p N) =
        (p : Int) * scaledPartialSum c₁ q p N + (p : Int) * scaledPartialSum c₂ q p N :=
      Int.mul_add ..
    have hadd : (c₁ N + c₂ N) * (q : Int) ^ N = c₁ N * (q : Int) ^ N + c₂ N * (q : Int) ^ N :=
      Int.add_mul ..
    omega

/-- Helper: `scaledPartialSum` scales homogeneously by any integer scalar `α`. -/
theorem scaledPartialSum_const_mul (α : Int) (c : Nat → Int) (q p N : Nat) :
    scaledPartialSum (fun n => α * c n) q p N = α * scaledPartialSum c q p N := by
  induction N with
  | zero => simp [scaledPartialSum]
  | succ N ih =>
    simp only [scaledPartialSum, ih]
    rw [Int.mul_add]
    have h1 : (p : Int) * (α * scaledPartialSum c q p N) = α * ((p : Int) * scaledPartialSum c q p N) := by ac_rfl
    have h2 : α * c N * (q : Int) ^ N = α * (c N * (q : Int) ^ N) := by ac_rfl
    omega

/-- Helper: `scaledPartialSum` of the unit power series `(1, 0, 0, ...)` is `p^{N - 1}`. -/
theorem scaledPartialSum_oneSeries (q p N : Nat) :
    scaledPartialSum (fun n => if n = 0 then (1 : Int) else 0) q p (N + 1) = (p : Int) ^ N := by
  induction N with
  | zero => simp [scaledPartialSum]
  | succ N ih =>
    have hstep : scaledPartialSum (fun n => if n = 0 then (1 : Int) else 0) q p (N + 2) =
        (p : Int) * scaledPartialSum (fun n => if n = 0 then (1 : Int) else 0) q p (N + 1) +
        (if N + 1 = 0 then (1 : Int) else 0) * (q : Int) ^ (N + 1) := rfl
    rw [hstep, ih]
    have hne : N + 1 ≠ 0 := Nat.succ_ne_zero N
    simp only [hne, ↓reduceIte, Int.zero_mul, Int.add_zero]
    rw [Int.pow_succ, Int.mul_comm]

/-- **Exact Ceiling Telescoping Identity (All `1 ≤ q`, All `p, u₀, N`):**
`∑_{n=0}^{N} w_n · q^n · p^{N - n} + (p · u₀) · p^N = q^{N + 1} · u_{N + 1}`.
Dividing by `p^N` gives `∑_{n=0}^{N} w_n (q/p)^n = p u_{N+1} (q/p)^{N+1} - p u₀`, whose
`r`-adic limit is `-p u₀` for every prime `r ∣ q` (generalizing Stephan `arXiv:2609.19007`,
Proposition 6.1). -/
theorem ceil_scaledPartialSum_eq (p q u₀ N : Nat) (hq : 1 ≤ q) :
    scaledPartialSum (fun n => (ceilRem p q u₀ n : Int)) q p (N + 1) +
      ((p * u₀ : Nat) : Int) * (p : Int) ^ N =
      (q : Int) ^ (N + 1) * (ceilOrbit p q u₀ (N + 1) : Int) := by
  induction N with
  | zero =>
    simp only [scaledPartialSum, Int.mul_zero, Int.zero_add, Int.pow_zero, Int.mul_one,
      Nat.zero_add, Int.pow_one]
    have hrec := ceilOrbit_rec p q u₀ 0 hq
    simp only [ceilOrbit] at hrec
    have hrecI : (q : Int) * (ceilOrbit p q u₀ 1 : Int) =
        ((p * u₀ : Nat) : Int) + (ceilRem p q u₀ 0 : Int) := by
      exact_mod_cast hrec
    omega
  | succ N ih =>
    have hrec := ceilOrbit_rec p q u₀ (N + 1) hq
    have hrecI : (q : Int) * (ceilOrbit p q u₀ (N + 2) : Int) =
        (p : Int) * (ceilOrbit p q u₀ (N + 1) : Int) + (ceilRem p q u₀ (N + 1) : Int) := by
      exact_mod_cast hrec
    have hS : scaledPartialSum (fun n => (ceilRem p q u₀ n : Int)) q p (N + 2) =
        (p : Int) * scaledPartialSum (fun n => (ceilRem p q u₀ n : Int)) q p (N + 1) +
        (ceilRem p q u₀ (N + 1) : Int) * (q : Int) ^ (N + 1) := rfl
    rw [hS]
    have hpN : (p : Int) ^ (N + 1) = (p : Int) * (p : Int) ^ N := by
      rw [Int.pow_succ, Int.mul_comm]
    have hqN : (q : Int) ^ (N + 2) = (q : Int) ^ (N + 1) * (q : Int) := Int.pow_succ (q : Int) (N + 1)
    calc (p : Int) * scaledPartialSum (fun n => (ceilRem p q u₀ n : Int)) q p (N + 1) +
          (ceilRem p q u₀ (N + 1) : Int) * (q : Int) ^ (N + 1) +
          ((p * u₀ : Nat) : Int) * (p : Int) ^ (N + 1)
        = (p : Int) * (scaledPartialSum (fun n => (ceilRem p q u₀ n : Int)) q p (N + 1) +
            ((p * u₀ : Nat) : Int) * (p : Int) ^ N) +
          (ceilRem p q u₀ (N + 1) : Int) * (q : Int) ^ (N + 1) := by
            rw [hpN, Int.mul_add]; ac_rfl
      _ = (p : Int) * ((q : Int) ^ (N + 1) * (ceilOrbit p q u₀ (N + 1) : Int)) +
          (ceilRem p q u₀ (N + 1) : Int) * (q : Int) ^ (N + 1) := by rw [ih]
      _ = (q : Int) ^ (N + 1) * ((p : Int) * (ceilOrbit p q u₀ (N + 1) : Int) +
            (ceilRem p q u₀ (N + 1) : Int)) := by
            rw [Int.mul_add]; ac_rfl
      _ = (q : Int) ^ (N + 1) * ((q : Int) * (ceilOrbit p q u₀ (N + 2) : Int)) := by rw [← hrecI]
      _ = (q : Int) ^ (N + 2) * (ceilOrbit p q u₀ (N + 2) : Int) := by rw [hqN, Int.mul_assoc]

/-- **`r`-Adic Ceiling Congruence (`Q_r(q/p) = -p u₀`):**
For every divisor `r ∣ q` (in particular every prime `r ∣ q`) and every `N ≥ 1`,
`r^N ∣ (∑_{n=0}^{N-1} w_n q^n p^{N-1-n} + p u₀ · p^{N-1})`. -/
theorem ceil_radic_congruence {r p q u₀ N : Nat} (hq : 1 ≤ q) (hr : r ∣ q) (hN : 1 ≤ N) :
    ((r : Int) ^ N) ∣
      (scaledPartialSum (fun n => (ceilRem p q u₀ n : Int)) q p N +
        ((p * u₀ : Nat) : Int) * (p : Int) ^ (N - 1)) := by
  rcases N with _ | M
  · omega
  · simp only [Nat.add_sub_cancel]
    rw [ceil_scaledPartialSum_eq p q u₀ M hq]
    rcases hr with ⟨c, rfl⟩
    refine ⟨(c : Int) ^ (M + 1) * (ceilOrbit p (r * c) u₀ (M + 1) : Int), ?_⟩
    have hmul : ((r * c : Nat) : Int) ^ (M + 1) = (r : Int) ^ (M + 1) * (c : Int) ^ (M + 1) := by
      push_cast
      exact Int.mul_pow
    rw [hmul, Int.mul_assoc]

/-- **`2`-Adic Ceiling Congruence for Base `3/2` (`Q_2(2/3) = -3 u₀`):**
Exact specialization to `(p, q, r) = (3, 2, 2)` covering Antihydra (`u₀ = 7`, `Q_2(2/3) = -21`),
`g_{3/2}` (`u₀ = 1`, `Q_2(2/3) = -3`), and every seed `u₀ : Nat` (cf. Stephan `arXiv:2609.19007`,
Proposition 6.1). -/
theorem ceil_3_2_2adic_congruence (u₀ : Nat) {N : Nat} (hN : 1 ≤ N) :
    ((2 : Int) ^ N) ∣
      (scaledPartialSum (fun n => ((uSeq u₀ n % 2 : Nat) : Int)) 2 3 N +
        ((3 * u₀ : Nat) : Int) * (3 : Int) ^ (N - 1)) := by
  have hfun : (fun n => ((uSeq u₀ n % 2 : Nat) : Int)) = (fun n => (ceilRem 3 2 u₀ n : Int)) := by
    funext n
    rw [ceilRem_3_2_eq_mod2]
  rw [hfun]
  exact ceil_radic_congruence (r := 2) (p := 3) (q := 2) (by decide) (Nat.dvd_refl 2) hN

/-- Antihydra specialization (`u₀ = 7`): `2^N ∣ (∑_{n<N} q_n 2^n 3^{N-1-n} + 21 · 3^{N-1})`. -/
theorem antihydra_2adic_congruence {N : Nat} (hN : 1 ≤ N) :
    ((2 : Int) ^ N) ∣
      (scaledPartialSum (fun n => (((seqA n - 1) % 2 : Nat) : Int)) 2 3 N +
        (21 : Int) * (3 : Int) ^ (N - 1)) := by
  have hfun : (fun n => (((seqA n - 1) % 2 : Nat) : Int)) =
      (fun n => ((uSeq 7 n % 2 : Nat) : Int)) := by
    funext n
    rw [(antihydra_uSeq_and_dual_parity n).1]
  rw [hfun]
  exact ceil_3_2_2adic_congruence 7 hN

/-- Non-negativity of `scaledPartialSum` for any non-negative sequence `c`. -/
theorem scaledPartialSum_nonneg {c : Nat → Int} (hc : ∀ n, 0 ≤ c n) (q p N : Nat) :
    0 ≤ scaledPartialSum c q p N := by
  induction N with
  | zero => exact Int.le_refl 0
  | succ N ih =>
    simp only [scaledPartialSum]
    have h1 : 0 ≤ (p : Int) * scaledPartialSum c q p N := Int.mul_nonneg (Int.natCast_nonneg p) ih
    have h2 : 0 ≤ c N * (q : Int) ^ N := Int.mul_nonneg (hc N) (Int.pow_nonneg (Int.natCast_nonneg q))
    omega

/-- Strict Archimedean upper bound for any bounded non-negative sequence `c(n) ≤ B` when `q < p`:
`(p - q) · scaledPartialSum c q p (N + 1) ≤ B · (p^{N + 1} - q^{N + 1}) < B · p · p^N`. -/
theorem scaledPartialSum_upper_bound {c : Nat → Int} {B q p : Nat}
    (hc : ∀ n, c n ≤ (B : Int)) (hqp : q < p) (N : Nat) :
    ((p - q : Nat) : Int) * scaledPartialSum c q p (N + 1) ≤
      (B : Int) * ((p : Int) ^ (N + 1) - (q : Int) ^ (N + 1)) := by
  have hsub : ((p - q : Nat) : Int) = (p : Int) - (q : Int) := by omega
  rw [hsub]
  induction N with
  | zero =>
    simp only [scaledPartialSum, Int.mul_zero, Int.zero_add, Int.pow_zero, Int.mul_one,
      Nat.zero_add, Int.pow_one]
    have h0 := hc 0
    have hpq : 0 ≤ (p : Int) - (q : Int) := by omega
    have hle := Int.mul_le_mul_of_nonneg_left h0 hpq
    rw [Int.mul_comm ((p : Int) - (q : Int)) (B : Int)] at hle
    exact hle
  | succ N ih =>
    have hstep : scaledPartialSum c q p (N + 2) =
        (p : Int) * scaledPartialSum c q p (N + 1) + c (N + 1) * (q : Int) ^ (N + 1) := rfl
    rw [hstep]
    have hN := hc (N + 1)
    have hmul1 : ((p : Int) - (q : Int)) * ((p : Int) * scaledPartialSum c q p (N + 1)) ≤
        (p : Int) * ((B : Int) * ((p : Int) ^ (N + 1) - (q : Int) ^ (N + 1))) := by
      have hcomm : ((p : Int) - (q : Int)) * ((p : Int) * scaledPartialSum c q p (N + 1)) =
          (p : Int) * (((p : Int) - (q : Int)) * scaledPartialSum c q p (N + 1)) := by ac_rfl
      rw [hcomm]
      exact Int.mul_le_mul_of_nonneg_left ih (Int.natCast_nonneg p)
    have hmul2 : ((p : Int) - (q : Int)) * (c (N + 1) * (q : Int) ^ (N + 1)) ≤
        ((p : Int) - (q : Int)) * ((B : Int) * (q : Int) ^ (N + 1)) := by
      have hpos : 0 ≤ ((p : Int) - (q : Int)) * (q : Int) ^ (N + 1) :=
        Int.mul_nonneg (by omega) (Int.pow_nonneg (Int.natCast_nonneg q))
      have h1 : ((p : Int) - (q : Int)) * (c (N + 1) * (q : Int) ^ (N + 1)) =
          c (N + 1) * (((p : Int) - (q : Int)) * (q : Int) ^ (N + 1)) := by ac_rfl
      have h2 : ((p : Int) - (q : Int)) * ((B : Int) * (q : Int) ^ (N + 1)) =
          (B : Int) * (((p : Int) - (q : Int)) * (q : Int) ^ (N + 1)) := by ac_rfl
      rw [h1, h2]
      exact Int.mul_le_mul_of_nonneg_right hN hpos
    have hdist : ((p : Int) - (q : Int)) *
        ((p : Int) * scaledPartialSum c q p (N + 1) + c (N + 1) * (q : Int) ^ (N + 1)) =
        ((p : Int) - (q : Int)) * ((p : Int) * scaledPartialSum c q p (N + 1)) +
        ((p : Int) - (q : Int)) * (c (N + 1) * (q : Int) ^ (N + 1)) := Int.mul_add ..
    have halg : (p : Int) * ((B : Int) * ((p : Int) ^ (N + 1) - (q : Int) ^ (N + 1))) +
        ((p : Int) - (q : Int)) * ((B : Int) * (q : Int) ^ (N + 1)) =
        (B : Int) * ((p : Int) ^ (N + 2) - (q : Int) ^ (N + 2)) := by
      have hp2 : (p : Int) ^ (N + 2) = (p : Int) * (p : Int) ^ (N + 1) := by
        rw [Int.pow_succ, Int.mul_comm]
      have hq2 : (q : Int) ^ (N + 2) = (q : Int) * (q : Int) ^ (N + 1) := by
        rw [Int.pow_succ, Int.mul_comm]
      rw [hp2, hq2, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.sub_mul]
      have ha : (p : Int) * ((B : Int) * (p : Int) ^ (N + 1)) =
          (B : Int) * ((p : Int) * (p : Int) ^ (N + 1)) := by ac_rfl
      have hc' : (q : Int) * ((B : Int) * (q : Int) ^ (N + 1)) =
          (B : Int) * ((q : Int) * (q : Int) ^ (N + 1)) := by ac_rfl
      omega
    have hsum : ((p : Int) - (q : Int)) *
        ((p : Int) * scaledPartialSum c q p (N + 1) + c (N + 1) * (q : Int) ^ (N + 1)) ≤
        (B : Int) * ((p : Int) ^ (N + 2) - (q : Int) ^ (N + 2)) := by
      omega
    exact hsum

/-- Strict Archimedean bounds for Antihydra (`u₀ = 7`) and `g_{3/2}` (`u₀ = 1`):
for every odd seed `u₀` (`u₀ % 2 = 1`) and every `N ≥ 1`,
`3^{N - 1} ≤ ∑_{n=0}^{N-1} q_n 2^n 3^{N-1-n} < 3 · 3^{N - 1}`
(establishing `1 ≤ Q_∞(2/3) < 3`, strictly separated from `Q_2(2/3) = -3 u₀ ≤ -3`). -/
theorem ceil_3_2_archimedean_bounds_of_odd {u₀ : Nat} (hodd : u₀ % 2 = 1) {N : Nat} (hN : 1 ≤ N) :
    (3 : Int) ^ (N - 1) ≤ scaledPartialSum (fun n => ((uSeq u₀ n % 2 : Nat) : Int)) 2 3 N ∧
    scaledPartialSum (fun n => ((uSeq u₀ n % 2 : Nat) : Int)) 2 3 N < 3 * (3 : Int) ^ (N - 1) := by
  rcases N with _ | M
  · omega
  · simp only [Nat.add_sub_cancel]
    have hlo : (3 : Int) ^ M ≤ scaledPartialSum (fun n => ((uSeq u₀ n % 2 : Nat) : Int)) 2 3 (M + 1) := by
      clear hN
      induction M with
      | zero =>
        simp only [scaledPartialSum, Int.mul_zero, Int.zero_add, Int.pow_zero, Int.mul_one]
        have hu0 : uSeq u₀ 0 = u₀ := by simp [uSeq, iterStepA]
        rw [hu0, hodd]
        decide
      | succ M ih =>
        have hstep : scaledPartialSum (fun n => ((uSeq u₀ n % 2 : Nat) : Int)) 2 3 (M + 2) =
            (3 : Int) * scaledPartialSum (fun n => ((uSeq u₀ n % 2 : Nat) : Int)) 2 3 (M + 1) +
            ((uSeq u₀ (M + 1) % 2 : Nat) : Int) * (2 : Int) ^ (M + 1) := rfl
        rw [hstep]
        have hterm : 0 ≤ ((uSeq u₀ (M + 1) % 2 : Nat) : Int) * (2 : Int) ^ (M + 1) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (by decide))
        have h3 : (3 : Int) ^ (M + 1) = 3 * (3 : Int) ^ M := by rw [Int.pow_succ, Int.mul_comm]
        rw [h3]
        have hmul : 3 * (3 : Int) ^ M ≤
            3 * scaledPartialSum (fun n => ((uSeq u₀ n % 2 : Nat) : Int)) 2 3 (M + 1) :=
          Int.mul_le_mul_of_nonneg_left ih (by decide)
        omega
    have hhi_le := scaledPartialSum_upper_bound
      (c := fun n => ((uSeq u₀ n % 2 : Nat) : Int)) (B := 1) (q := 2) (p := 3)
      (fun n => by have := Nat.mod_lt (uSeq u₀ n) (by decide : 0 < 2); omega) (by decide) M
    have h2pos : (0 : Int) < (2 : Int) ^ (M + 1) := by
      exact_mod_cast Nat.two_pow_pos (M + 1)
    have h3succ : (3 : Int) ^ (M + 1) = 3 * (3 : Int) ^ M := by rw [Int.pow_succ, Int.mul_comm]
    refine ⟨hlo, ?_⟩
    have hhi2 : scaledPartialSum (fun n => ((uSeq u₀ n % 2 : Nat) : Int)) 2 3 (M + 1) ≤
        (3 : Int) ^ (M + 1) - (2 : Int) ^ (M + 1) := by
      simpa using hhi_le
    rw [h3succ] at hhi2
    omega

/-- Antihydra (`u₀ = 7`) and `g_{3/2}` (`u₀ = 1`) strict Archimedean bounds `0 < S_N < 3 · 3^{N-1}`. -/
theorem antihydra_and_g32_archimedean_bounds {N : Nat} (hN : 1 ≤ N) :
    ((0 : Int) < scaledPartialSum (fun n => (((seqA n - 1) % 2 : Nat) : Int)) 2 3 N ∧
      scaledPartialSum (fun n => (((seqA n - 1) % 2 : Nat) : Int)) 2 3 N < 3 * (3 : Int) ^ (N - 1)) ∧
    ((0 : Int) < scaledPartialSum (fun n => ((uSeq 1 n % 2 : Nat) : Int)) 2 3 N ∧
      scaledPartialSum (fun n => ((uSeq 1 n % 2 : Nat) : Int)) 2 3 N < 3 * (3 : Int) ^ (N - 1)) := by
  have h3pos : (0 : Int) < (3 : Int) ^ (N - 1) := by
    exact_mod_cast Nat.pow_pos (a := 3) (n := N - 1) (by decide)
  have h7 := ceil_3_2_archimedean_bounds_of_odd (u₀ := 7) (by decide) hN
  have h1 := ceil_3_2_archimedean_bounds_of_odd (u₀ := 1) (by decide) hN
  have hfun : (fun n => (((seqA n - 1) % 2 : Nat) : Int)) =
      (fun n => ((uSeq 7 n % 2 : Nat) : Int)) := by
    funext n; rw [(antihydra_uSeq_and_dual_parity n).1]
  rw [hfun]
  exact ⟨⟨by omega, h7.2⟩, ⟨by omega, h1.2⟩⟩

/-- **Universal Ceiling Sign Separation (`Q_∞(q/p) - Q_r(q/p) ≥ p u₀ > 0`):**
For every `1 ≤ q < p`, every `u₀ ≥ 1`, and every `N ≥ 1`, the Archimedean partial sum differs
from the `r`-adic limit `-p u₀` by at least `p u₀ · p^{N - 1}` (uniformly bounded away from `0`). -/
theorem ceil_archimedean_separation {p q u₀ N : Nat} (_hu₀ : 1 ≤ u₀) (_hN : 1 ≤ N) :
    ((p * u₀ : Nat) : Int) * (p : Int) ^ (N - 1) ≤
      scaledPartialSum (fun n => (ceilRem p q u₀ n : Int)) q p N -
        (-((p * u₀ : Nat) : Int)) * (p : Int) ^ (N - 1) := by
  have hnn : 0 ≤ scaledPartialSum (fun n => (ceilRem p q u₀ n : Int)) q p N :=
    scaledPartialSum_nonneg (fun _ => Int.natCast_nonneg _) q p N
  rw [Int.neg_mul]
  omega

/-- **Exact Floor Telescoping Identity (All `1 ≤ q`, All `p, a₀, N`):**
`∑_{n=0}^{N} v_n · q^n · p^{N - n} + q^{N + 1} · a_{N + 1} = (p · a₀) · p^N`.
Dividing by `p^N` gives `∑_{n=0}^{N} v_n (q/p)^n = p a₀ - p a_{N+1} (q/p)^{N+1}`, whose
`r`-adic limit is `+p a₀` for every prime `r ∣ q`. -/
theorem floor_scaledPartialSum_eq (p q a₀ N : Nat) :
    scaledPartialSum (fun n => (floorRem p q a₀ n : Int)) q p (N + 1) +
      (q : Int) ^ (N + 1) * (floorOrbit p q a₀ (N + 1) : Int) =
      ((p * a₀ : Nat) : Int) * (p : Int) ^ N := by
  induction N with
  | zero =>
    simp only [scaledPartialSum, Int.mul_zero, Int.zero_add, Int.pow_zero, Int.mul_one,
      Nat.zero_add, Int.pow_one]
    have hrec := floorOrbit_rec p q a₀ 0
    simp only [floorOrbit] at hrec
    have hrecI : (q : Int) * (floorOrbit p q a₀ 1 : Int) + (floorRem p q a₀ 0 : Int) =
        ((p * a₀ : Nat) : Int) := by
      exact_mod_cast hrec
    omega
  | succ N ih =>
    have hrec := floorOrbit_rec p q a₀ (N + 1)
    have hrecI : (q : Int) * (floorOrbit p q a₀ (N + 2) : Int) +
        (floorRem p q a₀ (N + 1) : Int) = (p : Int) * (floorOrbit p q a₀ (N + 1) : Int) := by
      exact_mod_cast hrec
    have hS : scaledPartialSum (fun n => (floorRem p q a₀ n : Int)) q p (N + 2) =
        (p : Int) * scaledPartialSum (fun n => (floorRem p q a₀ n : Int)) q p (N + 1) +
        (floorRem p q a₀ (N + 1) : Int) * (q : Int) ^ (N + 1) := rfl
    rw [hS]
    have hpN : (p : Int) ^ (N + 1) = (p : Int) * (p : Int) ^ N := by
      rw [Int.pow_succ, Int.mul_comm]
    have hqN : (q : Int) ^ (N + 2) = (q : Int) ^ (N + 1) * (q : Int) := Int.pow_succ (q : Int) (N + 1)
    calc (p : Int) * scaledPartialSum (fun n => (floorRem p q a₀ n : Int)) q p (N + 1) +
          (floorRem p q a₀ (N + 1) : Int) * (q : Int) ^ (N + 1) +
          (q : Int) ^ (N + 2) * (floorOrbit p q a₀ (N + 2) : Int)
        = (p : Int) * scaledPartialSum (fun n => (floorRem p q a₀ n : Int)) q p (N + 1) +
          (q : Int) ^ (N + 1) * ((q : Int) * (floorOrbit p q a₀ (N + 2) : Int) +
            (floorRem p q a₀ (N + 1) : Int)) := by
            rw [hqN, Int.mul_add]; ac_rfl
      _ = (p : Int) * scaledPartialSum (fun n => (floorRem p q a₀ n : Int)) q p (N + 1) +
          (q : Int) ^ (N + 1) * ((p : Int) * (floorOrbit p q a₀ (N + 1) : Int)) := by rw [hrecI]
      _ = (p : Int) * (scaledPartialSum (fun n => (floorRem p q a₀ n : Int)) q p (N + 1) +
            (q : Int) ^ (N + 1) * (floorOrbit p q a₀ (N + 1) : Int)) := by
            rw [Int.mul_add]; ac_rfl
      _ = (p : Int) * (((p * a₀ : Nat) : Int) * (p : Int) ^ N) := by rw [ih]
      _ = ((p * a₀ : Nat) : Int) * (p : Int) ^ (N + 1) := by rw [hpN]; ac_rfl

/-- **`r`-Adic Floor Congruence (`V_r(q/p) = +p a₀`):**
For every divisor `r ∣ q` and every `N ≥ 1`,
`r^N ∣ (∑_{n=0}^{N-1} v_n q^n p^{N-1-n} - p a₀ · p^{N-1})`. -/
theorem floor_radic_congruence {r p q a₀ N : Nat} (hr : r ∣ q) (hN : 1 ≤ N) :
    ((r : Int) ^ N) ∣
      (scaledPartialSum (fun n => (floorRem p q a₀ n : Int)) q p N -
        ((p * a₀ : Nat) : Int) * (p : Int) ^ (N - 1)) := by
  rcases N with _ | M
  · omega
  · simp only [Nat.add_sub_cancel]
    have htel := floor_scaledPartialSum_eq p q a₀ M
    have hdiff : scaledPartialSum (fun n => (floorRem p q a₀ n : Int)) q p (M + 1) -
        ((p * a₀ : Nat) : Int) * (p : Int) ^ M =
        -((q : Int) ^ (M + 1) * (floorOrbit p q a₀ (M + 1) : Int)) := by omega
    rw [hdiff]
    rcases hr with ⟨c, rfl⟩
    refine ⟨-((c : Int) ^ (M + 1) * (floorOrbit p (r * c) a₀ (M + 1) : Int)), ?_⟩
    have hmul : ((r * c : Nat) : Int) ^ (M + 1) = (r : Int) ^ (M + 1) * (c : Int) ^ (M + 1) := by
      push_cast
      exact Int.mul_pow
    rw [hmul, Int.mul_neg, Int.mul_assoc]

/-- **Sharpness of the Floor Threshold `a₀ > (q - 1) / (p - q)`:**
Whenever `(p - q) * a₀ ≤ q - 1`, the floor orbit is a stationary fixed point `a_n = a₀`. -/
theorem floorOrbit_const_of_le_threshold {p q a₀ : Nat} (hq : 1 ≤ q) (hqp : q < p)
    (hle : (p - q) * a₀ ≤ q - 1) (n : Nat) :
    floorOrbit p q a₀ n = a₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [floorOrbit, ih, floorStep]
    have h1 : q * a₀ ≤ p * a₀ := Nat.mul_le_mul_right a₀ (by omega)
    have h2 : p * a₀ < q * a₀ + q := by
      have hsub : p * a₀ = q * a₀ + (p - q) * a₀ := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    have hdiv := Nat.div_add_mod (p * a₀) q
    have hmod := Nat.mod_lt (p * a₀) (by omega : 0 < q)
    have hlt1 : q * (p * a₀ / q) < q * (a₀ + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hlt2 : a₀ < p * a₀ / q + 1 := by
      have hmul : q * a₀ < q * (p * a₀ / q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hlt3 : p * a₀ / q < a₀ + 1 := Nat.lt_of_mul_lt_mul_left hlt1
    omega

/-- **Exact Linear Shift Lower Bound Above the Floor Threshold (`K_fl(a₀) ≥ a₀ - (q - 1)/(p - q)`):**
If `(p - q) * a₀ > q - 1` (setting `δ := (p - q) * a₀ - (q - 1) ≥ 1`), then for every `n : Nat`,
`q^n · ((p - q) a_n - (q - 1)) ≥ p^n · δ`, hence `q^n · (p - q) a_n ≥ p^n · δ`. -/
theorem floorOrbit_linear_shift_lower {p q a₀ : Nat} (hq : 1 ≤ q) (hqp : q < p)
    (hgt : q - 1 < (p - q) * a₀) (n : Nat) :
    p ^ n * ((p - q) * a₀ - (q - 1)) ≤ q ^ n * ((p - q) * floorOrbit p q a₀ n - (q - 1)) ∧
    q - 1 < (p - q) * floorOrbit p q a₀ n := by
  induction n with
  | zero =>
    simp [floorOrbit, hgt]
  | succ n ih =>
    rcases ih with ⟨hle, hpos⟩
    have hrec := floorOrbit_rec p q a₀ n
    have hrem := floorRem_lt p q a₀ n hq
    have hqa : p * floorOrbit p q a₀ n ≤ q * floorOrbit p q a₀ (n + 1) + (q - 1) := by omega
    have hstep_pos : q - 1 < (p - q) * floorOrbit p q a₀ (n + 1) := by
      have h1 : (p - q) * (p * floorOrbit p q a₀ n) ≤
          (p - q) * (q * floorOrbit p q a₀ (n + 1) + (q - 1)) := Nat.mul_le_mul_left _ hqa
      have h2 : p * ((p - q) * floorOrbit p q a₀ n - (q - 1)) + p * (q - 1) =
          (p - q) * (p * floorOrbit p q a₀ n) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]; ac_rfl
      have h3 : (p - q) * (q * floorOrbit p q a₀ (n + 1) + (q - 1)) =
          q * ((p - q) * floorOrbit p q a₀ (n + 1)) + (p - q) * (q - 1) := by
        rw [Nat.mul_add]; congr 1; ac_rfl
      have h4 : p * (q - 1) = q * (q - 1) + (p - q) * (q - 1) := by
        rw [← Nat.add_mul]; congr 1; omega
      have h5 : p * ((p - q) * floorOrbit p q a₀ n - (q - 1)) + q * (q - 1) ≤
          q * ((p - q) * floorOrbit p q a₀ (n + 1)) := by omega
      have h6 : 0 < p * ((p - q) * floorOrbit p q a₀ n - (q - 1)) :=
        Nat.mul_pos (by omega) (by omega)
      have h7 : q * (q - 1) < q * ((p - q) * floorOrbit p q a₀ (n + 1)) := by omega
      exact Nat.lt_of_mul_lt_mul_left h7
    have hstep_ineq : p * ((p - q) * floorOrbit p q a₀ n - (q - 1)) ≤
        q * ((p - q) * floorOrbit p q a₀ (n + 1) - (q - 1)) := by
      have h1 : (p - q) * (p * floorOrbit p q a₀ n) ≤
          (p - q) * (q * floorOrbit p q a₀ (n + 1) + (q - 1)) := Nat.mul_le_mul_left _ hqa
      have h2 : p * ((p - q) * floorOrbit p q a₀ n - (q - 1)) + p * (q - 1) =
          (p - q) * (p * floorOrbit p q a₀ n) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]; ac_rfl
      have h3 : q * ((p - q) * floorOrbit p q a₀ (n + 1) - (q - 1)) + q * (q - 1) +
          (p - q) * (q - 1) = (p - q) * (q * floorOrbit p q a₀ (n + 1) + (q - 1)) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.mul_add]
        congr 1; ac_rfl
      have h4 : p * (q - 1) = q * (q - 1) + (p - q) * (q - 1) := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    refine ⟨?_, hstep_pos⟩
    calc p ^ (n + 1) * ((p - q) * a₀ - (q - 1))
        = p * (p ^ n * ((p - q) * a₀ - (q - 1))) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ p * (q ^ n * ((p - q) * floorOrbit p q a₀ n - (q - 1))) := Nat.mul_le_mul_left p hle
      _ = q ^ n * (p * ((p - q) * floorOrbit p q a₀ n - (q - 1))) := by ac_rfl
      _ ≤ q ^ n * (q * ((p - q) * floorOrbit p q a₀ (n + 1) - (q - 1))) :=
            Nat.mul_le_mul_left (q ^ n) hstep_ineq
      _ = q ^ (n + 1) * ((p - q) * floorOrbit p q a₀ (n + 1) - (q - 1)) := by
            rw [Nat.pow_succ]; ac_rfl

/-- **Universal Floor Bi-Place Separation (`V_∞(q/p) < p a₀ = V_r(q/p)`):**
Above the sharp threshold `(p - q) a₀ > q - 1` (with `δ := (p - q) a₀ - (q - 1) ≥ 1`), for
every `N ≥ 1`,
`(p - q) · (p a₀ · p^{N - 1} - ∑_{n<N} v_n q^n p^{N-1-n}) ≥ (p · δ) · p^{N - 1} > 0`. -/
theorem floor_archimedean_separation {p q a₀ N : Nat} (hq : 1 ≤ q) (hqp : q < p)
    (hgt : q - 1 < (p - q) * a₀) (hN : 1 ≤ N) :
    ((p * ((p - q) * a₀ - (q - 1)) : Nat) : Int) * (p : Int) ^ (N - 1) ≤
      ((p - q : Nat) : Int) *
        (((p * a₀ : Nat) : Int) * (p : Int) ^ (N - 1) -
          scaledPartialSum (fun n => (floorRem p q a₀ n : Int)) q p N) := by
  rcases N with _ | M
  · omega
  · simp only [Nat.add_sub_cancel]
    have htel := floor_scaledPartialSum_eq p q a₀ M
    have hdiff : ((p * a₀ : Nat) : Int) * (p : Int) ^ M -
        scaledPartialSum (fun n => (floorRem p q a₀ n : Int)) q p (M + 1) =
        (q : Int) ^ (M + 1) * (floorOrbit p q a₀ (M + 1) : Int) := by omega
    rw [hdiff]
    have ⟨hshift, _⟩ := floorOrbit_linear_shift_lower hq hqp hgt (M + 1)
    have hnat : p * ((p - q) * a₀ - (q - 1)) * p ^ M ≤
        (p - q) * (q ^ (M + 1) * floorOrbit p q a₀ (M + 1)) := by
      calc p * ((p - q) * a₀ - (q - 1)) * p ^ M
          = p ^ (M + 1) * ((p - q) * a₀ - (q - 1)) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ q ^ (M + 1) * ((p - q) * floorOrbit p q a₀ (M + 1) - (q - 1)) := hshift
        _ ≤ q ^ (M + 1) * ((p - q) * floorOrbit p q a₀ (M + 1)) :=
              Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = (p - q) * (q ^ (M + 1) * floorOrbit p q a₀ (M + 1)) := by ac_rfl
    exact_mod_cast hnat

/-! ### A.3 Exact Modulo-`m` Remainder Recovery Identity -/

/-- **General Floor Mod-`m` Recovery Identity (`m ≥ q`):**
For every modulus `m ≥ q` (even when `gcd(m, p q) = 1`), the floor remainder
`v_n = p a_n - q a_{n+1} ∈ {0, ..., q - 1}` is recovered deterministically from the consecutive
residues `(a_n mod m, a_{n+1} mod m)`:
`v_n = (p · (a_n mod m) - q · (a_{n+1} mod m)) mod m`. -/
theorem floorRem_eq_mod_recovery {p q a₀ n m : Nat} (hq : 1 ≤ q) (hm : q ≤ m) :
    (floorRem p q a₀ n : Int) =
      ((p : Int) * ((floorOrbit p q a₀ n % m : Nat) : Int) -
        (q : Int) * ((floorOrbit p q a₀ (n + 1) % m : Nat) : Int)) % (m : Int) := by
  have hrec := floorOrbit_rec p q a₀ n
  have hlt := floorRem_lt p q a₀ n hq
  let a := floorOrbit p q a₀ n
  let a' := floorOrbit p q a₀ (n + 1)
  have hd1 : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
  have hd2 : a' = m * (a' / m) + a' % m := (Nat.div_add_mod a' m).symm
  have hv_eq : ((p : Int) * ((a % m : Nat) : Int) - (q : Int) * ((a' % m : Nat) : Int)) =
      (floorRem p q a₀ n : Int) +
      (m : Int) * ((q : Int) * ((a' / m : Nat) : Int) - (p : Int) * ((a / m : Nat) : Int)) := by
    have hrecI : (q : Int) * (a' : Int) + (floorRem p q a₀ n : Int) = (p : Int) * (a : Int) := by
      exact_mod_cast hrec
    have hd1I : (a : Int) = (m : Int) * ((a / m : Nat) : Int) + ((a % m : Nat) : Int) := by
      exact_mod_cast hd1
    have hd2I : (a' : Int) = (m : Int) * ((a' / m : Nat) : Int) + ((a' % m : Nat) : Int) := by
      exact_mod_cast hd2
    rw [hd1I, hd2I, Int.mul_add, Int.mul_add] at hrecI
    rw [Int.mul_sub]
    have h1 : (p : Int) * ((m : Int) * ((a / m : Nat) : Int)) =
        (m : Int) * ((p : Int) * ((a / m : Nat) : Int)) := by ac_rfl
    have h2 : (q : Int) * ((m : Int) * ((a' / m : Nat) : Int)) =
        (m : Int) * ((q : Int) * ((a' / m : Nat) : Int)) := by ac_rfl
    omega
  change (floorRem p q a₀ n : Int) =
    ((p : Int) * ((a % m : Nat) : Int) - (q : Int) * ((a' % m : Nat) : Int)) % (m : Int)
  rw [hv_eq, Int.add_mul_emod_self_left]
  exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)).symm

/-- **General Ceiling Mod-`m` Recovery Identity (`m ≥ q`):**
For every modulus `m ≥ q`, `w_n = (q · (u_{n+1} mod m) - p · (u_n mod m)) mod m`. -/
theorem ceilRem_eq_mod_recovery {p q u₀ n m : Nat} (hq : 1 ≤ q) (hm : q ≤ m) :
    (ceilRem p q u₀ n : Int) =
      ((q : Int) * ((ceilOrbit p q u₀ (n + 1) % m : Nat) : Int) -
        (p : Int) * ((ceilOrbit p q u₀ n % m : Nat) : Int)) % (m : Int) := by
  have hrec := ceilOrbit_rec p q u₀ n hq
  have hlt := ceilRem_lt p q u₀ n hq
  let u := ceilOrbit p q u₀ n
  let u' := ceilOrbit p q u₀ (n + 1)
  have hd1 : u = m * (u / m) + u % m := (Nat.div_add_mod u m).symm
  have hd2 : u' = m * (u' / m) + u' % m := (Nat.div_add_mod u' m).symm
  have hw_eq : ((q : Int) * ((u' % m : Nat) : Int) - (p : Int) * ((u % m : Nat) : Int)) =
      (ceilRem p q u₀ n : Int) +
      (m : Int) * ((p : Int) * ((u / m : Nat) : Int) - (q : Int) * ((u' / m : Nat) : Int)) := by
    have hrecI : (q : Int) * (u' : Int) = (p : Int) * (u : Int) + (ceilRem p q u₀ n : Int) := by
      exact_mod_cast hrec
    have hd1I : (u : Int) = (m : Int) * ((u / m : Nat) : Int) + ((u % m : Nat) : Int) := by
      exact_mod_cast hd1
    have hd2I : (u' : Int) = (m : Int) * ((u' / m : Nat) : Int) + ((u' % m : Nat) : Int) := by
      exact_mod_cast hd2
    rw [hd1I, hd2I, Int.mul_add, Int.mul_add] at hrecI
    rw [Int.mul_sub]
    have h1 : (p : Int) * ((m : Int) * ((u / m : Nat) : Int)) =
        (m : Int) * ((p : Int) * ((u / m : Nat) : Int)) := by ac_rfl
    have h2 : (q : Int) * ((m : Int) * ((u' / m : Nat) : Int)) =
        (m : Int) * ((q : Int) * ((u' / m : Nat) : Int)) := by ac_rfl
    omega
  change (ceilRem p q u₀ n : Int) =
    ((q : Int) * ((u' % m : Nat) : Int) - (p : Int) * ((u % m : Nat) : Int)) % (m : Int)
  rw [hw_eq, Int.add_mul_emod_self_left]
  exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)).symm

/-- **Antihydra Mod-`m` Parity Recovery (`m ≥ 2`):**
For every modulus `m ≥ 2` and every `n : Nat`,
`seqA n % 2 = (3 · (seqA n mod m) - 2 · (seqA (n + 1) mod m)) mod m`. -/
theorem antihydra_parity_eq_mod_recovery {n m : Nat} (hm : 2 ≤ m) :
    ((seqA n % 2 : Nat) : Int) =
      (3 * ((seqA n % m : Nat) : Int) - 2 * ((seqA (n + 1) % m : Nat) : Int)) % (m : Int) := by
  have h := floorRem_eq_mod_recovery (p := 3) (q := 2) (a₀ := 8) (n := n) (m := m) (by decide) hm
  rw [floorRem_3_2_eq_mod2, ← seqA_eq_iterStepA, floorOrbit_3_2_8_eq_seqA,
      floorOrbit_3_2_8_eq_seqA] at h
  exact h

/-!
================================================================================
PART B — ELEMENTARY COMPLEXITY, RATIONALITY EXPULSION (t = 1),
AND SELF-CONTAINED RANK-2 2-ADIC MAHLER LIFTING (100% Unconditional)
================================================================================
-/

/-! ### B.1 Bugeaud–Kim Repetition Bound, Prefix Stammering, and Linear-Recurrence Expulsion -/

/-- Helper: `iterStepA` is strictly increasing for every seed `a₀ ≥ 2`. -/
theorem iterStepA_strict_mono_of_ge_two {a₀ m n : Nat} (ha₀ : 2 ≤ a₀) (hmn : m < n) :
    iterStepA m a₀ < iterStepA n a₀ := by
  have hge2 : ∀ k, 2 ≤ iterStepA k a₀ := by
    intro k
    induction k with
    | zero => exact ha₀
    | succ k ih =>
      have hgt := stepA_gt_self ih
      change 2 ≤ stepA (iterStepA k a₀)
      omega
  induction hmn with
  | refl =>
    exact stepA_gt_self (hge2 m)
  | step _ ih =>
    exact Nat.lt_trans ih (stepA_gt_self (hge2 _))

/-- **General-Seed Factor-Collision Bound (`2^{n₂ + L} < a₀ · 3^{n₂}`):**
For any integer seed `a₀ ≥ 2` (covering Antihydra `a₀ = 8`, `g_{3/2}` via `a₀ = 2`, and all
`(3, 2)` orbits), if two indices `n₁ < n₂` share the same length-`L` parity factor, then
`2^L ∣ (a_{n₂} - a_{n₁})` and `2^{n₂ + L} < a₀ · 3^{n₂}` (equivalently
`n₂ > (log 2 / log(3/2)) L - log_{3/2} a₀ ≈ 1.709511 L - log_{3/2} a₀`). -/
theorem iterStepA_factor_collision_pow {a₀ n₁ n₂ L : Nat} (ha₀ : 2 ≤ a₀) (hlt : n₁ < n₂)
    (hmatch : ∀ j, j < L → iterStepA (n₁ + j) a₀ % 2 = iterStepA (n₂ + j) a₀ % 2) :
    2 ^ L ∣ (iterStepA n₂ a₀ - iterStepA n₁ a₀) ∧
    2 ^ (n₂ + L) < a₀ * 3 ^ n₂ := by
  have hmono : iterStepA n₁ a₀ < iterStepA n₂ a₀ := iterStepA_strict_mono_of_ge_two ha₀ hlt
  have hpar : ∀ j, j < L →
      iterStepA j (iterStepA n₁ a₀) % 2 = iterStepA j (iterStepA n₂ a₀) % 2 := by
    intro j hj
    rw [← iterStepA_add, ← iterStepA_add]
    exact hmatch j hj
  have hmod : iterStepA n₁ a₀ % 2 ^ L = iterStepA n₂ a₀ % 2 ^ L :=
    (parity_eq_iff_mod_pow2 L (iterStepA n₁ a₀) (iterStepA n₂ a₀)).mp hpar
  have hdvd : 2 ^ L ∣ (iterStepA n₂ a₀ - iterStepA n₁ a₀) := by
    refine ⟨iterStepA n₂ a₀ / 2 ^ L - iterStepA n₁ a₀ / 2 ^ L, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    have d1 := Nat.div_add_mod (iterStepA n₁ a₀) (2 ^ L)
    have d2 := Nat.div_add_mod (iterStepA n₂ a₀) (2 ^ L)
    rw [← hmod] at d2
    omega
  have hpow_le : 2 ^ L ≤ iterStepA n₂ a₀ - iterStepA n₁ a₀ := Nat.le_of_dvd (by omega) hdvd
  have h1 : 2 ≤ iterStepA n₁ a₀ := by
    rcases n₁ with _ | n₁'
    · exact ha₀
    · exact Nat.le_of_lt (Nat.lt_of_le_of_lt ha₀ (iterStepA_strict_mono_of_ge_two ha₀ (Nat.zero_lt_succ n₁')))
  have hpow_lt : 2 ^ L < iterStepA n₂ a₀ := by omega
  have hfund := pow2_mul_iterStepA_add_weight n₂ a₀
  have hhi : 2 ^ n₂ * iterStepA n₂ a₀ ≤ a₀ * 3 ^ n₂ := by
    rw [Nat.mul_comm a₀ (3 ^ n₂)]; omega
  refine ⟨hdvd, ?_⟩
  calc 2 ^ (n₂ + L)
      = 2 ^ n₂ * 2 ^ L := Nat.pow_add 2 n₂ L
    _ < 2 ^ n₂ * iterStepA n₂ a₀ := Nat.mul_lt_mul_of_pos_left hpow_lt (Nat.two_pow_pos n₂)
    _ ≤ a₀ * 3 ^ n₂ := hhi

/-- **Bugeaud–Kim Repetition Bound for Antihydra (`r(L, p) > (485/179) L - 918/179`):**
If a length-`L` parity factor repeats at indices `n₁ < n₂` on `seqA`, then the enclosing prefix
length `n₂ + L` satisfies `485 * L < 179 * (n₂ + L) + 918` (i.e., `r(L, p) > 2.709497 L - 5.13`
and `rep(p) ≤ 179 / 485 ≈ 0.36907`). -/
theorem antihydra_bugeaud_kim_repetition_bound {n₁ n₂ L : Nat} (hlt : n₁ < n₂)
    (hmatch : ∀ j, j < L → seqA (n₁ + j) % 2 = seqA (n₂ + j) % 2) :
    485 * L < 179 * (n₂ + L) + 918 := by
  have ⟨_, _, hcf⟩ := orbit_factor_collision_bound hlt hmatch
  omega

/-- **Prefix-Stammering Bound for Antihydra (`e < 485/306 + (179/306)(m₁/d) + 3/d`):**
If `seqA` has a fractional power of period `d ≥ 1` and overlap length `L` starting at `m₁`
(total length `L + d`, exponent `e = 1 + L / d`), then `306 * (L + d) < 485 * d + 179 * m₁ + 918`. -/
theorem antihydra_prefix_stammering_bound {m₁ d L : Nat} (hd : 1 ≤ d)
    (hrep : ∀ j, j < L → seqA (m₁ + j) % 2 = seqA (m₁ + d + j) % 2) :
    306 * (L + d) < 485 * d + 179 * m₁ + 918 := by
  have ⟨_, _, hcf⟩ := orbit_factor_collision_bound (n₁ := m₁) (n₂ := m₁ + d) (k := L) (by omega) hrep
  omega

/-- **No Early Square (`w^2`) on Antihydra:** any square of period `d ≥ 1` starting at `m₁`
satisfies `127 * d < 179 * m₁ + 918` (i.e., `m₁ > 0.7095 d - 5.13`). -/
theorem antihydra_no_early_square {m₁ d : Nat} (hd : 1 ≤ d)
    (hsq : ∀ j, j < d → seqA (m₁ + j) % 2 = seqA (m₁ + d + j) % 2) :
    127 * d < 179 * m₁ + 918 := by
  have h := antihydra_prefix_stammering_bound hd hsq
  omega

/-- **No Early Cube (`w^3`) on Antihydra:** any cube of period `d ≥ 1` starting at `m₁`
satisfies `433 * d < 179 * m₁ + 918` (i.e., `m₁ > 2.4190 d - 5.13`). -/
theorem antihydra_no_early_cube {m₁ d : Nat} (hd : 1 ≤ d)
    (hcu : ∀ j, j < 2 * d → seqA (m₁ + j) % 2 = seqA (m₁ + d + j) % 2) :
    433 * d < 179 * m₁ + 918 := by
  have h := antihydra_prefix_stammering_bound hd hcu
  omega

/-- Elementary exponential-beats-scalar lemma: whenever `1 ≤ B < A`, for every `K : Nat` there
exists `M : Nat` such that `K * B ^ M ≤ A ^ M`. -/
theorem exists_pow_beats_const_mul {A B : Nat} (hB : 1 ≤ B) (hBA : B < A) (K : Nat) :
    ∃ M : Nat, K * B ^ M ≤ A ^ M := by
  have hbern : ∀ k : Nat, B ^ k + k * B ^ (k - 1) ≤ (B + 1) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rcases k with _ | k'
      · simp
      · have hstep : (B + 1) ^ (k' + 2) = (B + 1) * (B + 1) ^ (k' + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hstep]
        have hmul : (B + 1) * (B ^ (k' + 1) + (k' + 1) * B ^ k') ≤ (B + 1) * (B + 1) ^ (k' + 1) :=
          Nat.mul_le_mul_left (B + 1) ih
        have hpow : B ^ (k' + 2) = B * B ^ (k' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have hpow' : B ^ (k' + 1) = B * B ^ k' := by rw [Nat.pow_succ, Nat.mul_comm]
        have hexp : B ^ (k' + 2) + (k' + 2) * B ^ (k' + 1) ≤
            (B + 1) * (B ^ (k' + 1) + (k' + 1) * B ^ k') := by
          rw [Nat.mul_add, Nat.add_mul B 1, Nat.one_mul, Nat.add_mul B 1, Nat.one_mul, hpow]
          have h1 : B * ((k' + 1) * B ^ k') = (k' + 1) * B ^ (k' + 1) := by rw [hpow']; ac_rfl
          have h2 : (k' + 2) * B ^ (k' + 1) = (k' + 1) * B ^ (k' + 1) + B ^ (k' + 1) := by
            rw [Nat.add_mul (k' + 1) 1, Nat.one_mul]
          omega
        exact Nat.le_trans hexp hmul
  have hdouble : 2 * B ^ B ≤ (B + 1) ^ B := by
    have hb := hbern B
    have hpow : B * B ^ (B - 1) = B ^ B := by
      cases B with
      | zero => omega
      | succ B' => simp [Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at hb
    omega
  have hpow2 : ∀ t : Nat, t ≤ 2 ^ t := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      rw [Nat.pow_succ]
      have hpos := Nat.two_pow_pos t
      omega
  refine ⟨B * K, ?_⟩
  calc K * B ^ (B * K)
      ≤ 2 ^ K * B ^ (B * K) := Nat.mul_le_mul_right _ (hpow2 K)
    _ = 2 ^ K * (B ^ B) ^ K := by rw [Nat.pow_mul]
    _ = (2 * B ^ B) ^ K := (Nat.mul_pow 2 (B ^ B) K).symm
    _ ≤ ((B + 1) ^ B) ^ K := Nat.pow_le_pow_left hdouble K
    _ = (B + 1) ^ (B * K) := (Nat.pow_mul (B + 1) B K).symm
    _ ≤ A ^ (B * K) := Nat.pow_le_pow_left (by omega) (B * K)

/-- **Universal `C`-Linear-Recurrence Expulsion (`C < log 2 / log(3/2) ≈ 1.709511`):**
For every integer seed `a₀ ≥ 2`, every tail offset `s : Nat`, and every rational recurrence
ratio `num / den` with `3 ^ num < 2 ^ (num + den)` (`den ≥ 1`), the parity tail
`n ↦ iterStepA (s + n) a₀ % 2` cannot be `(num / den)`-linearly recurrent (i.e., its length-`L`
prefix cannot recur within offset `≤ (num / den) L` for every `L`). -/
theorem linear_recurrence_expulsion {a₀ s num den : Nat} (ha₀ : 2 ≤ a₀) (hden : 1 ≤ den)
    (hratio : 3 ^ num < 2 ^ (num + den))
    (hlr : ∀ L : Nat, ∃ n₂ : Nat, 0 < n₂ ∧ den * n₂ ≤ num * L ∧
      ∀ j, j < L → iterStepA (s + j) a₀ % 2 = iterStepA (s + n₂ + j) a₀ % 2) :
    False := by
  have h3pos : 1 ≤ 3 ^ num := Nat.pow_pos (by decide)
  rcases exists_pow_beats_const_mul h3pos hratio (a₀ * 3 ^ s) with ⟨M, hM⟩
  rcases hlr (den * M) with ⟨n₂, hn₂_pos, hle_mul, hmatch⟩
  have hn₂_le : n₂ ≤ num * M := by
    have hmul : den * n₂ ≤ den * (num * M) := by
      calc den * n₂ ≤ num * (den * M) := hle_mul
        _ = den * (num * M) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have ⟨_, hpow⟩ := iterStepA_factor_collision_pow ha₀ (n₁ := s) (n₂ := s + n₂) (L := den * M)
    (by omega) hmatch
  have h2le3 : 2 ^ (num * M - n₂) ≤ 3 ^ (num * M - n₂) := Nat.pow_le_pow_left (by decide) _
  have hlhs : (2 ^ (num + den)) ^ M ≤ 2 ^ (s + n₂ + den * M) * 2 ^ (num * M - n₂) := by
    rw [← Nat.pow_mul, ← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.add_mul]
    omega
  have hrhs : a₀ * 3 ^ (s + n₂) * 2 ^ (num * M - n₂) ≤ (a₀ * 3 ^ s) * (3 ^ num) ^ M := by
    calc a₀ * 3 ^ (s + n₂) * 2 ^ (num * M - n₂)
        ≤ a₀ * 3 ^ (s + n₂) * 3 ^ (num * M - n₂) := Nat.mul_le_mul_left _ h2le3
      _ = a₀ * (3 ^ (s + n₂) * 3 ^ (num * M - n₂)) := by ac_rfl
      _ = a₀ * 3 ^ (s + n₂ + (num * M - n₂)) := by rw [← Nat.pow_add]
      _ = a₀ * 3 ^ (s + num * M) := by congr 2; omega
      _ = a₀ * (3 ^ s * 3 ^ (num * M)) := by rw [Nat.pow_add]
      _ = (a₀ * 3 ^ s) * (3 ^ num) ^ M := by rw [Nat.pow_mul]; ac_rfl
  have hstrict : 2 ^ (s + n₂ + den * M) * 2 ^ (num * M - n₂) <
      a₀ * 3 ^ (s + n₂) * 2 ^ (num * M - n₂) :=
    Nat.mul_lt_mul_of_pos_right hpow (Nat.two_pow_pos _)
  omega

/-- Concrete corollary: no tail of Antihydra (`a₀ = 8`) is `(41 / 24)`-linearly recurrent
(`≈ 1.7083`), `(5 / 3)`-linearly recurrent (Period-Doubling subshift), or `(3 / 2)`-linearly
recurrent (Thue–Morse / Regular Paperfolding). -/
theorem antihydra_expels_canonical_lr_ratios (s : Nat) :
    (¬ ∀ L : Nat, ∃ n₂ : Nat, 0 < n₂ ∧ 24 * n₂ ≤ 41 * L ∧
      ∀ j, j < L → seqA (s + j) % 2 = seqA (s + n₂ + j) % 2) ∧
    (¬ ∀ L : Nat, ∃ n₂ : Nat, 0 < n₂ ∧ 3 * n₂ ≤ 5 * L ∧
      ∀ j, j < L → seqA (s + j) % 2 = seqA (s + n₂ + j) % 2) ∧
    (¬ ∀ L : Nat, ∃ n₂ : Nat, 0 < n₂ ∧ 2 * n₂ ≤ 3 * L ∧
      ∀ j, j < L → seqA (s + j) % 2 = seqA (s + n₂ + j) % 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact linear_recurrence_expulsion (a₀ := 8) (s := s) (num := 41) (den := 24)
      (by decide) (by decide) (by decide)
      (fun L => by
        rcases h L with ⟨n₂, h1, h2, h3⟩
        exact ⟨n₂, h1, h2, fun j hj => by simpa [seqA_eq_iterStepA] using h3 j hj⟩)
  · intro h
    exact linear_recurrence_expulsion (a₀ := 8) (s := s) (num := 5) (den := 3)
      (by decide) (by decide) (by decide)
      (fun L => by
        rcases h L with ⟨n₂, h1, h2, h3⟩
        exact ⟨n₂, h1, h2, fun j hj => by simpa [seqA_eq_iterStepA] using h3 j hj⟩)
  · intro h
    exact linear_recurrence_expulsion (a₀ := 8) (s := s) (num := 3) (den := 2)
      (by decide) (by decide) (by decide)
      (fun L => by
        rcases h L with ⟨n₂, h1, h2, h3⟩
        exact ⟨n₂, h1, h2, fun j hj => by simpa [seqA_eq_iterStepA] using h3 j hj⟩)

/-! ### B.2 Integer Polynomials, Cauchy Convolution, and Unconditional Rationality Expulsion (t = 1) -/

/-- Univariate polynomial in `ℤ[z]` represented least-degree first. -/
abbrev IntPoly := List Int

/-- Coefficient of `z^i` in `P ∈ ℤ[z]` (zero beyond `P.length`). -/
def polyCoeff (P : IntPoly) (i : Nat) : Int :=
  P.getD i 0

/-- `L^1` coefficient norm `∑_i |P_i|` of `P ∈ ℤ[z]`. -/
def polyNorm1 (P : IntPoly) : Nat :=
  P.foldl (fun acc c => acc + Int.natAbs c) 0

/-- Scaled evaluation `p^D · P(q / p) = ∑_{i=0}^{D} P_i · q^i · p^{D - i}`. -/
def polyEvalScaled (P : IntPoly) (q p D : Nat) : Int :=
  scaledPartialSum (polyCoeff P) q p (D + 1)

/-- Cauchy product coefficient `(a * b)_n = ∑_{i=0}^{n} a(i) · b(n - i)`. -/
def cauchyCoeff (a b : Nat → Int) (n : Nat) : Int :=
  sumRange (fun i => a i * b (n - i)) 0 (n + 1)

/-- A formal power series `F(z) = ∑ f(n) z^n ∈ ℤ[[z]]` is **rational** (`F ∈ ℚ(z)`) if there
exist `P, R ∈ ℤ[z]` with `R ≠ 0` such that `R(z) · F(z) = P(z)` in `ℤ[[z]]`. -/
def IsRationalSeries (f : Nat → Int) : Prop :=
  ∃ (P R : IntPoly), (∃ i, polyCoeff R i ≠ 0) ∧
    ∀ n : Nat, cauchyCoeff (polyCoeff R) f n = polyCoeff P n

/-- Pure-integer predicate stating `f_r(q / p) = num / den` in `ℚ_r`:
for every `N ≥ 1`, `r^N ∣ (den · S_N(f) - num · p^{N - 1})`. -/
def HasRAdicValue (r q p : Nat) (f : Nat → Int) (num : Int) (den : Nat) : Prop :=
  1 ≤ den ∧ ∀ N : Nat, 1 ≤ N →
    ((r : Int) ^ N) ∣ ((den : Int) * scaledPartialSum f q p N - num * (p : Int) ^ (N - 1))

/-- Pure-integer predicate stating `f_∞(q / p) = num / den` in `ℝ` (Cauchy form). -/
def HasArchimedeanValue (q p : Nat) (f : Nat → Int) (num : Int) (den : Nat) : Prop :=
  1 ≤ den ∧ ∀ M : Nat, 1 ≤ M → ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
    (M : Int) * ((Int.natAbs ((den : Int) * scaledPartialSum f q p N - num * (p : Int) ^ (N - 1)) : Nat) : Int) <
      (p : Int) ^ (N - 1)

/-- Pure-integer predicate stating `|f_∞(q / p) - num / den| ≥ gap / den > 0` in `ℝ`. -/
def HasArchimedeanValueGap (q p : Nat) (f : Nat → Int) (num : Int) (den : Nat) : Prop :=
  1 ≤ den ∧ ∃ gap : Nat, 1 ≤ gap ∧ ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
    (gap : Int) * (p : Int) ^ (N - 1) ≤
      (Int.natAbs ((den : Int) * scaledPartialSum f q p N - num * (p : Int) ^ (N - 1)) : Int)

/-- `HasArchimedeanValue` and `HasArchimedeanValueGap` at the same rational `num / den` are
mutually contradictory whenever `1 ≤ p`. -/
theorem archimedeanValue_not_gap {q p : Nat} {f : Nat → Int} {num : Int} {den : Nat}
    (hp : 1 ≤ p)
    (hval : HasArchimedeanValue q p f num den)
    (hgap : HasArchimedeanValueGap q p f num den) : False := by
  rcases hgap with ⟨_, gap, hgap_pos, N₁, hN₁⟩
  rcases hval.2 1 (by decide) with ⟨N₂, hN₂⟩
  let N := max N₁ N₂ + 1
  have h1 := hN₁ N (by omega)
  have h2 := hN₂ N (by omega)
  have hp_pos : (0 : Int) < (p : Int) ^ (N - 1) := by
    exact_mod_cast Nat.pow_pos (a := p) (n := N - 1) (by omega)
  have hmul : (p : Int) ^ (N - 1) ≤ (gap : Int) * (p : Int) ^ (N - 1) := by
    have hle := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ (gap : Int)) (by omega : 0 ≤ (p : Int) ^ (N - 1))
    simpa using hle
  simp only [Int.natCast_one, Int.one_mul] at h2
  omega

/-- Auxiliary `sumRange` splitting helper. -/
private theorem sumRange_succ_local (f : Nat → Int) (s n : Nat) :
    sumRange f s (n + 1) = sumRange f s n + f (s + n) := rfl

private theorem sumRange_zero_local (f : Nat → Int) (s : Nat) :
    sumRange f s 0 = 0 := rfl

private theorem sumRange_congr_local {f g : Nat → Int} {s n : Nat}
    (h : ∀ i, i < n → f (s + i) = g (s + i)) :
    sumRange f s n = sumRange g s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ_local, sumRange_succ_local, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumRange_add_local (f g : Nat → Int) (s n : Nat) :
    sumRange (fun i => f i + g i) s n = sumRange f s n + sumRange g s n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ_local, sumRange_succ_local, sumRange_succ_local, ih]
    omega

private theorem sumRange_const_mul_local (c : Int) (f : Nat → Int) (s n : Nat) :
    sumRange (fun i => c * f i) s n = c * sumRange f s n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ_local, sumRange_succ_local, ih, Int.mul_add]

private theorem sumRange_zero_fn_local (s n : Nat) :
    sumRange (fun _ => (0 : Int)) s n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRange_succ_local, ih]; omega

/-- Tail of `scaledPartialSum`: `S_{M + i}(f) = p^i · S_M(f) + q^M · tail`, where the tail is
bounded by `i · B · p^i` whenever `|f_n| ≤ B` and `q ≤ p`. -/
theorem scaledPartialSum_split_tail (f : Nat → Int) (q p M i : Nat) :
    ∃ T : Int,
      scaledPartialSum f q p (M + i) =
        (p : Int) ^ i * scaledPartialSum f q p M + (q : Int) ^ M * T ∧
      (∀ B : Nat, 1 ≤ p → q ≤ p → (∀ n, Int.natAbs (f n) ≤ B) →
        Int.natAbs T ≤ i * B * p ^ i) := by
  induction i with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · simp
    · intro _ _ _ _; simp
  | succ i ih =>
    rcases ih with ⟨T, heq, hbd⟩
    refine ⟨(p : Int) * T + f (M + i) * (q : Int) ^ i, ?_, ?_⟩
    · have hstep : scaledPartialSum f q p (M + (i + 1)) =
          (p : Int) * scaledPartialSum f q p (M + i) + f (M + i) * (q : Int) ^ (M + i) := rfl
      rw [hstep, heq, Int.mul_add, Int.mul_add]
      have h1 : (p : Int) * ((p : Int) ^ i * scaledPartialSum f q p M) =
          (p : Int) ^ (i + 1) * scaledPartialSum f q p M := by
        rw [Int.pow_succ]; ac_rfl
      have h2 : (p : Int) * ((q : Int) ^ M * T) = (q : Int) ^ M * ((p : Int) * T) := by ac_rfl
      have h3 : f (M + i) * (q : Int) ^ (M + i) = (q : Int) ^ M * (f (M + i) * (q : Int) ^ i) := by
        rw [Int.pow_add]; ac_rfl
      omega
    · intro B hp1 hqp hfB
      have hT := hbd B hp1 hqp hfB
      have htri : Int.natAbs ((p : Int) * T + f (M + i) * (q : Int) ^ i) ≤
          Int.natAbs ((p : Int) * T) + Int.natAbs (f (M + i) * (q : Int) ^ i) :=
        Int.natAbs_add_le _ _
      have hA : Int.natAbs ((p : Int) * T) ≤ i * B * p ^ (i + 1) := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        calc p * Int.natAbs T ≤ p * (i * B * p ^ i) := Nat.mul_le_mul_left p hT
          _ = i * B * p ^ (i + 1) := by rw [Nat.pow_succ]; ac_rfl
      have hB' : Int.natAbs (f (M + i) * (q : Int) ^ i) ≤ B * p ^ (i + 1) := by
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have hqle : q ^ i ≤ p ^ i := Nat.pow_le_pow_left hqp i
        have hp_le : p ^ i ≤ p ^ (i + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ i)
        calc Int.natAbs (f (M + i)) * q ^ i ≤ B * p ^ i := Nat.mul_le_mul (hfB (M + i)) hqle
          _ ≤ B * p ^ (i + 1) := Nat.mul_le_mul_left B hp_le
      have hsum : i * B * p ^ (i + 1) + B * p ^ (i + 1) = (i + 1) * B * p ^ (i + 1) := by
        rw [Nat.add_mul i 1, Nat.one_mul, Nat.add_mul]
      omega

/-- Exact scaled partial sum of a shifted series `n ↦ if n < i then 0 else f (n - i)`. -/
theorem scaledPartialSum_shift (f : Nat → Int) (q p i N : Nat) (hi : i ≤ N) :
    scaledPartialSum (fun n => if n < i then 0 else f (n - i)) q p (N + 1) =
      (q : Int) ^ i * scaledPartialSum f q p (N + 1 - i) := by
  induction N with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp [scaledPartialSum]
  | succ N ih =>
    by_cases hlt : i ≤ N
    · have hstep : scaledPartialSum (fun n => if n < i then 0 else f (n - i)) q p (N + 2) =
          (p : Int) * scaledPartialSum (fun n => if n < i then 0 else f (n - i)) q p (N + 1) +
          (if N + 1 < i then 0 else f (N + 1 - i)) * (q : Int) ^ (N + 1) := rfl
      rw [hstep, ih hlt]
      have hnotlt : ¬ (N + 1 < i) := by omega
      simp only [hnotlt, ↓reduceIte]
      have hsub : N + 2 - i = (N + 1 - i) + 1 := by omega
      rw [hsub]
      have hstepR : scaledPartialSum f q p ((N + 1 - i) + 1) =
          (p : Int) * scaledPartialSum f q p (N + 1 - i) + f (N + 1 - i) * (q : Int) ^ (N + 1 - i) := rfl
      rw [hstepR, Int.mul_add]
      have h1 : (p : Int) * ((q : Int) ^ i * scaledPartialSum f q p (N + 1 - i)) =
          (q : Int) ^ i * ((p : Int) * scaledPartialSum f q p (N + 1 - i)) := by ac_rfl
      have h2 : f (N + 1 - i) * (q : Int) ^ (N + 1) =
          (q : Int) ^ i * (f (N + 1 - i) * (q : Int) ^ (N + 1 - i)) := by
        have hexp : i + (N + 1 - i) = N + 1 := by omega
        calc f (N + 1 - i) * (q : Int) ^ (N + 1)
            = f (N + 1 - i) * (q : Int) ^ (i + (N + 1 - i)) := by rw [hexp]
          _ = f (N + 1 - i) * ((q : Int) ^ i * (q : Int) ^ (N + 1 - i)) := by rw [Int.pow_add]
          _ = (q : Int) ^ i * (f (N + 1 - i) * (q : Int) ^ (N + 1 - i)) := by ac_rfl
      omega
    · have heq : i = N + 1 := by omega
      subst heq
      have hzero : ∀ M, M ≤ N + 1 →
          scaledPartialSum (fun n => if n < N + 1 then 0 else f (n - (N + 1))) q p M = 0 := by
        intro M hM
        induction M with
        | zero => rfl
        | succ M ihM =>
          have hs : scaledPartialSum (fun n => if n < N + 1 then 0 else f (n - (N + 1))) q p (M + 1) =
              (p : Int) * scaledPartialSum (fun n => if n < N + 1 then 0 else f (n - (N + 1))) q p M +
              (if M < N + 1 then 0 else f (M - (N + 1))) * (q : Int) ^ M := rfl
          rw [hs, ihM (by omega)]
          have hltM : M < N + 1 := by omega
          simp [hltM]
      have hstep : scaledPartialSum (fun n => if n < N + 1 then 0 else f (n - (N + 1))) q p (N + 2) =
          (p : Int) * scaledPartialSum (fun n => if n < N + 1 then 0 else f (n - (N + 1))) q p (N + 1) +
          (if N + 1 < N + 1 then 0 else f (N + 1 - (N + 1))) * (q : Int) ^ (N + 1) := rfl
      rw [hstep, hzero (N + 1) (Nat.le_refl _)]
      have hsub1 : N + 2 - (N + 1) = 1 := by omega
      rw [hsub1]
      simp [scaledPartialSum, Int.mul_comm]

/-- Helper: `polyCoeff P i = 0` for `i ≥ P.length`. -/
theorem polyCoeff_eq_zero_of_ge (P : IntPoly) {i : Nat} (hi : P.length ≤ i) :
    polyCoeff P i = 0 := by
  unfold polyCoeff
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rfl

/-- Helper: `polyNorm1` bounds the sum of absolute coefficients up to `D`. -/
private theorem foldl_abs_ge (L : List Int) (init : Nat) :
    L.foldl (fun acc c => acc + Int.natAbs c) init =
      init + L.foldl (fun acc c => acc + Int.natAbs c) 0 := by
  induction L generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + Int.natAbs x), ih (Int.natAbs x)]
    omega

theorem natAbs_polyCoeff_le_polyNorm1 (P : IntPoly) (i : Nat) :
    Int.natAbs (polyCoeff P i) ≤ polyNorm1 P := by
  induction P generalizing i with
  | nil => simp [polyCoeff, polyNorm1]
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [polyCoeff, List.getD_cons_zero, polyNorm1, List.foldl_cons, Nat.zero_add]
      rw [foldl_abs_ge]
      omega
    | succ i =>
      simp only [polyCoeff, List.getD_cons_succ, polyNorm1, List.foldl_cons, Nat.zero_add]
      rw [foldl_abs_ge]
      have h := ih i
      unfold polyCoeff polyNorm1 at h
      omega

/-- Exact upper bound on `|polyEvalScaled P q p D|` when `q ≤ p`. -/
theorem natAbs_polyEvalScaled_le (P : IntPoly) {q p : Nat} (hqp : q ≤ p) (D : Nat) :
    Int.natAbs (polyEvalScaled P q p D) ≤ (D + 1) * polyNorm1 P * p ^ D := by
  unfold polyEvalScaled
  induction D with
  | zero =>
    simp only [scaledPartialSum, Int.mul_zero, Int.zero_add, Int.pow_zero, Int.mul_one,
      Nat.zero_add, Nat.one_mul, Nat.pow_zero, Nat.mul_one]
    exact natAbs_polyCoeff_le_polyNorm1 P 0
  | succ D ih =>
    have hstep : scaledPartialSum (polyCoeff P) q p (D + 2) =
        (p : Int) * scaledPartialSum (polyCoeff P) q p (D + 1) +
        polyCoeff P (D + 1) * (q : Int) ^ (D + 1) := rfl
    rw [hstep]
    have htri := Int.natAbs_add_le
      ((p : Int) * scaledPartialSum (polyCoeff P) q p (D + 1))
      (polyCoeff P (D + 1) * (q : Int) ^ (D + 1))
    have h1 : Int.natAbs ((p : Int) * scaledPartialSum (polyCoeff P) q p (D + 1)) ≤
        (D + 1) * polyNorm1 P * p ^ (D + 1) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      calc p * Int.natAbs (scaledPartialSum (polyCoeff P) q p (D + 1))
          ≤ p * ((D + 1) * polyNorm1 P * p ^ D) := Nat.mul_le_mul_left p ih
        _ = (D + 1) * polyNorm1 P * p ^ (D + 1) := by rw [Nat.pow_succ]; ac_rfl
    have h2 : Int.natAbs (polyCoeff P (D + 1) * (q : Int) ^ (D + 1)) ≤
        polyNorm1 P * p ^ (D + 1) := by
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.mul_le_mul (natAbs_polyCoeff_le_polyNorm1 P (D + 1))
        (Nat.pow_le_pow_left hqp (D + 1))
    have hsum : (D + 1) * polyNorm1 P * p ^ (D + 1) + polyNorm1 P * p ^ (D + 1) =
        (D + 1 + 1) * polyNorm1 P * p ^ (D + 1) := by
      calc (D + 1) * polyNorm1 P * p ^ (D + 1) + polyNorm1 P * p ^ (D + 1)
          = ((D + 1) * polyNorm1 P + 1 * polyNorm1 P) * p ^ (D + 1) := by
              rw [Nat.one_mul, ← Nat.add_mul]
        _ = (D + 1 + 1) * polyNorm1 P * p ^ (D + 1) := by rw [← Nat.add_mul]
    exact Nat.le_trans htri (Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq hsum))

/-- **Exact Polynomial–Power-Series Product Identity (Both `q^{N+1}`-Adic and Archimedean):**
For any polynomial `R ∈ ℤ[z]` of degree `≤ D` (`∀ i > D, polyCoeff R i = 0`), any sequence
`f : Nat → Int`, and any `N ≥ D`:
`polyEvalScaled R q p D · S_{N+1}(f) - p^D · S_{N+1}(R * f) = q^{N + 1} · E`,
where `|E| ≤ (D + 1)^2 · polyNorm1 R · B · p^D` whenever `q ≤ p` and `∀ n, |f n| ≤ B`. -/
theorem scaledPartialSum_cauchy_poly (R : IntPoly) (f : Nat → Int) (q p D N : Nat)
    (hdeg : ∀ i, D < i → polyCoeff R i = 0) (hDN : D ≤ N) :
    ∃ E : Int,
      polyEvalScaled R q p D * scaledPartialSum f q p (N + 1) -
        (p : Int) ^ D * scaledPartialSum (cauchyCoeff (polyCoeff R) f) q p (N + 1) =
        (q : Int) ^ (N + 1) * E ∧
      (∀ B : Nat, 1 ≤ p → q ≤ p → (∀ n, Int.natAbs (f n) ≤ B) →
        Int.natAbs E ≤ (D + 1) * (D + 1) * polyNorm1 R * B * p ^ D) := by
  have hcauchy_split : ∀ (K : Nat), K ≤ D →
      ∃ E : Int,
        scaledPartialSum (polyCoeff R) q p (K + 1) * scaledPartialSum f q p (N + 1) -
          (p : Int) ^ K * scaledPartialSum
            (fun n => sumRange (fun i => polyCoeff R i * (if n < i then 0 else f (n - i))) 0 (K + 1))
            q p (N + 1) =
          (q : Int) ^ (N + 1) * E ∧
        (∀ B : Nat, 1 ≤ p → q ≤ p → (∀ n, Int.natAbs (f n) ≤ B) →
          Int.natAbs E ≤ (K + 1) * (K + 1) * polyNorm1 R * B * p ^ K) := by
    intro K
    induction K with
    | zero =>
      intro _
      refine ⟨0, ?_, ?_⟩
      · have hfn : (fun n => sumRange (fun i => polyCoeff R i * (if n < i then 0 else f (n - i))) 0 1) =
            (fun n => polyCoeff R 0 * f n) := by
          funext n; simp [sumRange]
        rw [hfn, scaledPartialSum_const_mul]
        simp [scaledPartialSum]
      · intro _ _ _ _; simp
    | succ K ih =>
      intro hKD
      rcases ih (by omega) with ⟨Eprev, heq_prev, hbd_prev⟩
      have hK : K + 1 ≤ N := by omega
      rcases scaledPartialSum_split_tail f q p (N + 1 - (K + 1)) (K + 1) with ⟨T, hT_eq, hT_bd⟩
      have hsub_add : N + 1 - (K + 1) + (K + 1) = N + 1 := by omega
      rw [hsub_add] at hT_eq
      refine ⟨(p : Int) * Eprev + polyCoeff R (K + 1) * T, ?_, ?_⟩
      · have hRstep : scaledPartialSum (polyCoeff R) q p (K + 2) =
            (p : Int) * scaledPartialSum (polyCoeff R) q p (K + 1) +
            polyCoeff R (K + 1) * (q : Int) ^ (K + 1) := rfl
        have hfn_split :
            (fun n => sumRange (fun i => polyCoeff R i * (if n < i then 0 else f (n - i))) 0 (K + 2)) =
            (fun n =>
              sumRange (fun i => polyCoeff R i * (if n < i then 0 else f (n - i))) 0 (K + 1) +
              polyCoeff R (K + 1) * (if n < K + 1 then 0 else f (n - (K + 1)))) := by
          funext n; simp [sumRange]
        rw [hRstep, hfn_split, scaledPartialSum_add, scaledPartialSum_const_mul,
            scaledPartialSum_shift f q p (K + 1) N hK]
        have hpK : (p : Int) ^ (K + 1) = (p : Int) * (p : Int) ^ K := by
          rw [Int.pow_succ, Int.mul_comm]
        have hqN : (q : Int) ^ (K + 1) * (q : Int) ^ (N + 1 - (K + 1)) = (q : Int) ^ (N + 1) := by
          rw [← Int.pow_add]; congr 1; omega
        have hterm1 : (p : Int) * scaledPartialSum (polyCoeff R) q p (K + 1) *
            scaledPartialSum f q p (N + 1) -
            (p : Int) ^ (K + 1) *
              scaledPartialSum (fun n => sumRange (fun i => polyCoeff R i * (if n < i then 0 else f (n - i))) 0 (K + 1)) q p (N + 1) =
            (q : Int) ^ (N + 1) * ((p : Int) * Eprev) := by
          rw [hpK]
          have hl : (p : Int) * scaledPartialSum (polyCoeff R) q p (K + 1) * scaledPartialSum f q p (N + 1) -
              (p : Int) * (p : Int) ^ K *
                scaledPartialSum (fun n => sumRange (fun i => polyCoeff R i * (if n < i then 0 else f (n - i))) 0 (K + 1)) q p (N + 1) =
              (p : Int) * (scaledPartialSum (polyCoeff R) q p (K + 1) * scaledPartialSum f q p (N + 1) -
                (p : Int) ^ K *
                  scaledPartialSum (fun n => sumRange (fun i => polyCoeff R i * (if n < i then 0 else f (n - i))) 0 (K + 1)) q p (N + 1)) := by
            rw [Int.mul_sub]; ac_rfl
          rw [hl, heq_prev]; ac_rfl
        have hterm2 : polyCoeff R (K + 1) * (q : Int) ^ (K + 1) * scaledPartialSum f q p (N + 1) -
            (p : Int) ^ (K + 1) * (polyCoeff R (K + 1) * ((q : Int) ^ (K + 1) * scaledPartialSum f q p (N + 1 - (K + 1)))) =
            (q : Int) ^ (N + 1) * (polyCoeff R (K + 1) * T) := by
          rw [hT_eq, Int.mul_add]
          have ha : polyCoeff R (K + 1) * (q : Int) ^ (K + 1) *
              ((p : Int) ^ (K + 1) * scaledPartialSum f q p (N + 1 - (K + 1))) =
              (p : Int) ^ (K + 1) * (polyCoeff R (K + 1) * ((q : Int) ^ (K + 1) * scaledPartialSum f q p (N + 1 - (K + 1)))) := by
            ac_rfl
          have hb : polyCoeff R (K + 1) * (q : Int) ^ (K + 1) * ((q : Int) ^ (N + 1 - (K + 1)) * T) =
              (q : Int) ^ (N + 1) * (polyCoeff R (K + 1) * T) := by
            calc polyCoeff R (K + 1) * (q : Int) ^ (K + 1) * ((q : Int) ^ (N + 1 - (K + 1)) * T)
                = ((q : Int) ^ (K + 1) * (q : Int) ^ (N + 1 - (K + 1))) * (polyCoeff R (K + 1) * T) := by ac_rfl
              _ = (q : Int) ^ (N + 1) * (polyCoeff R (K + 1) * T) := by rw [hqN]
          omega
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        omega
      · intro B hp1 hqp hfB
        have h1 := hbd_prev B hp1 hqp hfB
        have h2 := hT_bd B hp1 hqp hfB
        have htri := Int.natAbs_add_le ((p : Int) * Eprev) (polyCoeff R (K + 1) * T)
        have hA : Int.natAbs ((p : Int) * Eprev) ≤ (K + 1) * (K + 1) * polyNorm1 R * B * p ^ (K + 1) := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          calc p * Int.natAbs Eprev
              ≤ p * ((K + 1) * (K + 1) * polyNorm1 R * B * p ^ K) := Nat.mul_le_mul_left p h1
            _ = (K + 1) * (K + 1) * polyNorm1 R * B * p ^ (K + 1) := by rw [Nat.pow_succ]; ac_rfl
        have hB' : Int.natAbs (polyCoeff R (K + 1) * T) ≤
            (K + 1) * polyNorm1 R * B * p ^ (K + 1) := by
          rw [Int.natAbs_mul]
          calc Int.natAbs (polyCoeff R (K + 1)) * Int.natAbs T
              ≤ polyNorm1 R * ((K + 1) * B * p ^ (K + 1)) :=
                Nat.mul_le_mul (natAbs_polyCoeff_le_polyNorm1 R (K + 1)) h2
            _ = (K + 1) * polyNorm1 R * B * p ^ (K + 1) := by ac_rfl
        have hsq : (K + 1) * (K + 1) + (K + 1) ≤ (K + 1 + 1) * (K + 1 + 1) := by
          have h1' : (K + 1 + 1) * (K + 1 + 1) = (K + 1) * (K + 1) + 2 * (K + 1) + 1 := by
            rw [Nat.add_mul (K + 1) 1, Nat.one_mul, Nat.mul_add (K + 1) (K + 1) 1, Nat.mul_one]; omega
          omega
        let W := polyNorm1 R * B * p ^ (K + 1)
        have hA' : Int.natAbs ((p : Int) * Eprev) ≤ ((K + 1) * (K + 1)) * W := by
          have : (K + 1) * (K + 1) * polyNorm1 R * B * p ^ (K + 1) = ((K + 1) * (K + 1)) * W := by
            dsimp only [W]; ac_rfl
          omega
        have hB'' : Int.natAbs (polyCoeff R (K + 1) * T) ≤ (K + 1) * W := by
          have : (K + 1) * polyNorm1 R * B * p ^ (K + 1) = (K + 1) * W := by
            dsimp only [W]; ac_rfl
          omega
        have hgoal_eq : ((K + 1 + 1) * (K + 1 + 1)) * W =
            (K + 1 + 1) * (K + 1 + 1) * polyNorm1 R * B * p ^ (K + 1) := by
          dsimp only [W]; ac_rfl
        calc Int.natAbs ((p : Int) * Eprev + polyCoeff R (K + 1) * T)
            ≤ ((K + 1) * (K + 1)) * W + (K + 1) * W := Nat.le_trans htri (Nat.add_le_add hA' hB'')
          _ = ((K + 1) * (K + 1) + (K + 1)) * W := (Nat.add_mul _ _ _).symm
          _ ≤ ((K + 1 + 1) * (K + 1 + 1)) * W := Nat.mul_le_mul_right W hsq
          _ = (K + 1 + 1) * (K + 1 + 1) * polyNorm1 R * B * p ^ (K + 1) := hgoal_eq
  rcases hcauchy_split D (Nat.le_refl D) with ⟨E, hEq, hBd⟩
  have hcauchy_eq : (fun n => sumRange (fun i => polyCoeff R i * (if n < i then 0 else f (n - i))) 0 (D + 1)) =
      cauchyCoeff (polyCoeff R) f := by
    funext n
    unfold cauchyCoeff
    by_cases hn : n ≤ D
    · have hpad : ∀ m, n + 1 ≤ m →
          sumRange (fun i => polyCoeff R i * (if n < i then 0 else f (n - i))) 0 m =
          sumRange (fun i => polyCoeff R i * f (n - i)) 0 (n + 1) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          by_cases heq : m = n
          · subst heq
            apply sumRange_congr_local
            intro i hi
            have hnot : ¬ (m < i) := by omega
            simp [hnot]
          · rw [sumRange_succ_local, ihm (by omega)]
            simp only [Nat.zero_add]
            have hlt : n < m := by omega
            simp [hlt]
      exact hpad (D + 1) (by omega)
    · have hpad : ∀ m, D + 1 ≤ m →
          sumRange (fun i => polyCoeff R i * f (n - i)) 0 m =
          sumRange (fun i => polyCoeff R i * (if n < i then 0 else f (n - i))) 0 (D + 1) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          by_cases heq : m = D
          · subst heq
            apply sumRange_congr_local
            intro i hi
            simp only [Nat.zero_add]
            have hnot : ¬ (n < i) := by omega
            simp [hnot]
          · rw [sumRange_succ_local, ihm (by omega), hdeg (0 + m) (by omega)]
            simp
      exact (hpad (n + 1) (by omega)).symm
  rw [hcauchy_eq] at hEq
  exact ⟨E, hEq, hBd⟩

/-- Helper: exact scaled partial sum of a polynomial `P` of degree `≤ D` at horizon `N + 1 ≥ D + 1`. -/
theorem scaledPartialSum_poly_of_ge (P : IntPoly) (q p D N : Nat)
    (hdeg : ∀ i, D < i → polyCoeff P i = 0) (hDN : D ≤ N) :
    scaledPartialSum (polyCoeff P) q p (N + 1) = (p : Int) ^ (N - D) * polyEvalScaled P q p D := by
  induction N with
  | zero =>
    have hD0 : D = 0 := by omega
    subst hD0
    simp [polyEvalScaled]
  | succ N ih =>
    by_cases hle : D ≤ N
    · have hstep : scaledPartialSum (polyCoeff P) q p (N + 2) =
          (p : Int) * scaledPartialSum (polyCoeff P) q p (N + 1) +
          polyCoeff P (N + 1) * (q : Int) ^ (N + 1) := rfl
      rw [hstep, hdeg (N + 1) (by omega), Int.zero_mul, Int.add_zero, ih hle]
      have hsub : N + 1 - D = (N - D) + 1 := by omega
      rw [hsub, Int.pow_succ]; ac_rfl
    · have heq : D = N + 1 := by omega
      subst heq
      simp [polyEvalScaled]

/-- Helper: `(p · z - q)` is a non-zero-divisor on `ℤ[[z]]` whenever `q ≥ 1`. -/
private theorem linear_factor_cancel_series {p q : Nat} (hq : 1 ≤ q) {g : Nat → Int}
    (hzero : ∀ n, (if n = 0 then -((q : Int)) * g 0 else (p : Int) * g (n - 1) - (q : Int) * g n) = 0) :
    ∀ n, g n = 0 := by
  intro n
  induction n with
  | zero =>
    have h0 := hzero 0
    simp only [↓reduceIte] at h0
    have hqne : -((q : Int)) ≠ 0 := by omega
    exact (Int.mul_eq_zero.mp h0).resolve_left hqne
  | succ n ih =>
    have h1 := hzero (n + 1)
    have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
    simp only [hne, ↓reduceIte, Nat.add_sub_cancel, ih, Int.mul_zero, Int.zero_sub, Int.neg_eq_zero] at h1
    have hqne : (q : Int) ≠ 0 := by omega
    exact (Int.mul_eq_zero.mp h1).resolve_left hqne

/-- Helper: Gauss division by `(p z - q)` in `ℤ[z]` when `Nat.Coprime p q` and `P(q/p) = 0`. -/
private theorem poly_div_linear_factor {p q : Nat} (hcop : Nat.Coprime p q) (hp : 1 ≤ p) (_hq : 1 ≤ q) :
    ∀ (D : Nat) (P : IntPoly),
      (∀ i, D < i → polyCoeff P i = 0) →
      polyEvalScaled P q p D = 0 →
      ∃ Q : IntPoly,
        (∀ i, D ≤ i → polyCoeff Q i = 0) ∧
        (∀ n, polyCoeff P n =
          if n = 0 then -((q : Int)) * polyCoeff Q 0
          else (p : Int) * polyCoeff Q (n - 1) - (q : Int) * polyCoeff Q n) := by
  intro D
  induction D with
  | zero =>
    intro P hdeg heval
    refine ⟨[], fun _ _ => rfl, fun n => ?_⟩
    cases n with
    | zero =>
      simp only [polyEvalScaled, scaledPartialSum, Int.mul_zero, Int.zero_add, Int.pow_zero, Int.mul_one] at heval
      rw [heval]
      simp [polyCoeff]
    | succ n =>
      rw [hdeg (n + 1) (by omega)]
      simp [polyCoeff]
  | succ D ih =>
    intro P hdeg heval
    have hstep : (p : Int) * polyEvalScaled P q p D + polyCoeff P (D + 1) * (q : Int) ^ (D + 1) = 0 := by
      exact heval
    have hp_dvd_mul : (p : Int) ∣ polyCoeff P (D + 1) * (q : Int) ^ (D + 1) := by
      refine ⟨-polyEvalScaled P q p D, ?_⟩
      rw [Int.mul_neg]; omega
    have hcop_pow : Nat.Coprime p (q ^ (D + 1)) := hcop.pow_right (D + 1)
    have hp_dvd_nat : p ∣ Int.natAbs (polyCoeff P (D + 1)) := by
      have hd_nat : p ∣ Int.natAbs (polyCoeff P (D + 1)) * q ^ (D + 1) := by
        rcases hp_dvd_mul with ⟨k, hk⟩
        refine ⟨Int.natAbs k, ?_⟩
        have habs := congrArg Int.natAbs hk
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at habs
        exact habs
      exact hcop_pow.dvd_of_dvd_mul_right hd_nat
    have hp_dvd : (p : Int) ∣ polyCoeff P (D + 1) := by
      rcases hp_dvd_nat with ⟨k, hk⟩
      by_cases hsign : 0 ≤ polyCoeff P (D + 1)
      · refine ⟨(k : Int), ?_⟩; omega
      · refine ⟨-(k : Int), ?_⟩; rw [Int.mul_neg]; omega
    rcases hp_dvd with ⟨a, ha⟩
    let P' : IntPoly := List.ofFn (fun (i : Fin (D + 1)) =>
      if i.1 = D then polyCoeff P D + a * (q : Int) else polyCoeff P i.1)
    have hP'_coeff : ∀ i, polyCoeff P' i =
        if i ≤ D then (if i = D then polyCoeff P D + a * (q : Int) else polyCoeff P i) else 0 := by
      intro i
      by_cases hi : i < D + 1
      · change P'.getD i 0 = _
        rw [List.getD_eq_getElem?_getD]
        dsimp only [P']
        rw [List.getElem?_ofFn]
        simp only [hi, ↓reduceDIte, Option.getD_some, show i ≤ D by omega, ↓reduceIte]
      · have hge : P'.length ≤ i := by simp [P']; omega
        rw [polyCoeff_eq_zero_of_ge P' hge]
        have hnot : ¬ (i ≤ D) := by omega
        simp [hnot]
    have hP'_deg : ∀ i, D < i → polyCoeff P' i = 0 := by
      intro i hi; rw [hP'_coeff i]; simp [show ¬ (i ≤ D) by omega]
    have hP'_eval : polyEvalScaled P' q p D = 0 := by
      have hsame : ∀ k, k ≤ D → scaledPartialSum (polyCoeff P') q p k = scaledPartialSum (polyCoeff P) q p k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ihk =>
          have h1 : scaledPartialSum (polyCoeff P') q p (k + 1) =
              (p : Int) * scaledPartialSum (polyCoeff P') q p k + polyCoeff P' k * (q : Int) ^ k := rfl
          have h2 : scaledPartialSum (polyCoeff P) q p (k + 1) =
              (p : Int) * scaledPartialSum (polyCoeff P) q p k + polyCoeff P k * (q : Int) ^ k := rfl
          rw [h1, h2, ihk (by omega), hP'_coeff k]
          simp [show k ≤ D by omega, show k ≠ D by omega]
      have hD : polyEvalScaled P' q p D = polyEvalScaled P q p D + a * (q : Int) ^ (D + 1) := by
        unfold polyEvalScaled
        have h1 : scaledPartialSum (polyCoeff P') q p (D + 1) =
            (p : Int) * scaledPartialSum (polyCoeff P') q p D + polyCoeff P' D * (q : Int) ^ D := rfl
        have h2 : scaledPartialSum (polyCoeff P) q p (D + 1) =
            (p : Int) * scaledPartialSum (polyCoeff P) q p D + polyCoeff P D * (q : Int) ^ D := rfl
        rw [h1, h2, hsame D (Nat.le_refl D), hP'_coeff D]
        simp only [Nat.le_refl, ↓reduceIte, Int.add_mul]
        have hq1 : a * (q : Int) * (q : Int) ^ D = a * (q : Int) ^ (D + 1) := by
          rw [Int.pow_succ]; ac_rfl
        omega
      have hp_ne : (p : Int) ≠ 0 := by omega
      have hmul0 : (p : Int) * polyEvalScaled P' q p D = 0 := by
        rw [hD, Int.mul_add]
        have h1 : (p : Int) * (a * (q : Int) ^ (D + 1)) = polyCoeff P (D + 1) * (q : Int) ^ (D + 1) := by
          rw [ha, Int.mul_assoc]
        omega
      exact (Int.mul_eq_zero.mp hmul0).resolve_left hp_ne
    rcases ih P' hP'_deg hP'_eval with ⟨Q', hQ'_deg, hQ'_spec⟩
    let Q : IntPoly := List.ofFn (fun (i : Fin (D + 1)) =>
      if i.1 = D then a else polyCoeff Q' i.1)
    have hQ_coeff : ∀ i, polyCoeff Q i =
        if i ≤ D then (if i = D then a else polyCoeff Q' i) else 0 := by
      intro i
      by_cases hi : i < D + 1
      · change Q.getD i 0 = _
        rw [List.getD_eq_getElem?_getD]
        dsimp only [Q]
        rw [List.getElem?_ofFn]
        simp only [hi, ↓reduceDIte, Option.getD_some, show i ≤ D by omega, ↓reduceIte]
      · have hge : Q.length ≤ i := by simp [Q]; omega
        rw [polyCoeff_eq_zero_of_ge Q hge]
        simp [show ¬ (i ≤ D) by omega]
    refine ⟨Q, fun i hi => by rw [hQ_coeff i]; simp [show ¬ (i ≤ D) by omega], ?_⟩
    intro n
    have hsp := hQ'_spec n
    rw [hP'_coeff n] at hsp
    by_cases h0 : n = 0
    · subst h0
      simp only [Nat.zero_le, ↓reduceIte] at hsp ⊢
      rw [hQ_coeff 0]
      simp only [Nat.zero_le, ↓reduceIte]
      by_cases hD0 : D = 0
      · subst hD0
        simp only [↓reduceIte] at hsp ⊢
        have hq0 := hQ'_deg 0 (Nat.le_refl 0)
        rw [hq0, Int.mul_zero] at hsp
        rw [Int.neg_mul, Int.mul_comm (q : Int) a]
        omega
      · have hne : ¬ (0 = D) := fun h => hD0 h.symm
        simp only [hne, ↓reduceIte] at hsp ⊢
        exact hsp
    · simp only [h0, ↓reduceIte] at hsp ⊢
      rw [hQ_coeff (n - 1), hQ_coeff n]
      by_cases hn_lt : n < D
      · simp only [show n ≤ D by omega, show n - 1 ≤ D by omega,
          show n ≠ D by omega, show n - 1 ≠ D by omega, ↓reduceIte] at hsp ⊢
        exact hsp
      · by_cases hnD : n = D
        · subst hnD
          simp only [Nat.le_refl, show n - 1 ≤ n by omega, show n - 1 ≠ n by omega, ↓reduceIte] at hsp ⊢
          have hqD := hQ'_deg n (Nat.le_refl n)
          rw [hqD, Int.mul_zero, Int.sub_zero] at hsp
          rw [Int.mul_comm (q : Int) a]
          omega
        · by_cases hnD1 : n = D + 1
          · subst hnD1
            simp only [Nat.add_sub_cancel, Nat.le_refl, show ¬ (D + 1 ≤ D) by omega, ↓reduceIte]
            rw [ha]; omega
          · have hgt : D + 1 < n := by omega
            rw [hdeg n hgt]
            simp [show ¬ (n - 1 ≤ D) by omega, show ¬ (n ≤ D) by omega]

/-- **Unconditional Rationality Bi-Place Value Equality (`t = 1`):**
Let `1 < q < p` with `gcd(p, q) = 1`, let `r ≥ 2` divide `q`, and let `f : Nat → Int` be a
bounded integer sequence (`∀ n, |f n| ≤ B`) with a **rational** generating series `R(z) F(z) = P(z)`.
If `F_r(q/p) = num / den` in `ℚ_r`, then `F_∞(q/p) = num / den` in `ℝ` (no bi-place gap is possible). -/
theorem rational_biplace_no_gap {r q p B : Nat} {f : Nat → Int} {num : Int} {den : Nat}
    (hr : 2 ≤ r) (hq : 1 ≤ q) (hqp : q < p) (hcop : Nat.Coprime p q) (hrq : r ∣ q)
    (hfB : ∀ n, Int.natAbs (f n) ≤ B)
    (hrat : IsRationalSeries f)
    (hradic : HasRAdicValue r q p f num den)
    (hgap : HasArchimedeanValueGap q p f num den) : False := by
  -- Strong induction on the degree bound D of the nonzero denominator R.
  have hmain : ∀ (D : Nat) (P R : IntPoly),
      (∀ i, D < i → polyCoeff R i = 0) →
      (∀ i, D < i → polyCoeff P i = 0) →
      (∃ i, polyCoeff R i ≠ 0) →
      (∀ n, cauchyCoeff (polyCoeff R) f n = polyCoeff P n) →
      False := by
    intro D
    induction D using Nat.strongRecOn with
    | ind D ih =>
      intro P R hdegR hdegP hRnz hEq
      have hp1 : 1 ≤ p := by omega
      -- First check whether R(q/p) = 0.
      by_cases hR0 : polyEvalScaled R q p D = 0
      · have hP0 : polyEvalScaled P q p D = 0 := by
          refine Classical.byContradiction (fun hPne => ?_)
          let C0 := (D + 1) * (D + 1) * polyNorm1 R * B * p ^ D * q
          let C := C0 + 1
          rcases exists_pow_beats_const_mul hq hqp C with ⟨M, hM⟩
          let N := max D M
          rcases scaledPartialSum_cauchy_poly R f q p D N hdegR (Nat.le_max_left D M) with ⟨E, hEeq, hEbd⟩
          have hfn_eq : cauchyCoeff (polyCoeff R) f = polyCoeff P := funext hEq
          rw [hfn_eq, hR0, Int.zero_mul, Int.zero_sub,
              scaledPartialSum_poly_of_ge P q p D N hdegP (Nat.le_max_left D M)] at hEeq
          have hEabs := hEbd B hp1 (by omega) hfB
          have habs := congrArg Int.natAbs hEeq
          rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
              Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
              Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at habs
          have hPge : 1 ≤ Int.natAbs (polyEvalScaled P q p D) := Int.natAbs_pos.mpr hPne
          have hleft : p ^ N ≤ p ^ D * (p ^ (N - D) * Int.natAbs (polyEvalScaled P q p D)) := by
            calc p ^ N = p ^ (D + (N - D)) := by congr 1; omega
              _ = p ^ D * p ^ (N - D) := Nat.pow_add p D (N - D)
              _ = p ^ D * (p ^ (N - D) * 1) := by rw [Nat.mul_one]
              _ ≤ p ^ D * (p ^ (N - D) * Int.natAbs (polyEvalScaled P q p D)) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hPge)
          have hright : q ^ (N + 1) * Int.natAbs E < C * q ^ N := by
            have h1 : q ^ (N + 1) * Int.natAbs E ≤ C0 * q ^ N := by
              rw [Nat.pow_succ]
              calc q ^ N * q * Int.natAbs E
                  ≤ q ^ N * q * ((D + 1) * (D + 1) * polyNorm1 R * B * p ^ D) :=
                    Nat.mul_le_mul_left _ hEabs
                _ = C0 * q ^ N := by dsimp only [C0]; ac_rfl
            have hqpos : 0 < q ^ N := Nat.pow_pos (by omega)
            have h2 : C0 * q ^ N < C * q ^ N := by
              have hC : C * q ^ N = C0 * q ^ N + q ^ N := by
                dsimp only [C]; rw [Nat.add_mul, Nat.one_mul]
              omega
            omega
          have hpow_mono : C * q ^ N ≤ p ^ N := by
            have hle : M ≤ N := Nat.le_max_right D M
            calc C * q ^ N = C * (q ^ M * q ^ (N - M)) := by rw [← Nat.pow_add]; congr 2; omega
              _ = (C * q ^ M) * q ^ (N - M) := by ac_rfl
              _ ≤ p ^ M * p ^ (N - M) := Nat.mul_le_mul hM (Nat.pow_le_pow_left (by omega) _)
              _ = p ^ N := by rw [← Nat.pow_add]; congr 1; omega
          omega
        -- Divide both R and P by (p z - q) to strictly drop the degree bound!
        rcases D with _ | D'
        · rcases hRnz with ⟨i, hi⟩
          cases i with
          | zero =>
            simp only [polyEvalScaled, scaledPartialSum, Int.mul_zero, Int.zero_add,
              Int.pow_zero, Int.mul_one] at hR0
            exact hi hR0
          | succ i => exact hi (hdegR (i + 1) (by omega))
        · rcases poly_div_linear_factor hcop hp1 hq (D' + 1) R hdegR hR0 with ⟨R', hR'deg, hR'spec⟩
          rcases poly_div_linear_factor hcop hp1 hq (D' + 1) P hdegP hP0 with ⟨P', hP'deg, hP'spec⟩
          have hR'nz : ∃ i, polyCoeff R' i ≠ 0 := by
            rcases hRnz with ⟨i, hi⟩
            have hs := hR'spec i
            cases i with
            | zero =>
              simp only [↓reduceIte] at hs
              exact ⟨0, fun h0 => hi (by rw [hs, h0, Int.mul_zero])⟩
            | succ i =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hs
              by_cases h1 : polyCoeff R' i = 0
              · by_cases h2 : polyCoeff R' (i + 1) = 0
                · exact False.elim (hi (by rw [hs, h1, h2]; simp))
                · exact ⟨i + 1, h2⟩
              · exact ⟨i, h1⟩
          -- Show (p z - q) * (R' * f - P') = 0, hence R' * f = P'.
          have hEq' : ∀ n, cauchyCoeff (polyCoeff R') f n = polyCoeff P' n := by
            let g : Nat → Int := fun n => cauchyCoeff (polyCoeff R') f n - polyCoeff P' n
            have hg0 : ∀ n, (if n = 0 then -((q : Int)) * g 0 else (p : Int) * g (n - 1) - (q : Int) * g n) = 0 := by
              intro n
              have hRf := hEq n
              rw [hP'spec n] at hRf
              cases n with
              | zero =>
                simp only [↓reduceIte, g, cauchyCoeff, sumRange, Int.zero_add, Nat.add_zero] at hRf ⊢
                rw [hR'spec 0] at hRf
                simp only [↓reduceIte, Nat.sub_zero] at hRf ⊢
                rw [Int.mul_sub]
                have h1 : -((q : Int)) * (polyCoeff R' 0 * f 0) = -((q : Int)) * polyCoeff R' 0 * f 0 := by ac_rfl
                omega
              | succ n =>
                simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, g] at hRf ⊢
                have hexp : cauchyCoeff (polyCoeff R) f (n + 1) =
                    (p : Int) * cauchyCoeff (polyCoeff R') f n - (q : Int) * cauchyCoeff (polyCoeff R') f (n + 1) := by
                  unfold cauchyCoeff
                  have hsplit : sumRange (fun i => polyCoeff R i * f (n + 1 - i)) 0 (n + 2) =
                      sumRange (fun i => polyCoeff R i * f (n + 1 - i)) 0 1 +
                      sumRange (fun i => polyCoeff R (i + 1) * f (n - i)) 0 (n + 1) := by
                    have hshift : ∀ m, sumRange (fun i => polyCoeff R i * f (n + 1 - i)) 0 (m + 1) =
                        polyCoeff R 0 * f (n + 1) +
                        sumRange (fun i => polyCoeff R (i + 1) * f (n - i)) 0 m := by
                      intro m
                      induction m with
                      | zero => simp [sumRange]
                      | succ m ihm =>
                        have hL : sumRange (fun i => polyCoeff R i * f (n + 1 - i)) 0 (m + 2) =
                            sumRange (fun i => polyCoeff R i * f (n + 1 - i)) 0 (m + 1) +
                            polyCoeff R (m + 1) * f (n + 1 - (m + 1)) := by
                          simp only [sumRange_succ_local, Nat.zero_add]
                        have hR' : sumRange (fun i => polyCoeff R (i + 1) * f (n - i)) 0 (m + 1) =
                            sumRange (fun i => polyCoeff R (i + 1) * f (n - i)) 0 m +
                            polyCoeff R (m + 1) * f (n - m) := by
                          simp only [sumRange_succ_local, Nat.zero_add]
                        rw [hL, hR', ihm]
                        have hsub : n + 1 - (m + 1) = n - m := by omega
                        rw [hsub]; omega
                    have hs := hshift (n + 1)
                    simp only [sumRange, Int.zero_add] at hs ⊢
                    exact hs
                  rw [hsplit]
                  have hterm0 : sumRange (fun i => polyCoeff R i * f (n + 1 - i)) 0 1 =
                      -((q : Int)) * (polyCoeff R' 0 * f (n + 1)) := by
                    simp only [sumRange, Int.zero_add, hR'spec 0, ↓reduceIte]
                    ac_rfl
                  have hrest : sumRange (fun i => polyCoeff R (i + 1) * f (n - i)) 0 (n + 1) =
                      (p : Int) * sumRange (fun i => polyCoeff R' i * f (n - i)) 0 (n + 1) -
                      (q : Int) * sumRange (fun i => polyCoeff R' (i + 1) * f (n - i)) 0 (n + 1) := by
                    have hcongr : sumRange (fun i => polyCoeff R (i + 1) * f (n - i)) 0 (n + 1) =
                        sumRange (fun i => (p : Int) * (polyCoeff R' i * f (n - i)) +
                          (-((q : Int))) * (polyCoeff R' (i + 1) * f (n - i))) 0 (n + 1) := by
                      apply sumRange_congr_local
                      intro i _
                      simp only [Nat.zero_add, hR'spec (i + 1), Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
                      rw [Int.sub_mul, Int.neg_mul]
                      have ha : (p : Int) * polyCoeff R' i * f (n - i) = (p : Int) * (polyCoeff R' i * f (n - i)) := by ac_rfl
                      have hb : (q : Int) * polyCoeff R' (i + 1) * f (n - i) = (q : Int) * (polyCoeff R' (i + 1) * f (n - i)) := by ac_rfl
                      omega
                    rw [hcongr, sumRange_add_local, sumRange_const_mul_local, sumRange_const_mul_local, Int.neg_mul]
                    omega
                  have hfull : sumRange (fun i => polyCoeff R' i * f (n + 1 - i)) 0 (n + 2) =
                      polyCoeff R' 0 * f (n + 1) +
                      sumRange (fun i => polyCoeff R' (i + 1) * f (n - i)) 0 (n + 1) := by
                    have hshift : ∀ m, sumRange (fun i => polyCoeff R' i * f (n + 1 - i)) 0 (m + 1) =
                        polyCoeff R' 0 * f (n + 1) +
                        sumRange (fun i => polyCoeff R' (i + 1) * f (n - i)) 0 m := by
                      intro m
                      induction m with
                      | zero => simp [sumRange]
                      | succ m ihm =>
                        have hL : sumRange (fun i => polyCoeff R' i * f (n + 1 - i)) 0 (m + 2) =
                            sumRange (fun i => polyCoeff R' i * f (n + 1 - i)) 0 (m + 1) +
                            polyCoeff R' (m + 1) * f (n + 1 - (m + 1)) := by
                          simp only [sumRange_succ_local, Nat.zero_add]
                        have hR' : sumRange (fun i => polyCoeff R' (i + 1) * f (n - i)) 0 (m + 1) =
                            sumRange (fun i => polyCoeff R' (i + 1) * f (n - i)) 0 m +
                            polyCoeff R' (m + 1) * f (n - m) := by
                          simp only [sumRange_succ_local, Nat.zero_add]
                        rw [hL, hR', ihm]
                        have hsub : n + 1 - (m + 1) = n - m := by omega
                        rw [hsub]; omega
                    exact hshift (n + 1)
                  rw [hterm0, hrest, hfull, Int.mul_add, Int.neg_mul]
                  omega
                rw [hexp] at hRf
                rw [Int.mul_sub, Int.mul_sub]
                omega
            intro n
            have h0 := linear_factor_cancel_series hq hg0 n
            dsimp only [g] at h0
            omega
          exact ih D' (Nat.lt_succ_self D') P' R'
            (fun i hi => hR'deg i (by omega)) (fun i hi => hP'deg i (by omega)) hR'nz hEq'
      · -- Base non-singular case: R(q/p) ≠ 0!
        -- Step 1 (r-adic): prove den * P_scaled = num * R_scaled.
        have hval_eq : (den : Int) * polyEvalScaled P q p D = num * polyEvalScaled R q p D := by
          let Δ : Int := (den : Int) * polyEvalScaled P q p D - num * polyEvalScaled R q p D
          suffices hΔ : Δ = 0 by omega
          refine Classical.byContradiction (fun hΔne => ?_)
          -- Show r^(N+1) ∣ Δ for all N ≥ D, impossible since r ≥ 2 and Δ ≠ 0!
          have hdvd_all : ∀ N, D ≤ N → ((r : Int) ^ (N + 1)) ∣ Δ := by
            intro N hDN
            rcases scaledPartialSum_cauchy_poly R f q p D N hdegR hDN with ⟨E, hEeq, _⟩
            have hfn_eq : cauchyCoeff (polyCoeff R) f = polyCoeff P := funext hEq
            rw [hfn_eq, scaledPartialSum_poly_of_ge P q p D N hdegP hDN] at hEeq
            have hr_f := hradic.2 (N + 1) (by omega)
            simp only [Nat.add_sub_cancel] at hr_f
            rcases hr_f with ⟨k₁, hk₁⟩
            rcases hrq with ⟨c, hqc⟩
            -- r^(N+1) ∣ q^(N+1), hence r^(N+1) ∣ (R_scaled * S_{N+1}(f) - p^N * P_scaled)
            have hq_pow : (q : Int) ^ (N + 1) = (r : Int) ^ (N + 1) * (c : Int) ^ (N + 1) := by
              rw [hqc]; push_cast; exact Int.mul_pow
            have hp_split : (p : Int) ^ D * ((p : Int) ^ (N - D) * polyEvalScaled P q p D) =
                (p : Int) ^ N * polyEvalScaled P q p D := by
              rw [← Int.mul_assoc, ← Int.pow_add]; congr 2; omega
            rw [hp_split] at hEeq
            -- Combine: p^N * Δ = (den * (p^N * P_scaled - R_scaled * S) + R_scaled * (den * S - num * p^N))
            have hcomb : (p : Int) ^ N * Δ =
                (r : Int) ^ (N + 1) * (polyEvalScaled R q p D * k₁ - (den : Int) * ((c : Int) ^ (N + 1) * E)) := by
              dsimp only [Δ]
              rw [Int.mul_sub, Int.mul_sub]
              have h1 : (p : Int) ^ N * ((den : Int) * polyEvalScaled P q p D) =
                  (den : Int) * ((p : Int) ^ N * polyEvalScaled P q p D) := by ac_rfl
              have h2 : (p : Int) ^ N * (num * polyEvalScaled R q p D) =
                  polyEvalScaled R q p D * (num * (p : Int) ^ N) := by ac_rfl
              have h3 : (r : Int) ^ (N + 1) * (polyEvalScaled R q p D * k₁) =
                  polyEvalScaled R q p D * ((den : Int) * scaledPartialSum f q p (N + 1) - num * (p : Int) ^ N) := by
                rw [hk₁]; ac_rfl
              have h4 : (r : Int) ^ (N + 1) * ((den : Int) * ((c : Int) ^ (N + 1) * E)) =
                  (den : Int) * (polyEvalScaled R q p D * scaledPartialSum f q p (N + 1) -
                    (p : Int) ^ N * polyEvalScaled P q p D) := by
                rw [hEeq, hq_pow]; ac_rfl
              rw [Int.mul_sub] at h3 h4
              have h5 : (den : Int) * (polyEvalScaled R q p D * scaledPartialSum f q p (N + 1)) =
                  polyEvalScaled R q p D * ((den : Int) * scaledPartialSum f q p (N + 1)) := by ac_rfl
              omega
            have hcop_rp : Nat.Coprime r p := by
              have hc' : Nat.Coprime q p := hcop.symm
              exact hc'.coprime_dvd_left ⟨c, hqc⟩
            have hcop_pow : Nat.Coprime (r ^ (N + 1)) (p ^ N) :=
              (hcop_rp.pow_left (N + 1)).pow_right N
            have hd_nat : r ^ (N + 1) ∣ p ^ N * Int.natAbs Δ := by
              refine ⟨Int.natAbs (polyEvalScaled R q p D * k₁ - (den : Int) * ((c : Int) ^ (N + 1) * E)), ?_⟩
              have habs := congrArg Int.natAbs hcomb
              rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
                  Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at habs
              exact habs
            have hd_abs : r ^ (N + 1) ∣ Int.natAbs Δ := hcop_pow.dvd_of_dvd_mul_left hd_nat
            rcases hd_abs with ⟨m, hm⟩
            have hmI : (Int.natAbs Δ : Int) = (r : Int) ^ (N + 1) * (m : Int) := by exact_mod_cast hm
            by_cases hsign : 0 ≤ Δ
            · refine ⟨(m : Int), ?_⟩; omega
            · refine ⟨-(m : Int), ?_⟩; rw [Int.mul_neg]; omega
          let N := D + Int.natAbs Δ
          have hd := hdvd_all N (by omega)
          rcases hd with ⟨k, hk⟩
          have habs := congrArg Int.natAbs hk
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at habs
          have hkpos : 1 ≤ Int.natAbs k := by
            by_cases hz : Int.natAbs k = 0
            · rw [hz, Nat.mul_zero] at habs; exact False.elim (hΔne (Int.natAbs_eq_zero.mp habs))
            · omega
          have hpow_gt : Int.natAbs Δ < r ^ (N + 1) := by
            have h2pow : ∀ t, t < 2 ^ t := by
              intro t
              induction t with
              | zero => decide
              | succ t iht => rw [Nat.pow_succ]; omega
            calc Int.natAbs Δ < N + 1 := by omega
              _ < 2 ^ (N + 1) := h2pow (N + 1)
              _ ≤ r ^ (N + 1) := Nat.pow_le_pow_left hr (N + 1)
          have hle : r ^ (N + 1) ≤ Int.natAbs Δ := by
            calc r ^ (N + 1) = r ^ (N + 1) * 1 := (Nat.mul_one _).symm
              _ ≤ r ^ (N + 1) * Int.natAbs k := Nat.mul_le_mul_left _ hkpos
              _ = Int.natAbs Δ := habs.symm
          omega
        -- Step 2 (Archimedean): clash den * P_scaled = num * R_scaled with HasArchimedeanValueGap!
        rcases hgap with ⟨_, gap, hgap_pos, N₀, hN₀⟩
        let C := den * (D + 1) * (D + 1) * polyNorm1 R * B * p ^ D * q + 1
        rcases exists_pow_beats_const_mul hq hqp C with ⟨M, hM⟩
        let N := max D (max N₀ M)
        rcases scaledPartialSum_cauchy_poly R f q p D N hdegR (Nat.le_max_left _ _) with ⟨E, hEeq, hEbd⟩
        have hfn_eq : cauchyCoeff (polyCoeff R) f = polyCoeff P := funext hEq
        rw [hfn_eq, scaledPartialSum_poly_of_ge P q p D N hdegP (Nat.le_max_left _ _)] at hEeq
        have hp_split : (p : Int) ^ D * ((p : Int) ^ (N - D) * polyEvalScaled P q p D) =
            (p : Int) ^ N * polyEvalScaled P q p D := by
          rw [← Int.mul_assoc, ← Int.pow_add]; congr 2; omega
        rw [hp_split] at hEeq
        have hdiff_eq : polyEvalScaled R q p D *
            ((den : Int) * scaledPartialSum f q p (N + 1) - num * (p : Int) ^ N) =
            (den : Int) * ((q : Int) ^ (N + 1) * E) := by
          rw [Int.mul_sub, ← hEeq, Int.mul_sub]
          have h1 : polyEvalScaled R q p D * ((den : Int) * scaledPartialSum f q p (N + 1)) =
              (den : Int) * (polyEvalScaled R q p D * scaledPartialSum f q p (N + 1)) := by ac_rfl
          have h2 : polyEvalScaled R q p D * (num * (p : Int) ^ N) =
              (p : Int) ^ N * (num * polyEvalScaled R q p D) := by ac_rfl
          have h3 : (den : Int) * ((p : Int) ^ N * polyEvalScaled P q p D) =
              (p : Int) ^ N * ((den : Int) * polyEvalScaled P q p D) := by ac_rfl
          rw [h1, h2, h3, hval_eq]
        have hgapN := hN₀ (N + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hgapN
        have hgapNat : gap * p ^ N ≤
            Int.natAbs ((den : Int) * scaledPartialSum f q p (N + 1) - num * (p : Int) ^ N) := by
          exact_mod_cast hgapN
        have hRge : 1 ≤ Int.natAbs (polyEvalScaled R q p D) := Int.natAbs_pos.mpr hR0
        have habs_eq := congrArg Int.natAbs hdiff_eq
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul,
            Int.natAbs_pow, Int.natAbs_natCast] at habs_eq
        have hEabs := hEbd B hp1 (by omega) hfB
        have hlo : p ^ N ≤ Int.natAbs (polyEvalScaled R q p D) *
            Int.natAbs ((den : Int) * scaledPartialSum f q p (N + 1) - num * (p : Int) ^ N) := by
          calc p ^ N = 1 * (1 * p ^ N) := by simp
            _ ≤ Int.natAbs (polyEvalScaled R q p D) * (gap * p ^ N) :=
                  Nat.mul_le_mul hRge (Nat.mul_le_mul_right _ hgap_pos)
            _ ≤ Int.natAbs (polyEvalScaled R q p D) *
                  Int.natAbs ((den : Int) * scaledPartialSum f q p (N + 1) - num * (p : Int) ^ N) :=
                  Nat.mul_le_mul_left _ hgapNat
        have hhi : den * (q ^ (N + 1) * Int.natAbs E) < C * q ^ N := by
          have h1 : den * (q ^ (N + 1) * Int.natAbs E) ≤
              (den * (D + 1) * (D + 1) * polyNorm1 R * B * p ^ D * q) * q ^ N := by
            rw [Nat.pow_succ]
            calc den * (q ^ N * q * Int.natAbs E)
                ≤ den * (q ^ N * q * ((D + 1) * (D + 1) * polyNorm1 R * B * p ^ D)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hEabs)
              _ = (den * (D + 1) * (D + 1) * polyNorm1 R * B * p ^ D * q) * q ^ N := by ac_rfl
          have hqpos : 0 < q ^ N := Nat.pow_pos (by omega)
          dsimp only [C]
          rw [Nat.add_mul, Nat.one_mul]
          omega
        have hpow_mono : C * q ^ N ≤ p ^ N := by
          have hMN : M ≤ N := by omega
          calc C * q ^ N = C * (q ^ M * q ^ (N - M)) := by rw [← Nat.pow_add]; congr 2; omega
            _ = (C * q ^ M) * q ^ (N - M) := by ac_rfl
            _ ≤ p ^ M * p ^ (N - M) := Nat.mul_le_mul hM (Nat.pow_le_pow_left (by omega) _)
            _ = p ^ N := by rw [← Nat.pow_add]; congr 1; omega
        omega
  rcases hrat with ⟨P, R, hRnz, hEq⟩
  let D := max P.length R.length
  exact hmain D P R
    (fun i hi => polyCoeff_eq_zero_of_ge R (by omega))
    (fun i hi => polyCoeff_eq_zero_of_ge P (by omega))
    hRnz hEq

/-- **Unconditional Irrationality of All Ceiling Remainder Series (`t = 1`):**
For every coprime `1 < q < p`, every prime/divisor `r ≥ 2` of `q`, and every integer seed `u₀ ≥ 1`,
the ceiling remainder series `∑ w_n z^n` is not rational (in particular, `w_n` is never
ultimately periodic). -/
theorem ceiling_orbit_not_rational {r p q u₀ : Nat}
    (hr : 2 ≤ r) (hq : 1 ≤ q) (hqp : q < p) (hcop : Nat.Coprime p q) (hrq : r ∣ q)
    (hu₀ : 1 ≤ u₀) :
    ¬ IsRationalSeries (fun n => (ceilRem p q u₀ n : Int)) := by
  intro hrat
  have hradic : HasRAdicValue r q p (fun n => (ceilRem p q u₀ n : Int)) (-((p * u₀ : Nat) : Int)) 1 := by
    refine ⟨Nat.le_refl 1, fun N hN => ?_⟩
    have h := ceil_radic_congruence hq hrq hN (p := p) (u₀ := u₀)
    have hrew : ((1 : Nat) : Int) * scaledPartialSum (fun n => (ceilRem p q u₀ n : Int)) q p N -
        (-((p * u₀ : Nat) : Int)) * (p : Int) ^ (N - 1) =
        scaledPartialSum (fun n => (ceilRem p q u₀ n : Int)) q p N +
        ((p * u₀ : Nat) : Int) * (p : Int) ^ (N - 1) := by
      rw [Int.natCast_one, Int.one_mul, Int.neg_mul]; omega
    rw [hrew]
    exact h
  have hgap : HasArchimedeanValueGap q p (fun n => (ceilRem p q u₀ n : Int)) (-((p * u₀ : Nat) : Int)) 1 := by
    refine ⟨Nat.le_refl 1, p * u₀, Nat.mul_pos (by omega) hu₀, 1, fun N hN => ?_⟩
    have hsep := ceil_archimedean_separation (p := p) (q := q) hu₀ hN
    have hrew : ((1 : Nat) : Int) * scaledPartialSum (fun n => (ceilRem p q u₀ n : Int)) q p N -
        (-((p * u₀ : Nat) : Int)) * (p : Int) ^ (N - 1) =
        scaledPartialSum (fun n => (ceilRem p q u₀ n : Int)) q p N -
        (-((p * u₀ : Nat) : Int)) * (p : Int) ^ (N - 1) := by
      rw [Int.natCast_one, Int.one_mul]
    rw [hrew]
    have hp_pos : (0 : Int) ≤ ((p * u₀ : Nat) : Int) * (p : Int) ^ (N - 1) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (Int.natCast_nonneg _))
    omega
  exact rational_biplace_no_gap (B := q) hr hq hqp hcop hrq
    (fun n => by have := ceilRem_lt p q u₀ n hq; omega) hrat hradic hgap

/-- **Unconditional Irrationality of All Non-Constant Floor Remainder Series (`t = 1`):**
For every coprime `1 < q < p`, every divisor `r ≥ 2` of `q`, and every integer seed `a₀` above
the sharp threshold `(p - q) * a₀ > q - 1`, the floor remainder series `∑ v_n z^n` is not
rational (in particular, `v_n` is never ultimately periodic). -/
theorem floor_orbit_not_rational {r p q a₀ : Nat}
    (hr : 2 ≤ r) (hq : 1 ≤ q) (hqp : q < p) (hcop : Nat.Coprime p q) (hrq : r ∣ q)
    (hgt : q - 1 < (p - q) * a₀) :
    ¬ IsRationalSeries (fun n => (floorRem p q a₀ n : Int)) := by
  intro hrat
  have hradic : HasRAdicValue r q p (fun n => (floorRem p q a₀ n : Int))
      (((p - q) * (p * a₀) : Nat) : Int) (p - q) := by
    refine ⟨by omega, fun N hN => ?_⟩
    rcases floor_radic_congruence hrq hN (p := p) (a₀ := a₀) with ⟨k, hk⟩
    refine ⟨((p - q : Nat) : Int) * k, ?_⟩
    have heq : ((p - q : Nat) : Int) * scaledPartialSum (fun n => (floorRem p q a₀ n : Int)) q p N -
        (((p - q) * (p * a₀) : Nat) : Int) * (p : Int) ^ (N - 1) =
        ((p - q : Nat) : Int) * (scaledPartialSum (fun n => (floorRem p q a₀ n : Int)) q p N -
          ((p * a₀ : Nat) : Int) * (p : Int) ^ (N - 1)) := by
      have hcast : (((p - q) * (p * a₀) : Nat) : Int) = ((p - q : Nat) : Int) * ((p * a₀ : Nat) : Int) := by
        exact_mod_cast rfl
      rw [hcast, Int.mul_sub, Int.mul_assoc]
    rw [heq, hk]; ac_rfl
  have hgap : HasArchimedeanValueGap q p (fun n => (floorRem p q a₀ n : Int))
      (((p - q) * (p * a₀) : Nat) : Int) (p - q) := by
    refine ⟨by omega, p * ((p - q) * a₀ - (q - 1)), Nat.mul_pos (by omega) (by omega), 1, fun N hN => ?_⟩
    have hsep := floor_archimedean_separation hq hqp hgt hN
    have heq : ((p - q : Nat) : Int) *
        (((p * a₀ : Nat) : Int) * (p : Int) ^ (N - 1) -
          scaledPartialSum (fun n => (floorRem p q a₀ n : Int)) q p N) =
        -(((p - q : Nat) : Int) * scaledPartialSum (fun n => (floorRem p q a₀ n : Int)) q p N -
          (((p - q) * (p * a₀) : Nat) : Int) * (p : Int) ^ (N - 1)) := by
      have hcast : (((p - q) * (p * a₀) : Nat) : Int) = ((p - q : Nat) : Int) * ((p * a₀ : Nat) : Int) := by
        exact_mod_cast rfl
      rw [hcast, Int.mul_sub, Int.mul_assoc]; omega
    rw [heq] at hsep
    omega
  exact rational_biplace_no_gap (B := q) hr hq hqp hcop hrq
    (fun n => by have := floorRem_lt p q a₀ n hq; omega) hrat hradic hgap

/-- Direct specializations: neither Antihydra's parity word (`a₀ = 8`), its dual (`u₀ = 7`),
nor `g_{3/2}` (`u₀ = 1`) has a rational generating series. -/
theorem antihydra_and_g32_not_rational :
    ¬ IsRationalSeries (fun n => ((seqA n % 2 : Nat) : Int)) ∧
    ¬ IsRationalSeries (fun n => (((seqA n - 1) % 2 : Nat) : Int)) ∧
    ¬ IsRationalSeries (fun n => ((uSeq 1 n % 2 : Nat) : Int)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := floor_orbit_not_rational (r := 2) (p := 3) (q := 2) (a₀ := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hfun : (fun n => (floorRem 3 2 8 n : Int)) = (fun n => ((seqA n % 2 : Nat) : Int)) := by
      funext n; rw [floorRem_3_2_eq_mod2, ← seqA_eq_iterStepA]
    rwa [hfun] at h
  · have h := ceiling_orbit_not_rational (r := 2) (p := 3) (q := 2) (u₀ := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hfun : (fun n => (ceilRem 3 2 7 n : Int)) = (fun n => (((seqA n - 1) % 2 : Nat) : Int)) := by
      funext n; rw [ceilRem_3_2_eq_mod2, (antihydra_uSeq_and_dual_parity n).1]
    rwa [hfun] at h
  · have h := ceiling_orbit_not_rational (r := 2) (p := 3) (q := 2) (u₀ := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hfun : (fun n => (ceilRem 3 2 1 n : Int)) = (fun n => ((uSeq 1 n % 2 : Nat) : Int)) := by
      funext n; rw [ceilRem_3_2_eq_mod2]
    rwa [hfun] at h

/-! ### B.3 Self-Contained Elementary Rank-2 `2`-Adic Mahler Lifting (100% Unconditional) -/

/-- Index-skipping injection `j ↦ if j < p then j else j + 1`. -/
private def skipIdx (p j : Nat) : Nat :=
  if j < p then j else j + 1

/-- Splitting `sumRange f 0 N` by pulling out a single term `f p` (`p < N`). -/
private theorem sumRange_extract (f : Nat → Int) {N p : Nat} (hp : p < N) :
    sumRange f 0 N = f p + sumRange (fun j => f (skipIdx p j)) 0 (N - 1) := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [Nat.add_sub_cancel]
    by_cases hlt : p < N
    · have hL : sumRange f 0 (N + 1) = sumRange f 0 N + f N := by
        simp only [sumRange_succ_local, Nat.zero_add]
      have hNpos : 1 ≤ N := by omega
      have hR : sumRange (fun j => f (skipIdx p j)) 0 N =
          sumRange (fun j => f (skipIdx p j)) 0 (N - 1) + f (skipIdx p (N - 1)) := by
        rcases N with _ | N'
        · omega
        · simp only [Nat.add_sub_cancel, sumRange_succ_local, Nat.zero_add]
      have hsk : skipIdx p (N - 1) = N := by
        unfold skipIdx
        have hnot : ¬ (N - 1 < p) := by omega
        simp [hnot]; omega
      rw [hL, ih hlt, hR, hsk]
      omega
    · have heq : p = N := by omega
      subst heq
      have hL : sumRange f 0 (p + 1) = sumRange f 0 p + f p := by
        simp only [sumRange_succ_local, Nat.zero_add]
      have hcongr : sumRange f 0 p = sumRange (fun j => f (skipIdx p j)) 0 p := by
        apply sumRange_congr_local
        intro j hj
        simp only [Nat.zero_add, skipIdx, hj, ↓reduceIte]
      rw [hL, hcongr]
      omega

/-- **Elementary `Int` Homogeneous Linear Algebra Lemma:**
Any underdetermined homogeneous system of `M` linear equations over `ℤ` in `N` unknowns (`M < N`)
admits a nonzero integer solution `x : Nat → Int` supported on `{0, ..., N - 1}`. -/
theorem exists_nonzero_int_kernel :
    ∀ (M N : Nat) (A : Nat → Nat → Int), M < N →
      ∃ x : Nat → Int,
        (∃ j, j < N ∧ x j ≠ 0) ∧
        (∀ i, i < M → sumRange (fun j => A i j * x j) 0 N = 0) := by
  intro M
  induction M with
  | zero =>
    intro N A hlt
    refine ⟨fun j => if j = 0 then 1 else 0, ⟨0, hlt, by decide⟩, fun i hi => by omega⟩
  | succ M ih =>
    intro N A hlt
    by_cases hrow : ∃ p, p < N ∧ A M p ≠ 0
    · rcases hrow with ⟨p, hpN, hap⟩
      let ap : Int := A M p
      let A' : Nat → Nat → Int := fun i j => ap * A i (skipIdx p j) - A i p * A M (skipIdx p j)
      rcases ih (N - 1) A' (by omega) with ⟨y, ⟨j₀, hj₀, hy₀⟩, hyEq⟩
      let S : Int := sumRange (fun j => A M (skipIdx p j) * y j) 0 (N - 1)
      let x : Nat → Int := fun k =>
        if k = p then -S else if k < p then ap * y k else ap * y (k - 1)
      have hx_skip : ∀ j, x (skipIdx p j) = ap * y j := by
        intro j
        unfold skipIdx
        dsimp only [x]
        by_cases hj : j < p
        · simp [hj, show j ≠ p by omega]
        · simp [hj, show j + 1 ≠ p by omega, show ¬ (j + 1 < p) by omega]
      have hx_p : x p = -S := by dsimp only [x]; simp
      refine ⟨x, ?_, ?_⟩
      · refine ⟨skipIdx p j₀, ?_, ?_⟩
        · unfold skipIdx; split <;> omega
        · rw [hx_skip j₀]
          intro hzero
          rcases Int.mul_eq_zero.mp hzero with h1 | h2
          · exact hap h1
          · exact hy₀ h2
      · intro i hi
        rw [sumRange_extract (fun k => A i k * x k) hpN, hx_p]
        have hcongr : sumRange (fun j => A i (skipIdx p j) * x (skipIdx p j)) 0 (N - 1) =
            ap * sumRange (fun j => A i (skipIdx p j) * y j) 0 (N - 1) := by
          rw [← sumRange_const_mul_local]
          apply sumRange_congr_local
          intro j _
          simp only [Nat.zero_add, hx_skip j]
          ac_rfl
        rw [hcongr]
        by_cases hiM : i = M
        · subst hiM
          have h1 : A i p * (-S) = -(ap * S) := by dsimp only [ap]; rw [Int.mul_neg]
          change A i p * (-S) + ap * S = 0
          rw [h1]; omega
        · have hi_lt : i < M := by omega
          have heq_i := hyEq i hi_lt
          have hexp : sumRange (fun j => A' i j * y j) 0 (N - 1) =
              ap * sumRange (fun j => A i (skipIdx p j) * y j) 0 (N - 1) - A i p * S := by
            have hc : sumRange (fun j => A' i j * y j) 0 (N - 1) =
                sumRange (fun j => ap * (A i (skipIdx p j) * y j) +
                  (-A i p) * (A M (skipIdx p j) * y j)) 0 (N - 1) := by
              apply sumRange_congr_local
              intro j _
              simp only [Nat.zero_add, A']
              rw [Int.sub_mul, Int.neg_mul]
              have ha : ap * A i (skipIdx p j) * y j = ap * (A i (skipIdx p j) * y j) := by ac_rfl
              have hb : A i p * A M (skipIdx p j) * y j = A i p * (A M (skipIdx p j) * y j) := by ac_rfl
              omega
            rw [hc, sumRange_add_local, sumRange_const_mul_local, sumRange_const_mul_local, Int.neg_mul]
            change ap * sumRange (fun j => A i (skipIdx p j) * y j) 0 (N - 1) + -(A i p * S) =
              ap * sumRange (fun j => A i (skipIdx p j) * y j) 0 (N - 1) - A i p * S
            omega
          rw [hexp] at heq_i
          rw [Int.mul_neg]; omega
    · -- Row M is identically zero on 0 .. N - 1: simply drop equation M.
      rcases ih N A (by omega) with ⟨x, hnz, hEq⟩
      refine ⟨x, hnz, fun i hi => ?_⟩
      by_cases hiM : i = M
      · subst hiM
        have hzero : sumRange (fun j => A i j * x j) 0 N = sumRange (fun _ => (0 : Int)) 0 N := by
          apply sumRange_congr_local
          intro j hj
          simp only [Nat.zero_add]
          have hA0 : A i j = 0 := Classical.byContradiction (fun hne => hrow ⟨j, hj, hne⟩)
          rw [hA0, Int.zero_mul]
        rw [hzero, sumRange_zero_fn_local]
      · exact hEq i (by omega)

/-- Coefficient sequence of the Mahler dilation `F(z^k)`: `(dilate k f)(k · j) = f(j)`, else `0`. -/
def dilate (k : Nat) (f : Nat → Int) (n : Nat) : Int :=
  if n % k = 0 then f (n / k) else 0

/-- Exact scaled partial sum of a Mahler-dilated series `F(z^k)`:
`S_{k · M}(dilate k f; q, p) = p^{k - 1} · S_M(f; q^k, p^k)`. -/
theorem scaledPartialSum_dilate (k : Nat) (hk : 1 ≤ k) (f : Nat → Int) (q p M : Nat) :
    scaledPartialSum (dilate k f) q p (k * M) =
      (p : Int) ^ (k - 1) * scaledPartialSum f (q ^ k) (p ^ k) M := by
  induction M with
  | zero => simp [scaledPartialSum]
  | succ M ih =>
    -- Pad k - 1 zero terms after index k * M.
    have hpad : ∀ t : Nat, t ≤ k - 1 →
        scaledPartialSum (dilate k f) q p (k * M + 1 + t) =
          (p : Int) ^ t * scaledPartialSum (dilate k f) q p (k * M + 1) := by
      intro t ht
      induction t with
      | zero => simp
      | succ t iht =>
        have hstep : scaledPartialSum (dilate k f) q p (k * M + 1 + (t + 1)) =
            (p : Int) * scaledPartialSum (dilate k f) q p (k * M + 1 + t) +
            dilate k f (k * M + 1 + t) * (q : Int) ^ (k * M + 1 + t) := rfl
        rw [hstep, iht (by omega)]
        have hmod : (k * M + 1 + t) % k ≠ 0 := by
          have h1 : (k * M + (1 + t)) % k = (1 + t) % k := by rw [Nat.mul_add_mod]
          have h2 : (1 + t) % k = 1 + t := Nat.mod_eq_of_lt (by omega)
          have h3 : k * M + 1 + t = k * M + (1 + t) := by omega
          rw [h3, h1, h2]; omega
        simp only [dilate, hmod, ↓reduceIte, Int.zero_mul, Int.add_zero]
        rw [Int.pow_succ]; ac_rfl
    have hkm : k * (M + 1) = k * M + 1 + (k - 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hkm, hpad (k - 1) (Nat.le_refl _)]
    have hbase : scaledPartialSum (dilate k f) q p (k * M + 1) =
        (p : Int) * scaledPartialSum (dilate k f) q p (k * M) +
        f M * (q : Int) ^ (k * M) := by
      have hs : scaledPartialSum (dilate k f) q p (k * M + 1) =
          (p : Int) * scaledPartialSum (dilate k f) q p (k * M) +
          dilate k f (k * M) * (q : Int) ^ (k * M) := rfl
      rw [hs]
      unfold dilate
      rw [Nat.mul_mod_right, Nat.mul_div_right M (by omega)]
      simp
    rw [hbase, ih]
    have hS : scaledPartialSum f (q ^ k) (p ^ k) (M + 1) =
        ((p ^ k : Nat) : Int) * scaledPartialSum f (q ^ k) (p ^ k) M +
        f M * ((q ^ k : Nat) : Int) ^ M := rfl
    rw [hS, Int.mul_add, Int.mul_add]
    have hp_eq : (p : Int) ^ (k - 1) * ((p : Int) * ((p : Int) ^ (k - 1) * scaledPartialSum f (q ^ k) (p ^ k) M)) =
        (p : Int) ^ (k - 1) * (((p ^ k : Nat) : Int) * scaledPartialSum f (q ^ k) (p ^ k) M) := by
      have hpk : ((p ^ k : Nat) : Int) = (p : Int) * (p : Int) ^ (k - 1) := by
        have hk1 : k = (k - 1) + 1 := by omega
        calc ((p ^ k : Nat) : Int) = (p : Int) ^ k := by exact_mod_cast rfl
          _ = (p : Int) ^ ((k - 1) + 1) := by rw [← hk1]
          _ = (p : Int) * (p : Int) ^ (k - 1) := by rw [Int.pow_succ, Int.mul_comm]
      rw [hpk]; ac_rfl
    have hq_eq : (p : Int) ^ (k - 1) * (f M * (q : Int) ^ (k * M)) =
        (p : Int) ^ (k - 1) * (f M * ((q ^ k : Nat) : Int) ^ M) := by
      have hqk : (q : Int) ^ (k * M) = ((q ^ k : Nat) : Int) ^ M := by
        have hcast : ((q ^ k : Nat) : Int) = (q : Int) ^ k := by exact_mod_cast rfl
        rw [hcast, ← Int.pow_mul]
      rw [hqk]
    rw [hp_eq, hq_eq]

/-- Helper: cancellation of an odd power `3 ^ e` from `2 ^ m ∣ 3 ^ e * X`. -/
private theorem pow2_dvd_of_pow2_dvd_pow3_mul {m e : Nat} {X : Int}
    (hdvd : ((2 : Int) ^ m) ∣ ((3 : Int) ^ e * X)) : ((2 : Int) ^ m) ∣ X := by
  rcases hdvd with ⟨k, hk⟩
  have habs := congrArg Int.natAbs hk
  simp only [Int.natAbs_mul, Int.natAbs_pow] at habs
  change 3 ^ e * Int.natAbs X = 2 ^ m * Int.natAbs k at habs
  have hcop : Nat.Coprime (2 ^ m) (3 ^ e) := ((by decide : Nat.Coprime 2 3).pow_left m).pow_right e
  have hd_nat : 2 ^ m ∣ Int.natAbs X := hcop.dvd_of_dvd_mul_left ⟨Int.natAbs k, habs⟩
  rcases hd_nat with ⟨c, hc⟩
  have hcI : (Int.natAbs X : Int) = (2 : Int) ^ m * (c : Int) := by exact_mod_cast hc
  by_cases hsign : 0 ≤ X
  · refine ⟨(c : Int), ?_⟩; omega
  · refine ⟨-(c : Int), ?_⟩; rw [Int.mul_neg]; omega

/-- **Rank-2 `2`-Adic Value Pushforward (`V(z) Q(z) = U(z) Q(z^k) + W(z)`):**
Given a rational `2`-adic value `Q_2((2/3)^L) = a / b` and a non-vanishing polynomial factor
`u := 3^{Δ L} U((2/3)^L) ≠ 0`, the functional equation pushes `Q_2` forward to a rational value
`Q_2((2/3)^{k L}) = a' / b'` with explicit integer numerator `a'` and denominator `b' = |u| · b`. -/
theorem rank2_2adic_pushforward {q : Nat → Int} {U V W : IntPoly} {k L Δ b : Nat} {a : Int}
    (hk : 2 ≤ k) (_hL : 1 ≤ L)
    (hdegU : ∀ i, Δ < i → polyCoeff U i = 0)
    (hdegV : ∀ i, Δ < i → polyCoeff V i = 0)
    (hdegW : ∀ i, Δ < i → polyCoeff W i = 0)
    (hfeq : ∀ n, cauchyCoeff (polyCoeff V) q n =
      cauchyCoeff (polyCoeff U) (dilate k q) n + polyCoeff W n)
    (hval : HasRAdicValue (2 ^ L) (2 ^ L) (3 ^ L) q a b)
    (hu_ne : polyEvalScaled U (2 ^ L) (3 ^ L) Δ ≠ 0) :
    let u := polyEvalScaled U (2 ^ L) (3 ^ L) Δ
    let v := polyEvalScaled V (2 ^ L) (3 ^ L) Δ
    let w := polyEvalScaled W (2 ^ L) (3 ^ L) Δ
    let sgn : Int := if 0 < u then 1 else -1
    HasRAdicValue (2 ^ (k * L)) (2 ^ (k * L)) (3 ^ (k * L)) q
      (sgn * (v * a - w * (b : Int))) (Int.natAbs u * b) := by
  intro u v w sgn
  have hb1 : 1 ≤ b := hval.1
  have hu_pos : 1 ≤ Int.natAbs u := Int.natAbs_pos.mpr hu_ne
  have hsgn_u : sgn * u = (Int.natAbs u : Int) := by
    dsimp only [sgn]; split <;> omega
  refine ⟨Nat.mul_pos hu_pos hb1, fun M hM => ?_⟩
  let M' := M + Δ + 1
  let N := k * M'
  have hN_ge : Δ + 1 ≤ N := by
    have h1 : 2 * M' ≤ k * M' := Nat.mul_le_mul_right M' hk
    have h2 : Δ + 1 ≤ 2 * M' := by dsimp only [M']; omega
    exact Nat.le_trans h2 h1
  have hDN : Δ ≤ N - 1 := by omega
  have hN_eq : (N - 1) + 1 = N := by omega
  -- Apply polynomial–series product identities at horizon N = (N - 1) + 1.
  rcases scaledPartialSum_cauchy_poly V q (2 ^ L) (3 ^ L) Δ (N - 1) hdegV hDN with ⟨EV, hEV, _⟩
  rcases scaledPartialSum_cauchy_poly U (dilate k q) (2 ^ L) (3 ^ L) Δ (N - 1) hdegU hDN with ⟨EU, hEU, _⟩
  have hW := scaledPartialSum_poly_of_ge W (2 ^ L) (3 ^ L) Δ (N - 1) hdegW hDN
  rw [hN_eq] at hEV hEU hW
  have hfeq_sum : scaledPartialSum (cauchyCoeff (polyCoeff V) q) (2 ^ L) (3 ^ L) N =
      scaledPartialSum (cauchyCoeff (polyCoeff U) (dilate k q)) (2 ^ L) (3 ^ L) N +
      scaledPartialSum (polyCoeff W) (2 ^ L) (3 ^ L) N := by
    have hfun : cauchyCoeff (polyCoeff V) q =
        fun n => cauchyCoeff (polyCoeff U) (dilate k q) n + polyCoeff W n := funext hfeq
    rw [hfun, scaledPartialSum_add]
  have hdil := scaledPartialSum_dilate k (by omega) q (2 ^ L) (3 ^ L) M'
  have hpow2k : (2 ^ L) ^ k = 2 ^ (k * L) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hpow3k : (3 ^ L) ^ k = 3 ^ (k * L) := by rw [← Nat.pow_mul, Nat.mul_comm]
  rw [hpow2k, hpow3k] at hdil
  -- Split S_{M'} into (3^{kL})^{M'-M} * S_M + (2^{kL})^M * T
  rcases scaledPartialSum_split_tail q (2 ^ (k * L)) (3 ^ (k * L)) M (M' - M) with ⟨T, hT_eq, _⟩
  have hM'_eq : M + (M' - M) = M' := by dsimp only [M']; omega
  rw [hM'_eq] at hT_eq
  -- Hypothesis hval at horizon N gives (2^L)^N ∣ (b * S_N(q) - a * (3^L)^{N-1}).
  rcases hval.2 N (by omega) with ⟨k₁, hk₁⟩
  -- Compare modulo 2^(k * L * M): note k * L * M ≤ L * N.
  have hexp_le : k * L * M ≤ L * N := by
    have h1 : k * M ≤ k * M' := Nat.mul_le_mul_left k (by dsimp only [M']; omega)
    dsimp only [N]
    calc k * L * M = L * (k * M) := by ac_rfl
      _ ≤ L * (k * M') := Nat.mul_le_mul_left L h1
  have hdvd_pow : ((2 : Int) ^ (k * L * M)) ∣ ((2 : Int) ^ (L * N)) := by
    refine ⟨(2 : Int) ^ (L * N - k * L * M), ?_⟩
    rw [← Int.pow_add]; congr 1; omega
  have h2LN : ((2 ^ L : Nat) : Int) ^ N = (2 : Int) ^ (L * N) := by
    have h1 : ((2 ^ L : Nat) : Int) = (2 : Int) ^ L := by exact_mod_cast rfl
    rw [h1, ← Int.pow_mul]
  have h2kLM : ((2 ^ (k * L) : Nat) : Int) ^ M = (2 : Int) ^ (k * L * M) := by
    have h1 : ((2 ^ (k * L) : Nat) : Int) = (2 : Int) ^ (k * L) := by exact_mod_cast rfl
    rw [h1, ← Int.pow_mul]
  -- Eliminate S_N(V*q) and S_N(U*dilate) to connect b * u * S_N(dilate) with (v*a - w*b) * (3^L)^{N-1}.
  have h3_shift : ((3 ^ L : Nat) : Int) ^ Δ * (((3 ^ L : Nat) : Int) ^ (N - 1 - Δ) * w) =
      ((3 ^ L : Nat) : Int) ^ (N - 1) * w := by
    rw [← Int.mul_assoc, ← Int.pow_add]; congr 2; omega
  have h3_dil_M : ((3 ^ L : Nat) : Int) ^ (k - 1) * ((3 ^ (k * L) : Nat) : Int) ^ (M' - M) =
      (3 : Int) ^ (L * (N - 1) - k * L * (M - 1)) := by
    have h1 : ((3 ^ L : Nat) : Int) = (3 : Int) ^ L := by exact_mod_cast rfl
    have h2 : ((3 ^ (k * L) : Nat) : Int) = (3 : Int) ^ (k * L) := by exact_mod_cast rfl
    rw [h1, h2, ← Int.pow_mul, ← Int.pow_mul, ← Int.pow_add]
    congr 1
    have hsub1 : k * M' - 1 = k * (M' - M) + k * (M - 1) + (k - 1) := by
      have hM1 : M' = (M' - M) + (M - 1) + 1 := by dsimp only [M']; omega
      calc k * M' - 1 = k * ((M' - M) + (M - 1) + 1) - 1 := by rw [← hM1]
        _ = k * (M' - M) + k * (M - 1) + k - 1 := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        _ = k * (M' - M) + k * (M - 1) + (k - 1) := by omega
    dsimp only [N]
    have hmul : L * (k * M' - 1) = L * (k * (M' - M)) + L * (k * (M - 1)) + L * (k - 1) := by
      rw [hsub1, Nat.mul_add, Nat.mul_add]
    have hkl1 : k * L * (M' - M) = L * (k * (M' - M)) := by ac_rfl
    have hkl2 : k * L * (M - 1) = L * (k * (M - 1)) := by ac_rfl
    omega
  have h3_rhs_split : ((3 ^ L : Nat) : Int) ^ (N - 1) =
      (3 : Int) ^ (L * (N - 1) - k * L * (M - 1)) * ((3 ^ (k * L) : Nat) : Int) ^ (M - 1) := by
    have h1 : ((3 ^ L : Nat) : Int) = (3 : Int) ^ L := by exact_mod_cast rfl
    have h2 : ((3 ^ (k * L) : Nat) : Int) = (3 : Int) ^ (k * L) := by exact_mod_cast rfl
    rw [h1, h2, ← Int.pow_mul, ← Int.pow_mul, ← Int.pow_add]
    congr 1
    have hle_exp : k * L * (M - 1) ≤ L * (N - 1) := by
      have h1' : k * (M - 1) ≤ k * M' - 1 := by
        have hM1 : M - 1 + 1 ≤ M' := by dsimp only [M']; omega
        calc k * (M - 1) ≤ k * (M - 1) + (k - 1) := Nat.le_add_right _ _
          _ = k * (M - 1 + 1) - 1 := by rw [Nat.mul_add, Nat.mul_one]; omega
          _ ≤ k * M' - 1 := Nat.sub_le_sub_right (Nat.mul_le_mul_left k hM1) 1
      dsimp only [N]
      calc k * L * (M - 1) = L * (k * (M - 1)) := by ac_rfl
        _ ≤ L * (k * M' - 1) := Nat.mul_le_mul_left L h1'
    omega
  -- Main divisibility before canceling the odd power of 3.
  let e3 := L * (N - 1) - k * L * (M - 1)
  have hdvd_with_3 : ((2 : Int) ^ (k * L * M)) ∣
      ((3 : Int) ^ e3 *
        (((Int.natAbs u * b : Nat) : Int) * scaledPartialSum q (2 ^ (k * L)) (3 ^ (k * L)) M -
          (sgn * (v * a - w * (b : Int))) * ((3 ^ (k * L) : Nat) : Int) ^ (M - 1))) := by
    -- Express LHS in terms of EV, EU, k₁, and T.
    have hmain_eq : (b : Int) * (u * scaledPartialSum (dilate k q) (2 ^ L) (3 ^ L) N) -
        (v * a - w * (b : Int)) * ((3 ^ L : Nat) : Int) ^ (N - 1) =
        ((2 ^ L : Nat) : Int) ^ N * ((b : Int) * (EU - EV) + v * k₁) := by
      have h1 : v * ((b : Int) * scaledPartialSum q (2 ^ L) (3 ^ L) N - a * ((3 ^ L : Nat) : Int) ^ (N - 1)) =
          v * (((2 ^ L : Nat) : Int) ^ N * k₁) := congrArg (v * ·) hk₁
      have h2 : u * scaledPartialSum (dilate k q) (2 ^ L) (3 ^ L) N -
          v * scaledPartialSum q (2 ^ L) (3 ^ L) N + ((3 ^ L : Nat) : Int) ^ (N - 1) * w =
          ((2 ^ L : Nat) : Int) ^ N * (EU - EV) := by
        rw [hfeq_sum, Int.mul_add, hW, h3_shift] at hEV
        change u * scaledPartialSum (dilate k q) (2 ^ L) (3 ^ L) N -
          ((3 ^ L : Nat) : Int) ^ Δ * scaledPartialSum (cauchyCoeff (polyCoeff U) (dilate k q)) (2 ^ L) (3 ^ L) N =
          ((2 ^ L : Nat) : Int) ^ N * EU at hEU
        change v * scaledPartialSum q (2 ^ L) (3 ^ L) N -
          (((3 ^ L : Nat) : Int) ^ Δ * scaledPartialSum (cauchyCoeff (polyCoeff U) (dilate k q)) (2 ^ L) (3 ^ L) N +
            ((3 ^ L : Nat) : Int) ^ (N - 1) * w) =
          ((2 ^ L : Nat) : Int) ^ N * EV at hEV
        rw [Int.mul_sub]
        omega
      have h3 := congrArg ((b : Int) * ·) h2
      rw [Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_sub] at h3
      rw [Int.mul_sub] at h1
      rw [Int.sub_mul, Int.mul_add, Int.mul_sub]
      have ha : (b : Int) * (v * scaledPartialSum q (2 ^ L) (3 ^ L) N) =
          v * ((b : Int) * scaledPartialSum q (2 ^ L) (3 ^ L) N) := by ac_rfl
      have hb : v * (a * ((3 ^ L : Nat) : Int) ^ (N - 1)) =
          v * a * ((3 ^ L : Nat) : Int) ^ (N - 1) := by ac_rfl
      have hc : (b : Int) * (((3 ^ L : Nat) : Int) ^ (N - 1) * w) =
          w * (b : Int) * ((3 ^ L : Nat) : Int) ^ (N - 1) := by ac_rfl
      have hd : (b : Int) * (((2 ^ L : Nat) : Int) ^ N * EU) =
          ((2 ^ L : Nat) : Int) ^ N * ((b : Int) * EU) := by ac_rfl
      have hd2 : (b : Int) * (((2 ^ L : Nat) : Int) ^ N * EV) =
          ((2 ^ L : Nat) : Int) ^ N * ((b : Int) * EV) := by ac_rfl
      have he : v * (((2 ^ L : Nat) : Int) ^ N * k₁) =
          ((2 ^ L : Nat) : Int) ^ N * (v * k₁) := by ac_rfl
      have hrhs_dist : ((2 ^ L : Nat) : Int) ^ N * ((b : Int) * EU - (b : Int) * EV) =
          ((2 ^ L : Nat) : Int) ^ N * ((b : Int) * EU) - ((2 ^ L : Nat) : Int) ^ N * ((b : Int) * EV) :=
        Int.mul_sub ..
      omega
    -- Substitute hdil and hT_eq into hmain_eq, and multiply by sgn.
    have hsub_dil : (b : Int) * (u * scaledPartialSum (dilate k q) (2 ^ L) (3 ^ L) N) =
        (b : Int) * u * ((3 : Int) ^ e3 * scaledPartialSum q (2 ^ (k * L)) (3 ^ (k * L)) M) +
        ((2 : Int) ^ (k * L * M)) * ((b : Int) * u * ((3 ^ L : Nat) : Int) ^ (k - 1) * T) := by
      dsimp only [N]
      rw [hdil, hT_eq, Int.mul_add, Int.mul_add, Int.mul_add]
      have h1 : (b : Int) * (u * (((3 ^ L : Nat) : Int) ^ (k - 1) *
          (((3 ^ (k * L) : Nat) : Int) ^ (M' - M) * scaledPartialSum q (2 ^ (k * L)) (3 ^ (k * L)) M))) =
          (b : Int) * u * ((((3 ^ L : Nat) : Int) ^ (k - 1) * ((3 ^ (k * L) : Nat) : Int) ^ (M' - M)) *
            scaledPartialSum q (2 ^ (k * L)) (3 ^ (k * L)) M) := by ac_rfl
      have h2 : (b : Int) * (u * (((3 ^ L : Nat) : Int) ^ (k - 1) * (((2 ^ (k * L) : Nat) : Int) ^ M * T))) =
          ((2 ^ (k * L) : Nat) : Int) ^ M * ((b : Int) * u * ((3 ^ L : Nat) : Int) ^ (k - 1) * T) := by ac_rfl
      rw [h1, h3_dil_M, h2, h2kLM]
    rcases hdvd_pow with ⟨c2, hc2⟩
    have hfinal_eq : (3 : Int) ^ e3 *
        (((Int.natAbs u * b : Nat) : Int) * scaledPartialSum q (2 ^ (k * L)) (3 ^ (k * L)) M -
          (sgn * (v * a - w * (b : Int))) * ((3 ^ (k * L) : Nat) : Int) ^ (M - 1)) =
        (2 : Int) ^ (k * L * M) *
          (sgn * (c2 * ((b : Int) * (EU - EV) + v * k₁) - (b : Int) * u * ((3 ^ L : Nat) : Int) ^ (k - 1) * T)) := by
      have hcast : ((Int.natAbs u * b : Nat) : Int) = (sgn * u) * (b : Int) := by
        rw [hsgn_u]; exact_mod_cast rfl
      rw [hcast, Int.mul_sub]
      have h1 : (3 : Int) ^ e3 * (sgn * u * (b : Int) * scaledPartialSum q (2 ^ (k * L)) (3 ^ (k * L)) M) =
          sgn * ((b : Int) * u * ((3 : Int) ^ e3 * scaledPartialSum q (2 ^ (k * L)) (3 ^ (k * L)) M)) := by ac_rfl
      have h2 : (3 : Int) ^ e3 * (sgn * (v * a - w * (b : Int)) * ((3 ^ (k * L) : Nat) : Int) ^ (M - 1)) =
          sgn * ((v * a - w * (b : Int)) * ((3 ^ L : Nat) : Int) ^ (N - 1)) := by
        rw [h3_rhs_split]; dsimp only [e3]; ac_rfl
      rw [h1, h2, ← Int.mul_sub]
      rw [hsub_dil, h2LN, hc2] at hmain_eq
      have h3 : (b : Int) * u * ((3 : Int) ^ e3 * scaledPartialSum q (2 ^ (k * L)) (3 ^ (k * L)) M) -
          (v * a - w * (b : Int)) * ((3 ^ L : Nat) : Int) ^ (N - 1) =
          (2 : Int) ^ (k * L * M) *
            (c2 * ((b : Int) * (EU - EV) + v * k₁) - (b : Int) * u * ((3 ^ L : Nat) : Int) ^ (k - 1) * T) := by
        have hmul : (2 : Int) ^ (k * L * M) * c2 * ((b : Int) * (EU - EV) + v * k₁) =
            (2 : Int) ^ (k * L * M) * (c2 * ((b : Int) * (EU - EV) + v * k₁)) := Int.mul_assoc ..
        rw [hmul] at hmain_eq
        rw [Int.mul_sub]
        have hre : (b : Int) * u * ((3 : Int) ^ e3 * scaledPartialSum q (2 ^ (k * L)) (3 ^ (k * L)) M) =
            (b : Int) * u * (3 : Int) ^ e3 * scaledPartialSum q (2 ^ (k * L)) (3 ^ (k * L)) M := by ac_rfl
        omega
      rw [h3]; ac_rfl
    exact ⟨_, hfinal_eq⟩
  rw [h2kLM]
  exact pow2_dvd_of_pow2_dvd_pow3_mul hdvd_with_3

/-- Helper: exact `2`-adic leading term of a series `E` vanishing below `m` (`E 0 = ... = E (m-1) = 0`). -/
private theorem scaledPartialSum_vanishing_prefix (E : Nat → Int) (L m N : Nat)
    (hvan : ∀ i, i < m → E i = 0) (hmN : m < N) :
    ∃ R : Int,
      scaledPartialSum E (2 ^ L) (3 ^ L) N =
        (2 : Int) ^ (m * L) * (E m * (3 : Int) ^ ((N - 1 - m) * L) + (2 : Int) ^ L * R) := by
  have h1 : ∀ t : Nat,
      ∃ R : Int,
        scaledPartialSum E (2 ^ L) (3 ^ L) (m + 1 + t) =
          (2 : Int) ^ (m * L) * (E m * (3 : Int) ^ (t * L) + (2 : Int) ^ L * R) := by
    intro t
    induction t with
    | zero =>
      -- All terms below m vanish!
      have hzero : ∀ j, j ≤ m → scaledPartialSum E (2 ^ L) (3 ^ L) j = 0 := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ihj =>
          have hs : scaledPartialSum E (2 ^ L) (3 ^ L) (j + 1) =
              ((3 ^ L : Nat) : Int) * scaledPartialSum E (2 ^ L) (3 ^ L) j +
              E j * ((2 ^ L : Nat) : Int) ^ j := rfl
          rw [hs, ihj (by omega), hvan j (by omega)]
          simp
      refine ⟨0, ?_⟩
      have hs : scaledPartialSum E (2 ^ L) (3 ^ L) (m + 1) =
          ((3 ^ L : Nat) : Int) * scaledPartialSum E (2 ^ L) (3 ^ L) m +
          E m * ((2 ^ L : Nat) : Int) ^ m := rfl
      simp only [Nat.add_zero, Nat.zero_mul, Int.pow_zero, Int.mul_one, Int.mul_zero, Int.add_zero]
      rw [hs, hzero m (Nat.le_refl m), Int.mul_zero, Int.zero_add]
      have hpow : ((2 ^ L : Nat) : Int) ^ m = (2 : Int) ^ (m * L) := by
        have h2 : ((2 ^ L : Nat) : Int) = (2 : Int) ^ L := by exact_mod_cast rfl
        rw [h2, ← Int.pow_mul, Nat.mul_comm]
      rw [hpow, Int.mul_comm]
    | succ t iht =>
      rcases iht with ⟨R, hR⟩
      refine ⟨(3 : Int) ^ L * R + E (m + 1 + t) * (2 : Int) ^ (t * L), ?_⟩
      have hs : scaledPartialSum E (2 ^ L) (3 ^ L) (m + 1 + (t + 1)) =
          ((3 ^ L : Nat) : Int) * scaledPartialSum E (2 ^ L) (3 ^ L) (m + 1 + t) +
          E (m + 1 + t) * ((2 ^ L : Nat) : Int) ^ (m + 1 + t) := rfl
      rw [hs, hR]
      have h3c : ((3 ^ L : Nat) : Int) = (3 : Int) ^ L := by exact_mod_cast rfl
      have h2c : ((2 ^ L : Nat) : Int) ^ (m + 1 + t) =
          (2 : Int) ^ (m * L) * ((2 : Int) ^ L * (2 : Int) ^ (t * L)) := by
        have h2 : ((2 ^ L : Nat) : Int) = (2 : Int) ^ L := by exact_mod_cast rfl
        rw [h2, ← Int.pow_mul, ← Int.pow_add, ← Int.pow_add]
        congr 1; rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; ac_rfl
      have h3t : (3 : Int) ^ ((t + 1) * L) = (3 : Int) ^ L * (3 : Int) ^ (t * L) := by
        rw [Nat.add_mul, Nat.one_mul, Int.pow_add, Int.mul_comm]
      rw [h3c, h2c, h3t]
      rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have ha : (3 : Int) ^ L * ((2 : Int) ^ (m * L) * (E m * (3 : Int) ^ (t * L))) =
          (2 : Int) ^ (m * L) * (E m * ((3 : Int) ^ L * (3 : Int) ^ (t * L))) := by ac_rfl
      have hb : (3 : Int) ^ L * ((2 : Int) ^ (m * L) * ((2 : Int) ^ L * R)) =
          (2 : Int) ^ (m * L) * ((2 : Int) ^ L * ((3 : Int) ^ L * R)) := by ac_rfl
      have hc : E (m + 1 + t) * ((2 : Int) ^ (m * L) * ((2 : Int) ^ L * (2 : Int) ^ (t * L))) =
          (2 : Int) ^ (m * L) * ((2 : Int) ^ L * (E (m + 1 + t) * (2 : Int) ^ (t * L))) := by ac_rfl
      omega
  rcases h1 (N - 1 - m) with ⟨R, hR⟩
  have hN : m + 1 + (N - 1 - m) = N := by omega
  rw [hN] at hR
  exact ⟨R, hR⟩

/-- **Leading-Term `2`-Adic Lower Bound on Auxiliary Linear Form `A = b P₀(β) + a P₁(β)`:**
If `E(z) = P₀(z) + P₁(z) Q(z)` has `E 0 = ... = E (m-1) = 0` and `E m ≠ 0`, and
`L ≥ v2 |E m| + 1`, then `A := b · P₀_scaled + a · P₁_scaled` satisfies `A ≠ 0` and
`2 ^ (m * L) ≤ Int.natAbs A`. -/
theorem aux_form_2adic_lower_bound {q : Nat → Int} {P₀ P₁ : IntPoly} {D m L b : Nat} {a : Int}
    (hdeg0 : ∀ i, D < i → polyCoeff P₀ i = 0)
    (hdeg1 : ∀ i, D < i → polyCoeff P₁ i = 0)
    (hval : HasRAdicValue (2 ^ L) (2 ^ L) (3 ^ L) q a b)
    (hvan : ∀ i, i < m → polyCoeff P₀ i + cauchyCoeff (polyCoeff P₁) q i = 0)
    (hEm : polyCoeff P₀ m + cauchyCoeff (polyCoeff P₁) q m ≠ 0)
    (hL_ge : v2 (Int.natAbs (polyCoeff P₀ m + cauchyCoeff (polyCoeff P₁) q m)) + 1 ≤ L) :
    let A := (b : Int) * polyEvalScaled P₀ (2 ^ L) (3 ^ L) D +
             a * polyEvalScaled P₁ (2 ^ L) (3 ^ L) D
    A ≠ 0 ∧ 2 ^ (m * L) ≤ Int.natAbs A := by
  intro A
  let E : Nat → Int := fun i => polyCoeff P₀ i + cauchyCoeff (polyCoeff P₁) q i
  let v := v2 (Int.natAbs (E m))
  let vb := v2 b
  have hb_pos : 0 < b := hval.1
  have hEm_pos : 0 < Int.natAbs (E m) := Int.natAbs_pos.mpr hEm
  -- Choose horizon N large enough that (N * L) > vb + m * L + v.
  let N := m + D + vb + v + 3
  have hDN : D ≤ N - 1 := by dsimp only [N]; omega
  have hN1 : (N - 1) + 1 = N := by dsimp only [N]; omega
  rcases scaledPartialSum_cauchy_poly P₁ q (2 ^ L) (3 ^ L) D (N - 1) hdeg1 hDN with ⟨EP, hEP, _⟩
  have hP0 := scaledPartialSum_poly_of_ge P₀ (2 ^ L) (3 ^ L) D (N - 1) hdeg0 hDN
  rw [hN1] at hEP hP0
  rcases hval.2 N (by dsimp only [N]; omega) with ⟨k₁, hk₁⟩
  -- Congruence: (2^L)^N ∣ (b * S_N(E) - (3^L)^{N - 1 - D} * A).
  have hcong : ((2 : Int) ^ (N * L)) ∣
      ((b : Int) * scaledPartialSum E (2 ^ L) (3 ^ L) N -
        ((3 ^ L : Nat) : Int) ^ (N - 1 - D) * A) := by
    have h2NL : ((2 ^ L : Nat) : Int) ^ N = (2 : Int) ^ (N * L) := by
      have h2 : ((2 ^ L : Nat) : Int) = (2 : Int) ^ L := by exact_mod_cast rfl
      rw [h2, ← Int.pow_mul, Nat.mul_comm]
    -- First show 2^(N*L) ∣ (3^L)^D * (b * S_N(E) - (3^L)^{N-1-D} * A), then cancel odd 3^(D*L).
    have hwith3 : ((2 : Int) ^ (N * L)) ∣
        ((3 : Int) ^ (D * L) *
          ((b : Int) * scaledPartialSum E (2 ^ L) (3 ^ L) N -
            ((3 ^ L : Nat) : Int) ^ (N - 1 - D) * A)) := by
      have h3DL : (3 : Int) ^ (D * L) = ((3 ^ L : Nat) : Int) ^ D := by
        have h3 : ((3 ^ L : Nat) : Int) = (3 : Int) ^ L := by exact_mod_cast rfl
        rw [h3, ← Int.pow_mul, Nat.mul_comm]
      have h3N1 : ((3 ^ L : Nat) : Int) ^ D * ((3 ^ L : Nat) : Int) ^ (N - 1 - D) =
          ((3 ^ L : Nat) : Int) ^ (N - 1) := by
        rw [← Int.pow_add]; congr 1; omega
      have hSE : scaledPartialSum E (2 ^ L) (3 ^ L) N =
          scaledPartialSum (polyCoeff P₀) (2 ^ L) (3 ^ L) N +
          scaledPartialSum (cauchyCoeff (polyCoeff P₁) q) (2 ^ L) (3 ^ L) N :=
        scaledPartialSum_add ..
      refine ⟨polyEvalScaled P₁ (2 ^ L) (3 ^ L) D * k₁ - (b : Int) * EP, ?_⟩
      rw [h3DL, ← h2NL, hSE, hP0, Int.mul_sub, Int.mul_add, Int.mul_add]
      have h1 : ((3 ^ L : Nat) : Int) ^ D * ((b : Int) * (((3 ^ L : Nat) : Int) ^ (N - 1 - D) * polyEvalScaled P₀ (2 ^ L) (3 ^ L) D)) =
          ((3 ^ L : Nat) : Int) ^ (N - 1) * ((b : Int) * polyEvalScaled P₀ (2 ^ L) (3 ^ L) D) := by
        rw [← h3N1]; ac_rfl
      have h2 : ((3 ^ L : Nat) : Int) ^ D * ((b : Int) * scaledPartialSum (cauchyCoeff (polyCoeff P₁) q) (2 ^ L) (3 ^ L) N) =
          (b : Int) * (polyEvalScaled P₁ (2 ^ L) (3 ^ L) D * scaledPartialSum q (2 ^ L) (3 ^ L) N -
            ((2 ^ L : Nat) : Int) ^ N * EP) := by
        have hsub : ((3 ^ L : Nat) : Int) ^ D * scaledPartialSum (cauchyCoeff (polyCoeff P₁) q) (2 ^ L) (3 ^ L) N =
            polyEvalScaled P₁ (2 ^ L) (3 ^ L) D * scaledPartialSum q (2 ^ L) (3 ^ L) N -
            ((2 ^ L : Nat) : Int) ^ N * EP := by omega
        calc ((3 ^ L : Nat) : Int) ^ D * ((b : Int) * scaledPartialSum (cauchyCoeff (polyCoeff P₁) q) (2 ^ L) (3 ^ L) N)
            = (b : Int) * (((3 ^ L : Nat) : Int) ^ D * scaledPartialSum (cauchyCoeff (polyCoeff P₁) q) (2 ^ L) (3 ^ L) N) := by ac_rfl
          _ = (b : Int) * (polyEvalScaled P₁ (2 ^ L) (3 ^ L) D * scaledPartialSum q (2 ^ L) (3 ^ L) N -
                ((2 ^ L : Nat) : Int) ^ N * EP) := by rw [hsub]
      have h3 : ((3 ^ L : Nat) : Int) ^ D * (((3 ^ L : Nat) : Int) ^ (N - 1 - D) * A) =
          ((3 ^ L : Nat) : Int) ^ (N - 1) * A := by
        rw [← Int.mul_assoc, h3N1]
      rw [h1, h2, h3]
      dsimp only [A]
      rw [Int.mul_add, Int.mul_sub, Int.mul_sub]
      have h4 : ((2 ^ L : Nat) : Int) ^ N * (polyEvalScaled P₁ (2 ^ L) (3 ^ L) D * k₁) =
          polyEvalScaled P₁ (2 ^ L) (3 ^ L) D * ((b : Int) * scaledPartialSum q (2 ^ L) (3 ^ L) N -
            a * ((3 ^ L : Nat) : Int) ^ (N - 1)) := by
        rw [hk₁]; ac_rfl
      rw [Int.mul_sub] at h4
      have h5 : (b : Int) * (polyEvalScaled P₁ (2 ^ L) (3 ^ L) D * scaledPartialSum q (2 ^ L) (3 ^ L) N) =
          polyEvalScaled P₁ (2 ^ L) (3 ^ L) D * ((b : Int) * scaledPartialSum q (2 ^ L) (3 ^ L) N) := by ac_rfl
      have h6 : ((3 ^ L : Nat) : Int) ^ (N - 1) * (a * polyEvalScaled P₁ (2 ^ L) (3 ^ L) D) =
          polyEvalScaled P₁ (2 ^ L) (3 ^ L) D * (a * ((3 ^ L : Nat) : Int) ^ (N - 1)) := by ac_rfl
      have h7 : (b : Int) * (((2 ^ L : Nat) : Int) ^ N * EP) =
          ((2 ^ L : Nat) : Int) ^ N * ((b : Int) * EP) := by ac_rfl
      omega
    exact pow2_dvd_of_pow2_dvd_pow3_mul hwith3
  -- Leading-term expansion of S_N(E).
  rcases scaledPartialSum_vanishing_prefix E L m N hvan (by dsimp only [N]; omega) with ⟨R, hSE_eq⟩
  -- Part 1: 2^(m*L) ∣ A.
  have hdvd_A : ((2 : Int) ^ (m * L)) ∣ A := by
    have hml_le : m * L ≤ N * L := Nat.mul_le_mul_right L (by dsimp only [N]; omega)
    rcases hcong with ⟨k₂, hk₂⟩
    have h3_cast : ((3 ^ L : Nat) : Int) ^ (N - 1 - D) = (3 : Int) ^ ((N - 1 - D) * L) := by
      have h3 : ((3 ^ L : Nat) : Int) = (3 : Int) ^ L := by exact_mod_cast rfl
      rw [h3, ← Int.pow_mul, Nat.mul_comm]
    have hdvd_3A : ((2 : Int) ^ (m * L)) ∣ ((3 : Int) ^ ((N - 1 - D) * L) * A) := by
      refine ⟨(b : Int) * (E m * (3 : Int) ^ ((N - 1 - m) * L) + (2 : Int) ^ L * R) -
          (2 : Int) ^ (N * L - m * L) * k₂, ?_⟩
      rw [← h3_cast, Int.mul_sub]
      have h1 : (2 : Int) ^ (m * L) * ((2 : Int) ^ (N * L - m * L) * k₂) =
          (2 : Int) ^ (N * L) * k₂ := by
        rw [← Int.mul_assoc, ← Int.pow_add]; congr 2; omega
      have h2 : (2 : Int) ^ (m * L) * ((b : Int) * (E m * (3 : Int) ^ ((N - 1 - m) * L) + (2 : Int) ^ L * R)) =
          (b : Int) * scaledPartialSum E (2 ^ L) (3 ^ L) N := by
        rw [hSE_eq]; ac_rfl
      omega
    exact pow2_dvd_of_pow2_dvd_pow3_mul hdvd_3A
  -- Part 2: A ≠ 0 (since v2(b * S_N(E)) = vb + m * L + v < N * L).
  have hA_ne : A ≠ 0 := by
    intro hA0
    rw [hA0, Int.mul_zero, Int.sub_zero] at hcong
    -- Express W := E m * 3^((N-1-m)*L) + 2^L * R and show 2^(v + 1) does NOT divide W.
    let W := E m * (3 : Int) ^ ((N - 1 - m) * L) + (2 : Int) ^ L * R
    have hW_not_dvd : ¬ (2 ^ (v + 1) ∣ Int.natAbs W) := by
      intro hdW
      -- Since L ≥ v + 1, 2^(v + 1) ∣ 2^L * R, so 2^(v + 1) ∣ E m * 3^((N-1-m)*L).
      have hL_ge' : v + 1 ≤ L := hL_ge
      have hd_R : ((2 : Int) ^ (v + 1)) ∣ ((2 : Int) ^ L * R) := by
        refine ⟨(2 : Int) ^ (L - (v + 1)) * R, ?_⟩
        rw [← Int.mul_assoc, ← Int.pow_add]; congr 2; omega
      have hd_W_int : ((2 : Int) ^ (v + 1)) ∣ W := by
        rcases hdW with ⟨c, hc⟩
        have hcI : (Int.natAbs W : Int) = (2 : Int) ^ (v + 1) * (c : Int) := by exact_mod_cast hc
        by_cases hs : 0 ≤ W
        · exact ⟨(c : Int), by omega⟩
        · exact ⟨-(c : Int), by rw [Int.mul_neg]; omega⟩
      have hd_term : ((2 : Int) ^ (v + 1)) ∣ (E m * (3 : Int) ^ ((N - 1 - m) * L)) := by
        rcases hd_W_int with ⟨c₁, hc₁⟩
        rcases hd_R with ⟨c₂, hc₂⟩
        refine ⟨c₁ - c₂, ?_⟩
        rw [Int.mul_sub]; dsimp only [W] at hc₁; omega
      have hd_Em : ((2 : Int) ^ (v + 1)) ∣ E m := by
        rw [Int.mul_comm] at hd_term
        exact pow2_dvd_of_pow2_dvd_pow3_mul hd_term
      have hd_Em_nat : 2 ^ (v + 1) ∣ Int.natAbs (E m) := by
        rcases hd_Em with ⟨c, hc⟩
        refine ⟨Int.natAbs c, ?_⟩
        have habs := congrArg Int.natAbs hc
        simp only [Int.natAbs_mul, Int.natAbs_pow] at habs
        exact habs
      have hge := (v2_ge_iff hEm_pos).mpr hd_Em_nat
      dsimp only [v] at hge
      omega
    have hNL_ge : vb + m * L + (v + 1) ≤ N * L := by
      have hL_ge' : v + 1 ≤ L := hL_ge
      have hL1 : 1 ≤ L := by omega
      have h1 : vb + m + v + 1 ≤ N := by dsimp only [N]; omega
      have h2 : (vb + v + 1) ≤ (vb + v + 1) * L := Nat.le_mul_of_pos_right _ hL1
      have h3 : (vb + m + v + 1) * L ≤ N * L := Nat.mul_le_mul_right L h1
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at h3
      have h4 : vb + v + 1 ≤ vb * L + v * L + 1 * L := by
        rw [← Nat.add_mul, ← Nat.add_mul]; exact h2
      omega
    rcases hcong with ⟨k₂, hk₂⟩
    rw [hSE_eq] at hk₂
    have habs := congrArg Int.natAbs hk₂
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at habs
    change b * (2 ^ (m * L) * Int.natAbs W) = 2 ^ (N * L) * Int.natAbs k₂ at habs
    have hW_pos : 0 < Int.natAbs W := by
      by_cases hz : Int.natAbs W = 0
      · exact False.elim (hW_not_dvd (by rw [hz]; exact Nat.dvd_zero _))
      · omega
    have hv_lhs : v2 (b * (2 ^ (m * L) * Int.natAbs W)) = vb + m * L + v2 (Int.natAbs W) := by
      rw [v2_mul hb_pos (Nat.mul_pos (Nat.two_pow_pos _) hW_pos),
          v2_mul (Nat.two_pow_pos _) hW_pos,
          show v2 (2 ^ (m * L)) = m * L by
            have := v2_pow2_mul_odd (m * L) 1 (by decide)
            simpa using this]
      dsimp only [vb]; omega
    have hd_all : 2 ^ (N * L) ∣ b * (2 ^ (m * L) * Int.natAbs W) := ⟨Int.natAbs k₂, habs⟩
    have hv_ge : N * L ≤ v2 (b * (2 ^ (m * L) * Int.natAbs W)) :=
      (v2_ge_iff (Nat.mul_pos hb_pos (Nat.mul_pos (Nat.two_pow_pos _) hW_pos))).mpr hd_all
    rw [hv_lhs] at hv_ge
    have hvW : v + 1 ≤ v2 (Int.natAbs W) := by omega
    exact hW_not_dvd ((v2_ge_iff hW_pos).mp hvW)
  refine ⟨hA_ne, ?_⟩
  rcases hdvd_A with ⟨c, hc⟩
  have habs := congrArg Int.natAbs hc
  simp only [Int.natAbs_mul, Int.natAbs_pow] at habs
  change Int.natAbs A = 2 ^ (m * L) * Int.natAbs c at habs
  have hc_pos : 1 ≤ Int.natAbs c := by
    by_cases hz : Int.natAbs c = 0
    · rw [hz, Nat.mul_zero] at habs; exact False.elim (hA_ne (Int.natAbs_eq_zero.mp habs))
    · omega
  calc 2 ^ (m * L) = 2 ^ (m * L) * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ (m * L) * Int.natAbs c := Nat.mul_le_mul_left _ hc_pos
    _ = Int.natAbs A := habs.symm

/-- Helper: well-ordering on `Nat` (existence of minimal witness). -/
private theorem exists_min_nat {P : Nat → Prop} (hex : ∃ n, P n) :
    ∃ m, P m ∧ ∀ i, i < m → ¬ P i := by
  rcases hex with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ i, i < n ∧ P i
    · rcases hlt with ⟨i, hin, hi⟩
      exact ih i hin hi
    · exact ⟨n, hn, fun i hin hi => hlt ⟨i, hin, hi⟩⟩

/-- Helper: geometric sum `∑_{j < n} k^(s + j)` for height tracking. -/
private def geomPowSum (k s : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => geomPowSum k s n + k ^ (s + n)

/-- **Self-Contained Elementary Rank-2 `2`-Adic Mahler Lifting Theorem (100% Unconditional):**
Let `q : Nat → Int` be a non-rational sequence (`¬ IsRationalSeries q`) satisfying a rank-`2`
`M_k`-Mahler functional equation (`k ≥ 2`) over `ℤ[z]`:
`V(z) · Q(z) = U(z) · Q(z^k) + W(z)` (with `deg(U, V, W) ≤ Δ`).
If `(2/3)^{k^s}` is a regular point (`U((2/3)^{k^{s+n}}) ≠ 0` for all `n : Nat`), then `Q(z)`
**cannot** take a rational `2`-adic value at `(2/3)^{k^s}`. -/
theorem rank2_mahler_2adic_irrationality {q : Nat → Int} {U V W : IntPoly}
    {k s Δ b₀ : Nat} {a₀ : Int}
    (hk : 2 ≤ k)
    (hnrat : ¬ IsRationalSeries q)
    (hdegU : ∀ i, Δ < i → polyCoeff U i = 0)
    (hdegV : ∀ i, Δ < i → polyCoeff V i = 0)
    (hdegW : ∀ i, Δ < i → polyCoeff W i = 0)
    (hfeq : ∀ n, cauchyCoeff (polyCoeff V) q n =
      cauchyCoeff (polyCoeff U) (dilate k q) n + polyCoeff W n)
    (hreg : ∀ n, polyEvalScaled U (2 ^ (k ^ (s + n))) (3 ^ (k ^ (s + n))) Δ ≠ 0)
    (hval0 : HasRAdicValue (2 ^ (k ^ s)) (2 ^ (k ^ s)) (3 ^ (k ^ s)) q a₀ b₀) :
    False := by
  -- Step 1: Choose D = 4 * Δ + 1 so that 3^(D + Δ) = 3^(5*Δ + 1) ≤ 4^(4*Δ + 1) = 2^(2*D).
  let D := 4 * Δ + 1
  -- Build a nonzero linear form E(z) = P₀(z) + P₁(z) Q(z) vanishing up to order 2*D + 1.
  let matA : Nat → Nat → Int := fun n j =>
    if j < D + 1 then (if n = j then 1 else 0)
    else
      let i := j - (D + 1)
      if n < i then 0 else q (n - i)
  rcases exists_nonzero_int_kernel (2 * D + 1) (2 * D + 2) matA (by omega) with ⟨x, ⟨j₀, hj₀, hxj₀⟩, hxEq⟩
  let P₀ : IntPoly := List.ofFn (fun (i : Fin (D + 1)) => x i.1)
  let P₁ : IntPoly := List.ofFn (fun (i : Fin (D + 1)) => x (D + 1 + i.1))
  have hP0_c : ∀ i, polyCoeff P₀ i = if i < D + 1 then x i else 0 := by
    intro i
    by_cases hi : i < D + 1
    · change P₀.getD i 0 = _; rw [List.getD_eq_getElem?_getD]; dsimp only [P₀]
      rw [List.getElem?_ofFn]; simp [hi]
    · rw [polyCoeff_eq_zero_of_ge P₀ (by simp [P₀]; omega)]; simp [hi]
  have hP1_c : ∀ i, polyCoeff P₁ i = if i < D + 1 then x (D + 1 + i) else 0 := by
    intro i
    by_cases hi : i < D + 1
    · change P₁.getD i 0 = _; rw [List.getD_eq_getElem?_getD]; dsimp only [P₁]
      rw [List.getElem?_ofFn]; simp [hi]
    · rw [polyCoeff_eq_zero_of_ge P₁ (by simp [P₁]; omega)]; simp [hi]
  have hdeg0 : ∀ i, D < i → polyCoeff P₀ i = 0 := fun i hi => by rw [hP0_c]; simp [show ¬ (i < D + 1) by omega]
  have hdeg1 : ∀ i, D < i → polyCoeff P₁ i = 0 := fun i hi => by rw [hP1_c]; simp [show ¬ (i < D + 1) by omega]
  -- Verify E(n) = 0 for all n < 2 * D + 1.
  let E : Nat → Int := fun n => polyCoeff P₀ n + cauchyCoeff (polyCoeff P₁) q n
  have hE_van : ∀ n, n < 2 * D + 1 → E n = 0 := by
    intro n hn
    have hrow := hxEq n hn
    -- Split sumRange over 0 .. 2*D+2 into [0 .. D+1) + [D+1 .. 2*D+2).
    have hsplit : ∀ a b (f : Nat → Int),
        sumRange f 0 (a + b) = sumRange f 0 a + sumRange (fun i => f (a + i)) 0 b := by
      intro a b f
      induction b with
      | zero => simp [sumRange]
      | succ b ihb =>
        have hL : sumRange f 0 (a + (b + 1)) = sumRange f 0 (a + b) + f (a + b) := by
          simp only [← Nat.add_assoc, sumRange_succ_local, Nat.zero_add]
        have hR : sumRange (fun i => f (a + i)) 0 (b + 1) =
            sumRange (fun i => f (a + i)) 0 b + f (a + b) := by
          simp only [sumRange_succ_local, Nat.zero_add]
        rw [hL, hR, ihb]; omega
    have h2D2 : 2 * D + 2 = (D + 1) + (D + 1) := by omega
    rw [h2D2, hsplit] at hrow
    have hpart0 : sumRange (fun j => matA n j * x j) 0 (D + 1) = polyCoeff P₀ n := by
      have h1 : ∀ M, M ≤ D + 1 →
          sumRange (fun j => matA n j * x j) 0 M = if n < M then x n else 0 := by
        intro M hM
        induction M with
        | zero => simp [sumRange]
        | succ M ihM =>
          have hs : sumRange (fun j => matA n j * x j) 0 (M + 1) =
              sumRange (fun j => matA n j * x j) 0 M + matA n M * x M := by
            simp only [sumRange_succ_local, Nat.zero_add]
          rw [hs, ihM (by omega)]
          dsimp only [matA]
          have hMlt : M < D + 1 := by omega
          simp only [hMlt, ↓reduceIte]
          by_cases hnM : n < M
          · have hne : n ≠ M := by omega
            simp [hnM, hne, show n < M + 1 by omega]
          · by_cases heq : n = M
            · subst heq; simp
            · simp [hnM, heq, show ¬ (n < M + 1) by omega]
      rw [h1 (D + 1) (Nat.le_refl _), hP0_c n]
    have hpart1 : sumRange (fun i => matA n (D + 1 + i) * x (D + 1 + i)) 0 (D + 1) =
        cauchyCoeff (polyCoeff P₁) q n := by
      have hcongr : sumRange (fun i => matA n (D + 1 + i) * x (D + 1 + i)) 0 (D + 1) =
          sumRange (fun i => polyCoeff P₁ i * (if n < i then 0 else q (n - i))) 0 (D + 1) := by
        apply sumRange_congr_local
        intro i hi
        simp only [Nat.zero_add]
        dsimp only [matA]
        rw [hP1_c i]
        simp only [show ¬ (D + 1 + i < D + 1) by omega, hi, ↓reduceIte, Nat.add_sub_cancel_left]
        split <;> simp [Int.mul_comm]
      rw [hcongr]
      unfold cauchyCoeff
      by_cases hnD : n ≤ D
      · have hpad : ∀ M, n + 1 ≤ M →
            sumRange (fun i => polyCoeff P₁ i * (if n < i then 0 else q (n - i))) 0 M =
            sumRange (fun i => polyCoeff P₁ i * q (n - i)) 0 (n + 1) := by
          intro M hM
          induction M with
          | zero => omega
          | succ M ihM =>
            by_cases heq : M = n
            · subst heq
              apply sumRange_congr_local
              intro i hi
              simp only [Nat.zero_add, show ¬ (M < i) by omega, ↓reduceIte]
            · rw [sumRange_succ_local, ihM (by omega)]
              simp only [Nat.zero_add, show n < M by omega, ↓reduceIte, Int.mul_zero, Int.add_zero]
        exact hpad (D + 1) (by omega)
      · have hpad : ∀ M, D + 1 ≤ M →
            sumRange (fun i => polyCoeff P₁ i * q (n - i)) 0 M =
            sumRange (fun i => polyCoeff P₁ i * (if n < i then 0 else q (n - i))) 0 (D + 1) := by
          intro M hM
          induction M with
          | zero => omega
          | succ M ihM =>
            by_cases heq : M = D
            · subst heq
              apply sumRange_congr_local
              intro i hi
              simp only [Nat.zero_add, show ¬ (n < i) by omega, ↓reduceIte]
            · rw [sumRange_succ_local, ihM (by omega), hdeg1 (0 + M) (by omega)]
              simp
        exact (hpad (n + 1) (by omega)).symm
    rw [hpart0, hpart1] at hrow
    exact hrow
  -- Step 2: Because q is NOT rational, E is not identically zero!
  have hE_nz : ∃ m, E m ≠ 0 := by
    refine Classical.byContradiction (fun hall => ?_)
    have hall0 : ∀ n, E n = 0 := fun n => Classical.byContradiction (fun hne => hall ⟨n, hne⟩)
    -- If P₁ = 0 then P₀ = 0, contradicting x j₀ ≠ 0.
    by_cases hP1_nz : ∃ i, polyCoeff P₁ i ≠ 0
    · -- Then P₁ * q = -P₀, so q is rational!
      let negP₀ : IntPoly := P₀.map (fun c => -c)
      have hnegP0 : ∀ n, polyCoeff negP₀ n = -polyCoeff P₀ n := by
        intro n
        unfold polyCoeff negP₀
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases P₀[n]? <;> rfl
      exact hnrat ⟨negP₀, P₁, hP1_nz, fun n => by
        have h0 := hall0 n; dsimp only [E] at h0; rw [hnegP0 n]; omega⟩
    · have hP1_zero : ∀ i, polyCoeff P₁ i = 0 :=
        fun i => Classical.byContradiction (fun hne => hP1_nz ⟨i, hne⟩)
      have hP0_zero : ∀ n, polyCoeff P₀ n = 0 := by
        intro n
        have h0 := hall0 n
        dsimp only [E, cauchyCoeff] at h0
        have hc0 : sumRange (fun i => polyCoeff P₁ i * q (n - i)) 0 (n + 1) = 0 := by
          have hz : sumRange (fun i => polyCoeff P₁ i * q (n - i)) 0 (n + 1) =
              sumRange (fun _ => (0 : Int)) 0 (n + 1) := by
            apply sumRange_congr_local; intro i _; simp [hP1_zero]
          rw [hz, sumRange_zero_fn_local]
        omega
      by_cases hj : j₀ < D + 1
      · have h0 := hP0_zero j₀; rw [hP0_c j₀] at h0; simp [hj] at h0; exact hxj₀ h0
      · have h0 := hP1_zero (j₀ - (D + 1)); rw [hP1_c] at h0
        have hlt' : j₀ - (D + 1) < D + 1 := by omega
        have hadd' : D + 1 + (j₀ - (D + 1)) = j₀ := by omega
        simp [hlt', hadd'] at h0; exact hxj₀ h0
  rcases exists_min_nat hE_nz with ⟨m, hEm, hmin⟩
  have hm_ge : 2 * D + 1 ≤ m := by
    by_cases hlt : m < 2 * D + 1
    · exact False.elim (hEm (hE_van m hlt))
    · omega
  -- Step 3: Build the iterated rational 2-adic values (a_n, b_n) with explicit height bound.
  let Cstep : Nat := 2 * (Δ + 1) * (polyNorm1 U + polyNorm1 V + polyNorm1 W + 1) + 1
  have hCstep_pos : 1 ≤ Cstep := by dsimp only [Cstep]; omega
  let H0 : Nat := max (Int.natAbs a₀) b₀ + 1
  have hgeom_lt : ∀ n, geomPowSum k s n < k ^ (s + n) := by
    intro n
    induction n with
    | zero => exact Nat.pow_pos (by omega)
    | succ n ih =>
      show geomPowSum k s n + k ^ (s + n) < k ^ (s + (n + 1))
      have hpow : k ^ (s + (n + 1)) = k * k ^ (s + n) := by
        rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]
      have h2k : 2 * k ^ (s + n) ≤ k * k ^ (s + n) := Nat.mul_le_mul_right _ hk
      omega
  have hiter : ∀ n : Nat,
      ∃ (an : Int) (bn : Nat),
        HasRAdicValue (2 ^ (k ^ (s + n))) (2 ^ (k ^ (s + n))) (3 ^ (k ^ (s + n))) q an bn ∧
        Int.natAbs an ≤ H0 * Cstep ^ n * 3 ^ (Δ * geomPowSum k s n) ∧
        bn ≤ H0 * Cstep ^ n * 3 ^ (Δ * geomPowSum k s n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨a₀, b₀, hval0, ?_, ?_⟩
      · simp only [Nat.pow_zero, Nat.mul_one, geomPowSum, Nat.mul_zero]; dsimp only [H0]; omega
      · simp only [Nat.pow_zero, Nat.mul_one, geomPowSum, Nat.mul_zero]; dsimp only [H0]; omega
    | succ n ih =>
      rcases ih with ⟨an, bn, hval_n, han_bd, hbn_bd⟩
      let L := k ^ (s + n)
      have hL1 : 1 ≤ L := Nat.pow_pos (by omega)
      have hpush := rank2_2adic_pushforward hk hL1 hdegU hdegV hdegW hfeq hval_n (hreg n)
      have hLk : k * L = k ^ (s + (n + 1)) := by
        dsimp only [L]; rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]
      rw [hLk] at hpush
      let u := polyEvalScaled U (2 ^ L) (3 ^ L) Δ
      let v := polyEvalScaled V (2 ^ L) (3 ^ L) Δ
      let w := polyEvalScaled W (2 ^ L) (3 ^ L) Δ
      let sgn : Int := if 0 < u then 1 else -1
      have h2le3 : 2 ^ L ≤ 3 ^ L := Nat.pow_le_pow_left (by decide) L
      have hu_bd : Int.natAbs u ≤ (Δ + 1) * polyNorm1 U * 3 ^ (Δ * L) := by
        have h := natAbs_polyEvalScaled_le U h2le3 Δ
        rw [← Nat.pow_mul, Nat.mul_comm L Δ] at h; exact h
      have hv_bd : Int.natAbs v ≤ (Δ + 1) * polyNorm1 V * 3 ^ (Δ * L) := by
        have h := natAbs_polyEvalScaled_le V h2le3 Δ
        rw [← Nat.pow_mul, Nat.mul_comm L Δ] at h; exact h
      have hw_bd : Int.natAbs w ≤ (Δ + 1) * polyNorm1 W * 3 ^ (Δ * L) := by
        have h := natAbs_polyEvalScaled_le W h2le3 Δ
        rw [← Nat.pow_mul, Nat.mul_comm L Δ] at h; exact h
      let Mprev := H0 * Cstep ^ n * 3 ^ (Δ * geomPowSum k s n)
      have hMnext : Cstep * 3 ^ (Δ * L) * Mprev =
          H0 * Cstep ^ (n + 1) * 3 ^ (Δ * geomPowSum k s (n + 1)) := by
        have hg : geomPowSum k s (n + 1) = geomPowSum k s n + L := rfl
        have h3eq : 3 ^ (Δ * geomPowSum k s (n + 1)) = 3 ^ (Δ * geomPowSum k s n) * 3 ^ (Δ * L) := by
          rw [hg, Nat.mul_add, Nat.pow_add]
        rw [h3eq, Nat.pow_succ]
        dsimp only [Mprev]; ac_rfl
      have han'_bd : Int.natAbs (sgn * (v * an - w * (bn : Int))) ≤
          H0 * Cstep ^ (n + 1) * 3 ^ (Δ * geomPowSum k s (n + 1)) := by
        rw [← hMnext]
        have hsgn_abs : Int.natAbs sgn = 1 := by dsimp only [sgn]; split <;> decide
        rw [Int.natAbs_mul, hsgn_abs, Nat.one_mul]
        have htri : Int.natAbs (v * an - w * (bn : Int)) ≤
            Int.natAbs (v * an) + Int.natAbs (w * (bn : Int)) := by
          have hsub : v * an - w * (bn : Int) = v * an + -(w * (bn : Int)) := by omega
          rw [hsub]
          calc Int.natAbs (v * an + -(w * (bn : Int)))
              ≤ Int.natAbs (v * an) + Int.natAbs (-(w * (bn : Int))) := Int.natAbs_add_le _ _
            _ = Int.natAbs (v * an) + Int.natAbs (w * (bn : Int)) := by rw [Int.natAbs_neg]
        have h1 : Int.natAbs (v * an) ≤ ((Δ + 1) * polyNorm1 V) * (3 ^ (Δ * L) * Mprev) := by
          rw [Int.natAbs_mul]
          calc Int.natAbs v * Int.natAbs an
              ≤ ((Δ + 1) * polyNorm1 V * 3 ^ (Δ * L)) * Mprev := Nat.mul_le_mul hv_bd han_bd
            _ = ((Δ + 1) * polyNorm1 V) * (3 ^ (Δ * L) * Mprev) := by ac_rfl
        have h2 : Int.natAbs (w * (bn : Int)) ≤ ((Δ + 1) * polyNorm1 W) * (3 ^ (Δ * L) * Mprev) := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          calc Int.natAbs w * bn
              ≤ ((Δ + 1) * polyNorm1 W * 3 ^ (Δ * L)) * Mprev := Nat.mul_le_mul hw_bd hbn_bd
            _ = ((Δ + 1) * polyNorm1 W) * (3 ^ (Δ * L) * Mprev) := by ac_rfl
        have hcoeff : (Δ + 1) * polyNorm1 V + (Δ + 1) * polyNorm1 W ≤ Cstep := by
          dsimp only [Cstep]
          have hle1 : polyNorm1 V ≤ polyNorm1 U + polyNorm1 V + polyNorm1 W + 1 := by omega
          have hle2 : polyNorm1 W ≤ polyNorm1 U + polyNorm1 V + polyNorm1 W + 1 := by omega
          have ha := Nat.mul_le_mul_left (Δ + 1) hle1
          have hb := Nat.mul_le_mul_left (Δ + 1) hle2
          have h2m : 2 * (Δ + 1) * (polyNorm1 U + polyNorm1 V + polyNorm1 W + 1) =
              (Δ + 1) * (polyNorm1 U + polyNorm1 V + polyNorm1 W + 1) +
              (Δ + 1) * (polyNorm1 U + polyNorm1 V + polyNorm1 W + 1) := by
            rw [Nat.two_mul, Nat.add_mul]
          omega
        calc Int.natAbs (v * an - w * (bn : Int))
            ≤ ((Δ + 1) * polyNorm1 V) * (3 ^ (Δ * L) * Mprev) +
              ((Δ + 1) * polyNorm1 W) * (3 ^ (Δ * L) * Mprev) := Nat.le_trans htri (Nat.add_le_add h1 h2)
          _ = ((Δ + 1) * polyNorm1 V + (Δ + 1) * polyNorm1 W) * (3 ^ (Δ * L) * Mprev) := (Nat.add_mul _ _ _).symm
          _ ≤ Cstep * (3 ^ (Δ * L) * Mprev) := Nat.mul_le_mul_right _ hcoeff
          _ = Cstep * 3 ^ (Δ * L) * Mprev := by ac_rfl
      have hbn'_bd : Int.natAbs u * bn ≤
          H0 * Cstep ^ (n + 1) * 3 ^ (Δ * geomPowSum k s (n + 1)) := by
        rw [← hMnext]
        have hcoeff : (Δ + 1) * polyNorm1 U ≤ Cstep := by
          dsimp only [Cstep]
          have hle1 : polyNorm1 U ≤ polyNorm1 U + polyNorm1 V + polyNorm1 W + 1 := by omega
          have ha := Nat.mul_le_mul_left (Δ + 1) hle1
          have h2m : 2 * (Δ + 1) * (polyNorm1 U + polyNorm1 V + polyNorm1 W + 1) =
              (Δ + 1) * (polyNorm1 U + polyNorm1 V + polyNorm1 W + 1) +
              (Δ + 1) * (polyNorm1 U + polyNorm1 V + polyNorm1 W + 1) := by
            rw [Nat.two_mul, Nat.add_mul]
          omega
        calc Int.natAbs u * bn
            ≤ ((Δ + 1) * polyNorm1 U * 3 ^ (Δ * L)) * Mprev := Nat.mul_le_mul hu_bd hbn_bd
          _ = ((Δ + 1) * polyNorm1 U) * (3 ^ (Δ * L) * Mprev) := by ac_rfl
          _ ≤ Cstep * (3 ^ (Δ * L) * Mprev) := Nat.mul_le_mul_right _ hcoeff
          _ = Cstep * 3 ^ (Δ * L) * Mprev := by ac_rfl
      exact ⟨sgn * (v * an - w * (bn : Int)), Int.natAbs u * bn, hpush, han'_bd, hbn'_bd⟩
  -- Step 4: Choose n sufficiently large to clash 2^(L_n) ≤ C_tot * Cstep^n!
  let v := v2 (Int.natAbs (E m))
  let Ctot := (D + 1) * (polyNorm1 P₀ + polyNorm1 P₁ + 1) * H0 + 1
  -- Show ∃ n ≥ v + 1 such that Ctot + Cstep * n < 2^n.
  have h2pow_gt : ∀ K : Nat, ∃ n : Nat, v + 1 ≤ n ∧ K * n + K < 2 ^ n := by
    intro K
    -- For every t, 2^(t + 4) > (t + 4) * (t + 4), so pick n = max (v + 1) (K + 4).
    have hsq : ∀ t : Nat, (t + 4) * (t + 4) ≤ 2 ^ (t + 4) := by
      intro t
      induction t with
      | zero => decide
      | succ t iht =>
        have hpow : 2 ^ (t + 1 + 4) = 2 * 2 ^ (t + 4) := by
          have : t + 1 + 4 = (t + 4) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        have hstep : (t + 1 + 4) * (t + 1 + 4) ≤ 2 * ((t + 4) * (t + 4)) := by
          have h1 : (t + 1 + 4) * (t + 1 + 4) = (t + 4) * (t + 4) + 2 * (t + 4) + 1 := by
            have : t + 1 + 4 = (t + 4) + 1 := by omega
            rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
          have h2 : 2 * (t + 4) + 1 ≤ (t + 4) * (t + 4) := by
            have : 4 * (t + 4) ≤ (t + 4) * (t + 4) := Nat.mul_le_mul_right (t + 4) (by omega)
            omega
          omega
        omega
    let n := max (v + 1) (K + 4)
    refine ⟨n, Nat.le_max_left _ _, ?_⟩
    have hn4 : 4 ≤ n := by dsimp only [n]; omega
    have hsqn : n * n ≤ 2 ^ n := by
      have h := hsq (n - 4)
      have heq : n - 4 + 4 = n := by omega
      rw [heq] at h; exact h
    have hKlt : K + 1 < n := by dsimp only [n]; omega
    have hmul : (K + 1) * n < n * n := Nat.mul_lt_mul_of_pos_right hKlt (by omega)
    have hKmul : K * n + K < (K + 1) * n := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  rcases h2pow_gt (Ctot + Cstep) with ⟨n, hnv, hclash⟩
  rcases hiter n with ⟨an, bn, hval_n, han_bd, hbn_bd⟩
  let L := k ^ (s + n)
  have h2n_le_L : 2 ^ n ≤ L := by
    dsimp only [L]
    calc 2 ^ n ≤ k ^ n := Nat.pow_le_pow_left hk n
      _ ≤ k ^ (s + n) := Nat.pow_le_pow_right (by omega) (by omega)
  have hv_le_L : v + 1 ≤ L := by
    have hlin : ∀ t, t < 2 ^ t := by
      intro t; induction t with | zero => decide | succ t iht => rw [Nat.pow_succ]; omega
    have := hlin n
    omega
  have ⟨_, hlow⟩ := aux_form_2adic_lower_bound hdeg0 hdeg1 hval_n
    (fun i hi => Classical.byContradiction (hmin i hi)) hEm hv_le_L
  -- Upper bound on |A_n| = |bn * P₀_scaled + an * P₁_scaled|.
  let An := (bn : Int) * polyEvalScaled P₀ (2 ^ L) (3 ^ L) D +
            an * polyEvalScaled P₁ (2 ^ L) (3 ^ L) D
  have h2le3 : 2 ^ L ≤ 3 ^ L := Nat.pow_le_pow_left (by decide) L
  have hP0_bd : Int.natAbs (polyEvalScaled P₀ (2 ^ L) (3 ^ L) D) ≤ (D + 1) * polyNorm1 P₀ * 3 ^ (D * L) := by
    have h := natAbs_polyEvalScaled_le P₀ h2le3 D
    rw [← Nat.pow_mul, Nat.mul_comm L D] at h; exact h
  have hP1_bd : Int.natAbs (polyEvalScaled P₁ (2 ^ L) (3 ^ L) D) ≤ (D + 1) * polyNorm1 P₁ * 3 ^ (D * L) := by
    have h := natAbs_polyEvalScaled_le P₁ h2le3 D
    rw [← Nat.pow_mul, Nat.mul_comm L D] at h; exact h
  have hAn_up : Int.natAbs An ≤ Ctot * Cstep ^ n * 3 ^ ((D + Δ) * L) := by
    have htri := Int.natAbs_add_le
      ((bn : Int) * polyEvalScaled P₀ (2 ^ L) (3 ^ L) D)
      (an * polyEvalScaled P₁ (2 ^ L) (3 ^ L) D)
    have h3g : 3 ^ (Δ * geomPowSum k s n) ≤ 3 ^ (Δ * L) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left Δ (Nat.le_of_lt (hgeom_lt n)))
    let Mn := H0 * Cstep ^ n * 3 ^ (Δ * L)
    have han' : Int.natAbs an ≤ Mn := Nat.le_trans han_bd (Nat.mul_le_mul_left _ h3g)
    have hbn' : bn ≤ Mn := Nat.le_trans hbn_bd (Nat.mul_le_mul_left _ h3g)
    have h1 : Int.natAbs ((bn : Int) * polyEvalScaled P₀ (2 ^ L) (3 ^ L) D) ≤
        ((D + 1) * polyNorm1 P₀ * H0) * (Cstep ^ n * 3 ^ ((D + Δ) * L)) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      calc bn * Int.natAbs (polyEvalScaled P₀ (2 ^ L) (3 ^ L) D)
          ≤ Mn * ((D + 1) * polyNorm1 P₀ * 3 ^ (D * L)) := Nat.mul_le_mul hbn' hP0_bd
        _ = ((D + 1) * polyNorm1 P₀ * H0) * (Cstep ^ n * (3 ^ (D * L) * 3 ^ (Δ * L))) := by
              dsimp only [Mn]; ac_rfl
        _ = ((D + 1) * polyNorm1 P₀ * H0) * (Cstep ^ n * 3 ^ ((D + Δ) * L)) := by
              rw [← Nat.pow_add, ← Nat.add_mul]
    have h2 : Int.natAbs (an * polyEvalScaled P₁ (2 ^ L) (3 ^ L) D) ≤
        ((D + 1) * polyNorm1 P₁ * H0) * (Cstep ^ n * 3 ^ ((D + Δ) * L)) := by
      rw [Int.natAbs_mul]
      calc Int.natAbs an * Int.natAbs (polyEvalScaled P₁ (2 ^ L) (3 ^ L) D)
          ≤ Mn * ((D + 1) * polyNorm1 P₁ * 3 ^ (D * L)) := Nat.mul_le_mul han' hP1_bd
        _ = ((D + 1) * polyNorm1 P₁ * H0) * (Cstep ^ n * (3 ^ (D * L) * 3 ^ (Δ * L))) := by
              dsimp only [Mn]; ac_rfl
        _ = ((D + 1) * polyNorm1 P₁ * H0) * (Cstep ^ n * 3 ^ ((D + Δ) * L)) := by
              rw [← Nat.pow_add, ← Nat.add_mul]
    have hcoeff : (D + 1) * polyNorm1 P₀ * H0 + (D + 1) * polyNorm1 P₁ * H0 ≤ Ctot := by
      have hsum : (D + 1) * polyNorm1 P₀ * H0 + (D + 1) * polyNorm1 P₁ * H0 =
          (D + 1) * (polyNorm1 P₀ + polyNorm1 P₁) * H0 := by
        rw [← Nat.add_mul, ← Nat.mul_add]
      rw [hsum]
      have hle := Nat.mul_le_mul_right H0 (Nat.mul_le_mul_left (D + 1)
        (by omega : polyNorm1 P₀ + polyNorm1 P₁ ≤ polyNorm1 P₀ + polyNorm1 P₁ + 1))
      dsimp only [Ctot]; omega
    calc Int.natAbs An
        ≤ ((D + 1) * polyNorm1 P₀ * H0) * (Cstep ^ n * 3 ^ ((D + Δ) * L)) +
          ((D + 1) * polyNorm1 P₁ * H0) * (Cstep ^ n * 3 ^ ((D + Δ) * L)) :=
            Nat.le_trans htri (Nat.add_le_add h1 h2)
      _ = ((D + 1) * polyNorm1 P₀ * H0 + (D + 1) * polyNorm1 P₁ * H0) *
            (Cstep ^ n * 3 ^ ((D + Δ) * L)) := (Nat.add_mul _ _ _).symm
      _ ≤ Ctot * (Cstep ^ n * 3 ^ ((D + Δ) * L)) := Nat.mul_le_mul_right _ hcoeff
      _ = Ctot * Cstep ^ n * 3 ^ ((D + Δ) * L) := by ac_rfl
  have h3_lt_4 : 3 ^ (D + Δ) ≤ 2 ^ (2 * D) := by
    have hD1 : D + Δ = 5 * Δ + 1 := by dsimp only [D]; omega
    have hD2 : 2 * D = 8 * Δ + 2 := by dsimp only [D]; omega
    rw [hD1, hD2, Nat.pow_succ, Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
    have h243 : (3 ^ 5) ^ Δ ≤ (2 ^ 8) ^ Δ := Nat.pow_le_pow_left (by decide) Δ
    exact Nat.mul_le_mul h243 (by decide)
  have h3L_le : 3 ^ ((D + Δ) * L) ≤ 2 ^ (2 * D * L) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left h3_lt_4 L
  have hlow' : 2 ^ (m * L) ≤ Int.natAbs An := hlow
  have h2L_le : 2 ^ L ≤ Ctot * Cstep ^ n := by
    have h1 : 2 ^ (2 * D * L) * 2 ^ L ≤ 2 ^ (m * L) := by
      rw [← Nat.pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have : (2 * D + 1) * L = 2 * D * L + L := by rw [Nat.add_mul, Nat.one_mul]
      rw [← this]
      exact Nat.mul_le_mul_right L hm_ge
    have h2 : 2 ^ (2 * D * L) * 2 ^ L ≤ 2 ^ (2 * D * L) * (Ctot * Cstep ^ n) := by
      calc 2 ^ (2 * D * L) * 2 ^ L
          ≤ 2 ^ (m * L) := h1
        _ ≤ Int.natAbs An := hlow'
        _ ≤ Ctot * Cstep ^ n * 3 ^ ((D + Δ) * L) := hAn_up
        _ ≤ Ctot * Cstep ^ n * 2 ^ (2 * D * L) := Nat.mul_le_mul_left _ h3L_le
        _ = 2 ^ (2 * D * L) * (Ctot * Cstep ^ n) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left h2 (Nat.two_pow_pos _)
  have hpow2_ge : ∀ t, t ≤ 2 ^ t := by
    intro t
    induction t with
    | zero => decide
    | succ t iht =>
      rw [Nat.pow_succ]
      have hpos := Nat.two_pow_pos t
      omega
  have hCtot_le : Ctot ≤ 2 ^ Ctot := hpow2_ge Ctot
  have hCstep_le : Cstep ^ n ≤ 2 ^ (Cstep * n) := by
    rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (hpow2_ge Cstep) n
  have hbound : Ctot * Cstep ^ n < 2 ^ L := by
    calc Ctot * Cstep ^ n
        ≤ 2 ^ Ctot * 2 ^ (Cstep * n) := Nat.mul_le_mul hCtot_le hCstep_le
      _ = 2 ^ (Ctot + Cstep * n) := (Nat.pow_add 2 _ _).symm
      _ < 2 ^ (2 ^ n) := by
            apply Nat.pow_lt_pow_right (by decide)
            have h1 : Cstep * n ≤ (Ctot + Cstep) * n := Nat.mul_le_mul_right n (Nat.le_add_left _ _)
            have hlt : Ctot + Cstep * n ≤ (Ctot + Cstep) * n + (Ctot + Cstep) := by omega
            exact Nat.lt_of_le_of_lt hlt hclash
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) h2n_le_L
  omega

/-- **Unconditional Rank-2 Non-Mahler Theorem for All Base-`3/2` Ceiling Orbits (`u₀ ≥ 1`):**
For every seed `u₀ ≥ 1` (including **Antihydra** `u₀ = 7` and **`g_{3/2}`** `u₀ = 1`) and every
base `k ≥ 2`, the ceiling remainder series `Q(z) = ∑ (uSeq u₀ n % 2) z^n` cannot satisfy ANY
rank-`2` `M_k`-Mahler functional equation `V(z) Q(z) = U(z) Q(z^k) + W(z)` that is regular at
`z = 2/3` (nor even singular at `2/3`, whenever a regular shift `(2/3)^{k^s}` preserves rationality
of `Q_2((2/3)^{k^s})`, as holds for every rank-`2` `k`-automatic or `k`-regular system). -/
theorem ceil_3_2_not_rank2_mahler {u₀ k Δ : Nat} {U V W : IntPoly}
    (hu₀ : 1 ≤ u₀) (hk : 2 ≤ k)
    (hdegU : ∀ i, Δ < i → polyCoeff U i = 0)
    (hdegV : ∀ i, Δ < i → polyCoeff V i = 0)
    (hdegW : ∀ i, Δ < i → polyCoeff W i = 0)
    (hfeq : ∀ n, cauchyCoeff (polyCoeff V) (fun j => ((uSeq u₀ j % 2 : Nat) : Int)) n =
      cauchyCoeff (polyCoeff U) (dilate k (fun j => ((uSeq u₀ j % 2 : Nat) : Int))) n + polyCoeff W n)
    (hreg : ∀ n, polyEvalScaled U (2 ^ (k ^ n)) (3 ^ (k ^ n)) Δ ≠ 0) :
    False := by
  have hnrat : ¬ IsRationalSeries (fun j => ((uSeq u₀ j % 2 : Nat) : Int)) := by
    have h := ceiling_orbit_not_rational (r := 2) (p := 3) (q := 2) (u₀ := u₀)
      (by decide) (by decide) (by decide) (by decide) (by decide) hu₀
    have hfun : (fun j => (ceilRem 3 2 u₀ j : Int)) = (fun j => ((uSeq u₀ j % 2 : Nat) : Int)) := by
      funext j; rw [ceilRem_3_2_eq_mod2]
    rwa [hfun] at h
  have hval0 : HasRAdicValue (2 ^ (k ^ 0)) (2 ^ (k ^ 0)) (3 ^ (k ^ 0))
      (fun j => ((uSeq u₀ j % 2 : Nat) : Int)) (-((3 * u₀ : Nat) : Int)) 1 := by
    simp only [Nat.pow_zero, Nat.pow_one]
    refine ⟨Nat.le_refl 1, fun N hN => ?_⟩
    have h := ceil_3_2_2adic_congruence u₀ hN
    change ((2 : Int) ^ N) ∣
      (((1 : Nat) : Int) * scaledPartialSum (fun j => ((uSeq u₀ j % 2 : Nat) : Int)) 2 3 N -
        (-((3 * u₀ : Nat) : Int)) * (3 : Int) ^ (N - 1))
    have hrew : ((1 : Nat) : Int) * scaledPartialSum (fun j => ((uSeq u₀ j % 2 : Nat) : Int)) 2 3 N -
        (-((3 * u₀ : Nat) : Int)) * (3 : Int) ^ (N - 1) =
        scaledPartialSum (fun j => ((uSeq u₀ j % 2 : Nat) : Int)) 2 3 N +
        ((3 * u₀ : Nat) : Int) * (3 : Int) ^ (N - 1) := by
      rw [Int.natCast_one, Int.one_mul, Int.neg_mul]; omega
    rw [hrew]; exact h
  exact rank2_mahler_2adic_irrationality (s := 0) hk hnrat hdegU hdegV hdegW hfeq
    (fun n => by simpa using hreg n) hval0

/-- **Unconditional Rank-2 Non-Mahler Theorem for Antihydra (`a₀ = 8`, `u₀ = 7`) and `g_{3/2}` (`u₀ = 1`):**
Directly rules out Period-Doubling, Thue–Morse, Regular Paperfolding, and every rank-`≤ 2`
`M_k`-Mahler functional equation regular at `z = 2/3` (zero external hypotheses). -/
theorem antihydra_and_g32_not_rank2_mahler {k Δ : Nat} {U V W : IntPoly}
    (hk : 2 ≤ k)
    (hdegU : ∀ i, Δ < i → polyCoeff U i = 0)
    (hdegV : ∀ i, Δ < i → polyCoeff V i = 0)
    (hdegW : ∀ i, Δ < i → polyCoeff W i = 0)
    (hreg : ∀ n, polyEvalScaled U (2 ^ (k ^ n)) (3 ^ (k ^ n)) Δ ≠ 0) :
    (¬ ∀ n, cauchyCoeff (polyCoeff V) (fun j => (((seqA j - 1) % 2 : Nat) : Int)) n =
      cauchyCoeff (polyCoeff U) (dilate k (fun j => (((seqA j - 1) % 2 : Nat) : Int))) n + polyCoeff W n) ∧
    (¬ ∀ n, cauchyCoeff (polyCoeff V) (fun j => ((uSeq 1 j % 2 : Nat) : Int)) n =
      cauchyCoeff (polyCoeff U) (dilate k (fun j => ((uSeq 1 j % 2 : Nat) : Int))) n + polyCoeff W n) := by
  refine ⟨?_, ?_⟩
  · intro hfeq
    have hfun : (fun j => (((seqA j - 1) % 2 : Nat) : Int)) = (fun j => ((uSeq 7 j % 2 : Nat) : Int)) := by
      funext j; rw [(antihydra_uSeq_and_dual_parity j).1]
    rw [hfun] at hfeq
    exact ceil_3_2_not_rank2_mahler (u₀ := 7) (by decide) hk hdegU hdegV hdegW hfeq hreg
  · intro hfeq
    exact ceil_3_2_not_rank2_mahler (u₀ := 1) (by decide) hk hdegU hdegV hdegW hfeq hreg

/-!
================================================================================
PART C — ARBITRARY-RANK REDUCTION FROM `RAdicMahlerLifting : Prop` (ZERO AXIOMS)
================================================================================

This part introduces zero axioms. Instead, the analytic/algebraic lifting theorem proved in
`non_automaticity_proof.md` (§3, Theorem 1) and Becker's `k`-regular basis reduction
(`non_automaticity_proof.md` §2.2, Lemma 2.2) are stated as explicit `Prop` hypotheses
`RAdicMahlerLifting` and `KRegularBasisReduction`. From those two hypotheses, every algebraic
step of Bi-Place Value Equality and the full arbitrary-rank non-`k`-regularity and
non-`k`-automaticity corollaries (including `(a_n mod m)_{n ≥ 0}` for all `m ≥ q`) is
kernel-verified inside Lean 4.
-/

/-! ### C.1 `k`-Automatic and `k`-Regular Sequences, Shift/Pair Closure, and Mod-`m` Reduction -/

/-- Witness that `w : Nat → Int` is a `k`-automatic sequence (`k ≥ 2`) via its finite `k`-kernel:
a finite family `g : Fin R → Nat → Int` (`g 0 = w`, uniformly bounded) closed under the
decimation operators `n ↦ k · n + a` (`a < k`). -/
structure KAutomaticWitness (k : Nat) (w : Nat → Int) where
  R : Nat
  hR : 1 ≤ R
  g : Fin R → Nat → Int
  h0 : g ⟨0, hR⟩ = w
  δ : Fin R → Fin k → Fin R
  hrec : ∀ (i : Fin R) (a : Fin k) (n : Nat), g i (k * n + a.1) = g (δ i a) n
  bound : Nat
  hbound : ∀ i n, Int.natAbs (g i n) ≤ bound

/-- A sequence `w : Nat → Int` is `k`-automatic if it admits a finite `k`-kernel witness. -/
def IsKAutomaticSeq (k : Nat) (w : Nat → Int) : Prop :=
  Nonempty (KAutomaticWitness k w)

/-- Witness that `w : Nat → Int` is `k`-regular (`k ≥ 2`, Becker 1994): the first coordinate of a
polynomial-growth vector `g : Fin R → Nat → Int` solving a pole-free polynomial-matrix Mahler
system `g(z) = M(z) · g(z^k)` (`M_{i,j} ∈ ℤ[z]`). -/
structure KRegularWitness (k : Nat) (w : Nat → Int) where
  R : Nat
  hR : 1 ≤ R
  g : Fin R → Nat → Int
  h0 : g ⟨0, hR⟩ = w
  M : Fin R → Fin R → IntPoly
  hsys : ∀ (i : Fin R) (n : Nat),
    g i n = sumRange (fun j =>
      if hj : j < R then cauchyCoeff (polyCoeff (M i ⟨j, hj⟩)) (dilate k (g ⟨j, hj⟩)) n
      else 0) 0 R
  C : Nat
  degBound : Nat
  hgrowth : ∀ i n, Int.natAbs (g i n) ≤ C * (n + 1) ^ degBound

/-- A sequence `w : Nat → Int` is `k`-regular if it admits a polynomial-matrix Mahler witness. -/
def IsKRegularSeq (k : Nat) (w : Nat → Int) : Prop :=
  Nonempty (KRegularWitness k w)

/-- **Shift Closure of `k`-Automatic Sequences (`w ↦ (n ↦ w (n + 1))`):**
Doubling the state space to pairs `(i, shifted?)` closes any finite `k`-kernel under a 1-step shift. -/
def KAutomaticWitness.shift {k : Nat} (hk : 1 ≤ k) {w : Nat → Int}
    (W : KAutomaticWitness k w) : KAutomaticWitness k (fun n => w (n + 1)) where
  R := 2 * W.R
  hR := by have := W.hR; omega
  g := fun idx n =>
    if idx.1 % 2 = 0 then W.g ⟨idx.1 / 2, by omega⟩ (n + 1)
    else W.g ⟨idx.1 / 2, by omega⟩ n
  h0 := by
    funext n
    simp [W.h0]
  δ := fun idx a =>
    let i : Fin W.R := ⟨idx.1 / 2, by omega⟩
    if idx.1 % 2 = 0 then
      if ha : a.1 + 1 < k then
        ⟨2 * (W.δ i ⟨a.1 + 1, ha⟩).1 + 1, by have := (W.δ i ⟨a.1 + 1, ha⟩).2; omega⟩
      else
        ⟨2 * (W.δ i ⟨0, hk⟩).1, by have := (W.δ i ⟨0, hk⟩).2; omega⟩
    else
      ⟨2 * (W.δ i a).1 + 1, by have := (W.δ i a).2; omega⟩
  hrec := by
    intro idx a n
    dsimp only
    by_cases hpar : idx.1 % 2 = 0
    · simp only [hpar, ↓reduceIte]
      by_cases ha : a.1 + 1 < k
      · simp only [ha, ↓reduceDIte]
        have hmod : (2 * (W.δ ⟨idx.1 / 2, by omega⟩ ⟨a.1 + 1, ha⟩).1 + 1) % 2 = 1 := by omega
        have hdiv : (2 * (W.δ ⟨idx.1 / 2, by omega⟩ ⟨a.1 + 1, ha⟩).1 + 1) / 2 =
            (W.δ ⟨idx.1 / 2, by omega⟩ ⟨a.1 + 1, ha⟩).1 := by omega
        have hne : ¬ ((2 * (W.δ ⟨idx.1 / 2, by omega⟩ ⟨a.1 + 1, ha⟩).1 + 1) % 2 = 0) := by omega
        simp only [hne, ↓reduceIte]
        have hfin : (⟨(2 * (W.δ ⟨idx.1 / 2, by omega⟩ ⟨a.1 + 1, ha⟩).1 + 1) / 2, by omega⟩ : Fin W.R) =
            W.δ ⟨idx.1 / 2, by omega⟩ ⟨a.1 + 1, ha⟩ := Fin.ext hdiv
        rw [hfin, ← W.hrec ⟨idx.1 / 2, by omega⟩ ⟨a.1 + 1, ha⟩ n]
        congr 1
      · simp only [ha, ↓reduceDIte]
        have hmod : (2 * (W.δ ⟨idx.1 / 2, by omega⟩ ⟨0, hk⟩).1) % 2 = 0 := by omega
        have hdiv : (2 * (W.δ ⟨idx.1 / 2, by omega⟩ ⟨0, hk⟩).1) / 2 =
            (W.δ ⟨idx.1 / 2, by omega⟩ ⟨0, hk⟩).1 := by omega
        simp only [hmod, ↓reduceIte]
        have hfin : (⟨(2 * (W.δ ⟨idx.1 / 2, by omega⟩ ⟨0, hk⟩).1) / 2, by omega⟩ : Fin W.R) =
            W.δ ⟨idx.1 / 2, by omega⟩ ⟨0, hk⟩ := Fin.ext hdiv
        rw [hfin, ← W.hrec ⟨idx.1 / 2, by omega⟩ ⟨0, hk⟩ (n + 1)]
        congr 1
        dsimp only
        have ha_eq : a.1 + 1 = k := by have := a.2; omega
        rw [Nat.mul_add, Nat.mul_one]; omega
    · simp only [hpar, ↓reduceIte]
      have hne : ¬ ((2 * (W.δ ⟨idx.1 / 2, by omega⟩ a).1 + 1) % 2 = 0) := by omega
      have hdiv : (2 * (W.δ ⟨idx.1 / 2, by omega⟩ a).1 + 1) / 2 =
          (W.δ ⟨idx.1 / 2, by omega⟩ a).1 := by omega
      simp only [hne, ↓reduceIte]
      have hfin : (⟨(2 * (W.δ ⟨idx.1 / 2, by omega⟩ a).1 + 1) / 2, by omega⟩ : Fin W.R) =
          W.δ ⟨idx.1 / 2, by omega⟩ a := Fin.ext hdiv
      rw [hfin, ← W.hrec ⟨idx.1 / 2, by omega⟩ a n]
  bound := W.bound
  hbound := by
    intro idx n
    split <;> exact W.hbound _ _

/-- **Pair-Coding Closure of `k`-Automatic Sequences (`(w₁, w₂) ↦ (n ↦ Φ (w₁ n) (w₂ n))`):**
The product kernel of size `R₁ · R₂` computes any pointwise function `Φ` of two `k`-automatic
sequences. -/
def KAutomaticWitness.pairMap {k : Nat} {w₁ w₂ : Nat → Int}
    (W₁ : KAutomaticWitness k w₁) (W₂ : KAutomaticWitness k w₂)
    (Φ : Int → Int → Int) (BΦ : Nat)
    (hΦ : ∀ x y, Int.natAbs x ≤ W₁.bound → Int.natAbs y ≤ W₂.bound → Int.natAbs (Φ x y) ≤ BΦ) :
    KAutomaticWitness k (fun n => Φ (w₁ n) (w₂ n)) where
  R := W₁.R * W₂.R
  hR := Nat.mul_pos W₁.hR W₂.hR
  g := fun idx n =>
    let i₁ : Fin W₁.R := ⟨idx.1 / W₂.R, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.2 (Nat.mul_comm W₁.R W₂.R))⟩
    let i₂ : Fin W₂.R := ⟨idx.1 % W₂.R, Nat.mod_lt idx.1 W₂.hR⟩
    Φ (W₁.g i₁ n) (W₂.g i₂ n)
  h0 := by
    funext n
    dsimp only
    have h1 : (⟨0 / W₂.R, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (Nat.mul_pos W₁.hR W₂.hR) (Nat.mul_comm W₁.R W₂.R))⟩ : Fin W₁.R) =
        ⟨0, W₁.hR⟩ := Fin.ext (Nat.zero_div W₂.R)
    have h2 : (⟨0 % W₂.R, Nat.mod_lt 0 W₂.hR⟩ : Fin W₂.R) = ⟨0, W₂.hR⟩ := Fin.ext (Nat.zero_mod W₂.R)
    rw [h1, h2, W₁.h0, W₂.h0]
  δ := fun idx a =>
    let i₁ : Fin W₁.R := ⟨idx.1 / W₂.R, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.2 (Nat.mul_comm W₁.R W₂.R))⟩
    let i₂ : Fin W₂.R := ⟨idx.1 % W₂.R, Nat.mod_lt idx.1 W₂.hR⟩
    let j₁ := W₁.δ i₁ a
    let j₂ := W₂.δ i₂ a
    ⟨j₁.1 * W₂.R + j₂.1, by
      have h1 : (j₁.1 + 1) * W₂.R ≤ W₁.R * W₂.R := Nat.mul_le_mul_right W₂.R j₁.2
      rw [Nat.add_mul, Nat.one_mul] at h1
      have h2 := j₂.2
      omega⟩
  hrec := by
    intro idx a n
    dsimp only
    let i₁ : Fin W₁.R := ⟨idx.1 / W₂.R, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.2 (Nat.mul_comm W₁.R W₂.R))⟩
    let i₂ : Fin W₂.R := ⟨idx.1 % W₂.R, Nat.mod_lt idx.1 W₂.hR⟩
    have hdiv : ((W₁.δ i₁ a).1 * W₂.R + (W₂.δ i₂ a).1) / W₂.R = (W₁.δ i₁ a).1 := by
      rw [Nat.mul_comm (W₁.δ i₁ a).1 W₂.R, Nat.mul_add_div W₂.hR,
          Nat.div_eq_of_lt (W₂.δ i₂ a).2, Nat.add_zero]
    have hmod : ((W₁.δ i₁ a).1 * W₂.R + (W₂.δ i₂ a).1) % W₂.R = (W₂.δ i₂ a).1 := by
      rw [Nat.mul_comm (W₁.δ i₁ a).1 W₂.R, Nat.mul_add_mod, Nat.mod_eq_of_lt (W₂.δ i₂ a).2]
    congr 1
    · rw [W₁.hrec i₁ a n]; congr 1; exact Fin.ext hdiv.symm
    · rw [W₂.hrec i₂ a n]; congr 1; exact Fin.ext hmod.symm
  bound := BΦ
  hbound := by
    intro idx n
    exact hΦ _ _ (W₁.hbound _ _) (W₂.hbound _ _)

/-- Helper: `sumRange` of a single-point indicator over `[0 .. R)`. -/
private theorem sumRange_indicator {R j₀ : Nat} (hj₀ : j₀ < R) (val : Int) :
    sumRange (fun j => if j = j₀ then val else 0) 0 R = val := by
  induction R with
  | zero => omega
  | succ R ih =>
    have hs : sumRange (fun j => if j = j₀ then val else 0) 0 (R + 1) =
        sumRange (fun j => if j = j₀ then val else 0) 0 R + (if R = j₀ then val else 0) := by
      simp only [sumRange_succ_local, Nat.zero_add]
    rw [hs]
    by_cases heq : R = j₀
    · subst heq
      have hzero : sumRange (fun j => if j = R then val else 0) 0 R =
          sumRange (fun _ => (0 : Int)) 0 R := by
        apply sumRange_congr_local
        intro i hi
        simp only [Nat.zero_add, show i ≠ R by omega, ↓reduceIte]
      rw [hzero, sumRange_zero_fn_local]; simp
    · simp only [heq, ↓reduceIte, Int.add_zero]
      exact ih (by omega)

/-- **Every `k`-Automatic Sequence Is `k`-Regular (Becker 1994):**
Constructs the explicit polynomial transition matrix `M_{i, j}(z) = ∑_{a : δ(i, a) = j} z^a ∈ ℤ[z]`
and verifies `g(z) = M(z) · g(z^k)` in `ℤ[[z]]`. -/
def KAutomaticWitness.toKRegular {k : Nat} (hk : 2 ≤ k) {w : Nat → Int}
    (W : KAutomaticWitness k w) : KRegularWitness k w where
  R := W.R
  hR := W.hR
  g := W.g
  h0 := W.h0
  M := fun i j => List.ofFn (fun (a : Fin k) => if W.δ i a = j then (1 : Int) else 0)
  hsys := by
    intro i n
    have hk_pos : 0 < k := by omega
    let a₀ : Fin k := ⟨n % k, Nat.mod_lt n hk_pos⟩
    let j₀ : Fin W.R := W.δ i a₀
    -- Show each j-th term equals `if j = j₀.1 then W.g j₀ (n / k) else 0`.
    have hterm : ∀ j, j < W.R →
        (if hj : j < W.R then
          cauchyCoeff (polyCoeff (List.ofFn (fun (a : Fin k) =>
            if W.δ i a = ⟨j, hj⟩ then (1 : Int) else 0))) (dilate k (W.g ⟨j, hj⟩)) n
         else 0) = if j = j₀.1 then W.g j₀ (n / k) else 0 := by
      intro j hj
      simp only [hj, ↓reduceDIte]
      unfold cauchyCoeff
      have ha₀_lt : a₀.1 < n + 1 := by
        have hle : n % k ≤ n := Nat.mod_le n k
        dsimp only [a₀]; omega
      have hcongr : sumRange (fun a =>
          polyCoeff (List.ofFn (fun (b : Fin k) => if W.δ i b = ⟨j, hj⟩ then (1 : Int) else 0)) a *
            dilate k (W.g ⟨j, hj⟩) (n - a)) 0 (n + 1) =
          sumRange (fun a => if a = a₀.1 then
            (if j = j₀.1 then W.g j₀ (n / k) else 0) else 0) 0 (n + 1) := by
        apply sumRange_congr_local
        intro a ha
        simp only [Nat.zero_add]
        by_cases ha0 : a = a₀.1
        · subst ha0
          simp only [↓reduceIte]
          have hcoeff : polyCoeff (List.ofFn (fun (b : Fin k) =>
              if W.δ i b = ⟨j, hj⟩ then (1 : Int) else 0)) a₀.1 =
              if W.δ i a₀ = ⟨j, hj⟩ then 1 else 0 := by
            unfold polyCoeff
            rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
            simp [a₀.2]
          have hdil : dilate k (W.g ⟨j, hj⟩) (n - a₀.1) = W.g ⟨j, hj⟩ (n / k) := by
            have hsub : n - a₀.1 = k * (n / k) := by
              have hdiv := Nat.div_add_mod n k
              dsimp only [a₀]; omega
            unfold dilate
            rw [hsub, Nat.mul_mod_right, Nat.mul_div_right _ hk_pos]
            simp
          rw [hcoeff, hdil]
          by_cases hjeq : j = j₀.1
          · have hfin : (⟨j, hj⟩ : Fin W.R) = j₀ := Fin.ext hjeq
            rw [hfin]
            simp [j₀, hjeq]
          · have hfin : W.δ i a₀ ≠ ⟨j, hj⟩ := fun heq => hjeq (congrArg Fin.val heq).symm
            simp [hfin, hjeq]
        · simp only [ha0, ↓reduceIte]
          by_cases hak : a < k
          · -- a < k and a ≠ n % k, so (n - a) % k ≠ 0, hence dilate = 0!
            have hmod_ne : (n - a) % k ≠ 0 := by
              intro h0
              have hdiv1 := Nat.div_add_mod n k
              have hdiv2 := Nat.div_add_mod (n - a) k
              rw [h0, Nat.add_zero] at hdiv2
              have hna : a ≤ n := by omega
              have hEq : k * (n / k) + n % k = k * ((n - a) / k) + a := by omega
              have hmod_eq : (k * (n / k) + n % k) % k = (k * ((n - a) / k) + a) % k :=
                congrArg (· % k) hEq
              rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt n hk_pos),
                  Nat.mod_eq_of_lt hak] at hmod_eq
              exact ha0 hmod_eq.symm
            simp [dilate, hmod_ne]
          · -- a ≥ k: polyCoeff vanishes!
            have hge : (List.ofFn (fun (b : Fin k) =>
                if W.δ i b = ⟨j, hj⟩ then (1 : Int) else 0)).length ≤ a := by
              simp; omega
            rw [polyCoeff_eq_zero_of_ge _ hge, Int.zero_mul]
      rw [hcongr, sumRange_indicator ha₀_lt]
    have hsum : sumRange (fun j =>
        if hj : j < W.R then
          cauchyCoeff (polyCoeff (List.ofFn (fun (a : Fin k) =>
            if W.δ i a = ⟨j, hj⟩ then (1 : Int) else 0))) (dilate k (W.g ⟨j, hj⟩)) n
        else 0) 0 W.R =
        sumRange (fun j => if j = j₀.1 then W.g j₀ (n / k) else 0) 0 W.R := by
      apply sumRange_congr_local
      intro j hj
      simp only [Nat.zero_add]
      exact hterm j hj
    rw [hsum, sumRange_indicator j₀.2]
    dsimp only [j₀]
    rw [← W.hrec i a₀ (n / k)]
    congr 1
    exact (Nat.div_add_mod n k).symm
  C := W.bound
  degBound := 0
  hgrowth := by
    intro i n
    simp [W.hbound]

/-- If `(floorOrbit p q a₀ n % m)` is `k`-automatic (`m ≥ q ≥ 1`, `k ≥ 1`), then the remainder
word `(floorRem p q a₀ n)` is also `k`-automatic. -/
theorem isKAutomatic_floorRem_of_mod {p q a₀ m k : Nat} (hq : 1 ≤ q) (hm : q ≤ m) (hk : 1 ≤ k)
    (hauto : IsKAutomaticSeq k (fun n => ((floorOrbit p q a₀ n % m : Nat) : Int))) :
    IsKAutomaticSeq k (fun n => (floorRem p q a₀ n : Int)) := by
  rcases hauto with ⟨W⟩
  let Wshift := W.shift hk
  let Φ : Int → Int → Int := fun x y => ((p : Int) * x - (q : Int) * y) % (m : Int)
  have hΦ : ∀ x y, Int.natAbs x ≤ W.bound → Int.natAbs y ≤ Wshift.bound →
      Int.natAbs (Φ x y) ≤ m := by
    intro x y _ _
    dsimp only [Φ]
    have hnn : 0 ≤ ((p : Int) * x - (q : Int) * y) % (m : Int) := Int.emod_nonneg _ (by omega)
    have hlt : ((p : Int) * x - (q : Int) * y) % (m : Int) < (m : Int) :=
      Int.emod_lt_of_pos _ (by omega)
    omega
  let Wrem := W.pairMap Wshift Φ m hΦ
  have hfun : (fun n => Φ ((floorOrbit p q a₀ n % m : Nat) : Int)
      ((floorOrbit p q a₀ (n + 1) % m : Nat) : Int)) =
      (fun n => (floorRem p q a₀ n : Int)) := by
    funext n
    exact (floorRem_eq_mod_recovery hq hm).symm
  rw [hfun] at Wrem
  exact ⟨Wrem⟩

/-- If `(ceilOrbit p q u₀ n % m)` is `k`-automatic (`m ≥ q ≥ 1`, `k ≥ 1`), then the remainder
word `(ceilRem p q u₀ n)` is also `k`-automatic. -/
theorem isKAutomatic_ceilRem_of_mod {p q u₀ m k : Nat} (hq : 1 ≤ q) (hm : q ≤ m) (hk : 1 ≤ k)
    (hauto : IsKAutomaticSeq k (fun n => ((ceilOrbit p q u₀ n % m : Nat) : Int))) :
    IsKAutomaticSeq k (fun n => (ceilRem p q u₀ n : Int)) := by
  rcases hauto with ⟨W⟩
  let Wshift := W.shift hk
  let Φ : Int → Int → Int := fun x y => ((q : Int) * y - (p : Int) * x) % (m : Int)
  have hΦ : ∀ x y, Int.natAbs x ≤ W.bound → Int.natAbs y ≤ Wshift.bound →
      Int.natAbs (Φ x y) ≤ m := by
    intro x y _ _
    dsimp only [Φ]
    have hnn : 0 ≤ ((q : Int) * y - (p : Int) * x) % (m : Int) := Int.emod_nonneg _ (by omega)
    have hlt : ((q : Int) * y - (p : Int) * x) % (m : Int) < (m : Int) :=
      Int.emod_lt_of_pos _ (by omega)
    omega
  let Wrem := W.pairMap Wshift Φ m hΦ
  have hfun : (fun n => Φ ((ceilOrbit p q u₀ n % m : Nat) : Int)
      ((ceilOrbit p q u₀ (n + 1) % m : Nat) : Int)) =
      (fun n => (ceilRem p q u₀ n : Int)) := by
    funext n
    exact (ceilRem_eq_mod_recovery hq hm).symm
  rw [hfun] at Wrem
  exact ⟨Wrem⟩

/-! ### C.2 `RAdicMahlerLifting : Prop`, Bi-Place Value Equality, and Full Arbitrary-Rank Reduction -/

/-- The unit formal power series `(1, 0, 0, ...)`. -/
def oneSeries (n : Nat) : Int :=
  if n = 0 then 1 else 0

/-- A reduced, invertible, `ℚ(z)`-linearly independent `M_k`-Mahler system `h(z) = B(z) h(z^k)`
with `h_0(z) = 1`, polynomial growth, and cleared rational matrix `B(z) = N_B(z) / Q_B(z)`
(with adjugate `adjB` and determinant `detB` certifying `B(z) ∈ GL_t(ℚ(z))`). -/
structure ReducedMahlerSystem (k : Nat) where
  t : Nat
  ht : 1 ≤ t
  h : Fin t → Nat → Int
  h_const : h ⟨0, ht⟩ = oneSeries
  C : Nat
  degBound : Nat
  hgrowth : ∀ i n, Int.natAbs (h i n) ≤ C * (n + 1) ^ degBound
  hindep : ∀ (P : Fin t → IntPoly),
    (∀ n, sumRange (fun i => if hi : i < t then cauchyCoeff (polyCoeff (P ⟨i, hi⟩)) (h ⟨i, hi⟩) n else 0) 0 t = 0) →
    ∀ (i : Fin t) (n : Nat), polyCoeff (P i) n = 0
  Δ : Nat
  Q_B : IntPoly
  N_B : Fin t → Fin t → IntPoly
  adjB : Fin t → Fin t → IntPoly
  detB : IntPoly
  hdegQ : ∀ i, Δ < i → polyCoeff Q_B i = 0
  hdegN : ∀ i j m, Δ < m → polyCoeff (N_B i j) m = 0
  hdegDet : ∀ i, Δ < i → polyCoeff detB i = 0
  hfeq : ∀ (i : Fin t) (n : Nat),
    cauchyCoeff (polyCoeff Q_B) (h i) n =
      sumRange (fun j => if hj : j < t then cauchyCoeff (polyCoeff (N_B i ⟨j, hj⟩)) (dilate k (h ⟨j, hj⟩)) n else 0) 0 t
  hinv : ∀ (i j : Fin t) (n : Nat),
    sumRange (fun l => if hl : l < t then
      cauchyCoeff (polyCoeff (N_B i ⟨l, hl⟩)) (polyCoeff (adjB ⟨l, hl⟩ j)) n else 0) 0 t =
    if i = j then polyCoeff detB n else 0

/-- Regularity of a `ReducedMahlerSystem` at `β = (q / p)^{k^s}`: neither `Q_B` nor `detB`
vanishes at any iterate `β^{k^n}` (`n ≥ 0`). -/
def ReducedMahlerSystem.IsRegularAt {k : Nat} (S : ReducedMahlerSystem k) (q p s : Nat) : Prop :=
  ∀ n : Nat,
    polyEvalScaled S.Q_B (q ^ (k ^ (s + n))) (p ^ (k ^ (s + n))) S.Δ ≠ 0 ∧
    polyEvalScaled S.detB (q ^ (k ^ (s + n))) (p ^ (k ^ (s + n))) S.Δ ≠ 0

/-- **Theorem 1 (`RAdicMahlerLifting`, proved in `non_automaticity_proof.md` §3):**
For any coprime `1 < q < p`, any divisor `r ≥ 2` of `q`, any base `k ≥ 2`, and any
`ReducedMahlerSystem k` `S` regular at `β = (q / p)^{k^s}`, the `r`-adic values
`h_{0, r}(β), ..., h_{t-1, r}(β)` have no nontrivial `ℤ`-linear relation in `ℚ_r`.
Stated strictly as an explicit `Prop` hypothesis. -/
def RAdicMahlerLifting : Prop :=
  ∀ (r q p k s : Nat) (S : ReducedMahlerSystem k),
    2 ≤ r → 1 ≤ q → q < p → Nat.Coprime p q → r ∣ q → 2 ≤ k →
    S.IsRegularAt q p s →
    ∀ (lam : Fin S.t → Int),
      HasRAdicValue (r ^ (k ^ s)) (q ^ (k ^ s)) (p ^ (k ^ s))
        (fun n => sumRange (fun i => if hi : i < S.t then lam ⟨i, hi⟩ * S.h ⟨i, hi⟩ n else 0) 0 S.t)
        0 1 →
      ∀ i : Fin S.t, lam i = 0

/-- A common bi-place rational link `D · W_v(q / p) = ∑_i μ_i h_{i, v}((q / p)^{k^s})` (`v ∈ {r, ∞}`)
connecting a sequence `w` to a `ReducedMahlerSystem k` regular at `(q / p)^{k^s}`. -/
structure RegularizedMahlerLink (r q p k : Nat) (w : Nat → Int) where
  S : ReducedMahlerSystem k
  s : Nat
  hreg : S.IsRegularAt q p s
  D : Nat
  hD : 1 ≤ D
  μ : Fin S.t → Int
  hradic_link : ∀ (num : Int) (den : Nat),
    HasRAdicValue r q p w num den →
    HasRAdicValue (r ^ (k ^ s)) (q ^ (k ^ s)) (p ^ (k ^ s))
      (fun n => sumRange (fun i => if hi : i < S.t then μ ⟨i, hi⟩ * S.h ⟨i, hi⟩ n else 0) 0 S.t)
      ((D : Int) * num) den
  harch_link : ∀ (a : Int) (b : Nat),
    HasArchimedeanValue (q ^ (k ^ s)) (p ^ (k ^ s))
      (fun n => sumRange (fun i => if hi : i < S.t then μ ⟨i, hi⟩ * S.h ⟨i, hi⟩ n else 0) 0 S.t)
      a b →
    HasArchimedeanValue q p w a (D * b)

/-- **Lemma 2.2 (`KRegularBasisReduction`, proved in `non_automaticity_proof.md` §2.2):**
Every `k`-regular sequence (`k ≥ 2`) admits a `RegularizedMahlerLink` at every `q / p`
(`1 < q < p`, `gcd(p, q) = 1`, `r ∣ q`, `2 ≤ r`), obtained by extracting a `ℚ(z)`-basis of the
`k`-kernel and bypassing any singularities at `q / p` via the pole-free polynomial matrix `M_s(q/p)`.
Stated strictly as an explicit `Prop` hypothesis. -/
def KRegularBasisReduction : Prop :=
  ∀ (r q p k : Nat) (w : Nat → Int),
    2 ≤ r → 1 ≤ q → q < p → Nat.Coprime p q → r ∣ q → 2 ≤ k →
    IsKRegularSeq k w → Nonempty (RegularizedMahlerLink r q p k w)

/-- **Theorem 2 — Kernel-Verified Bi-Place Value Equality (from `RAdicMahlerLifting`):**
If `w` admits a regularized Mahler link at `q / p` and `W_r(q / p) = num / den` in `ℚ_r`, then
`RAdicMahlerLifting` forces `W_∞(q / p) = num / den` in `ℝ`. -/
theorem biplace_value_equality_of_lifting
    (hLift : RAdicMahlerLifting)
    {r q p k : Nat} {w : Nat → Int} {num : Int} {den : Nat}
    (hr : 2 ≤ r) (hq : 1 ≤ q) (hqp : q < p) (hcop : Nat.Coprime p q) (hrq : r ∣ q) (hk : 2 ≤ k)
    (L : RegularizedMahlerLink r q p k w)
    (hradic : HasRAdicValue r q p w num den) :
    HasArchimedeanValue q p w num den := by
  have hden1 : 1 ≤ den := hradic.1
  have hS_radic := L.hradic_link num den hradic
  -- Form the integer relation vector λ: λ_0 = den * μ_0 - D * num, λ_i = den * μ_i (i ≥ 1).
  let lam : Fin L.S.t → Int := fun i =>
    if i.1 = 0 then (den : Int) * L.μ i - (L.D : Int) * num
    else (den : Int) * L.μ i
  let Hμ : Nat → Int := fun n =>
    sumRange (fun i => if hi : i < L.S.t then L.μ ⟨i, hi⟩ * L.S.h ⟨i, hi⟩ n else 0) 0 L.S.t
  let Hlam : Nat → Int := fun n =>
    sumRange (fun i => if hi : i < L.S.t then lam ⟨i, hi⟩ * L.S.h ⟨i, hi⟩ n else 0) 0 L.S.t
  -- Identity: Hlam n = den * Hμ n - D * num * oneSeries n.
  have hHlam_eq : ∀ n, Hlam n = (den : Int) * Hμ n - (L.D : Int) * num * oneSeries n := by
    intro n
    dsimp only [Hlam, Hμ]
    have hsplit_lam := sumRange_extract
      (fun i => if hi : i < L.S.t then lam ⟨i, hi⟩ * L.S.h ⟨i, hi⟩ n else 0) L.S.ht
    have hsplit_mu := sumRange_extract
      (fun i => if hi : i < L.S.t then L.μ ⟨i, hi⟩ * L.S.h ⟨i, hi⟩ n else 0) L.S.ht
    rw [hsplit_lam, hsplit_mu]
    have ht0 : 0 < L.S.t := L.S.ht
    simp only [ht0, ↓reduceDIte, L.S.h_const]
    have hlam0 : lam ⟨0, L.S.ht⟩ = (den : Int) * L.μ ⟨0, L.S.ht⟩ - (L.D : Int) * num := by
      dsimp only [lam]; simp
    have htail : sumRange (fun j =>
        if hi : skipIdx 0 j < L.S.t then lam ⟨skipIdx 0 j, hi⟩ * L.S.h ⟨skipIdx 0 j, hi⟩ n else 0) 0 (L.S.t - 1) =
        (den : Int) * sumRange (fun j =>
          if hi : skipIdx 0 j < L.S.t then L.μ ⟨skipIdx 0 j, hi⟩ * L.S.h ⟨skipIdx 0 j, hi⟩ n else 0) 0 (L.S.t - 1) := by
      rw [← sumRange_const_mul_local]
      apply sumRange_congr_local
      intro j _
      simp only [Nat.zero_add]
      by_cases hi : skipIdx 0 j < L.S.t
      · simp only [hi, ↓reduceDIte]
        have hne : skipIdx 0 j ≠ 0 := by unfold skipIdx; simp
        dsimp only [lam]
        simp only [hne, ↓reduceIte]
        ac_rfl
      · simp [hi]
    rw [hlam0, htail, Int.mul_add, Int.sub_mul]
    have h0 : (den : Int) * L.μ ⟨0, L.S.ht⟩ * oneSeries n =
        (den : Int) * (L.μ ⟨0, L.S.ht⟩ * oneSeries n) := by ac_rfl
    omega
  -- Verify Hlam vanishes r-adically at β = (q / p)^{k^s}.
  have hlam_radic : HasRAdicValue (r ^ (k ^ L.s)) (q ^ (k ^ L.s)) (p ^ (k ^ L.s)) Hlam 0 1 := by
    refine ⟨Nat.le_refl 1, fun N hN => ?_⟩
    rcases N with _ | M
    · omega
    · simp only [Nat.add_sub_cancel, Int.natCast_one, Int.one_mul, Int.zero_mul, Int.sub_zero]
      have hfun : Hlam = fun n => (den : Int) * Hμ n + (-((L.D : Int) * num)) * oneSeries n := by
        funext n; rw [hHlam_eq n, Int.neg_mul]; omega
      rw [hfun, scaledPartialSum_add, scaledPartialSum_const_mul, scaledPartialSum_const_mul]
      have hone : scaledPartialSum oneSeries (q ^ (k ^ L.s)) (p ^ (k ^ L.s)) (M + 1) =
          ((p ^ (k ^ L.s) : Nat) : Int) ^ M := scaledPartialSum_oneSeries ..
      rw [hone, Int.neg_mul]
      have hsub := hS_radic.2 (M + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hsub
      have heq : (den : Int) * scaledPartialSum Hμ (q ^ (k ^ L.s)) (p ^ (k ^ L.s)) (M + 1) +
          -(((L.D : Int) * num) * ((p ^ (k ^ L.s) : Nat) : Int) ^ M) =
          (den : Int) * scaledPartialSum Hμ (q ^ (k ^ L.s)) (p ^ (k ^ L.s)) (M + 1) -
          ((L.D : Int) * num) * ((p ^ (k ^ L.s) : Nat) : Int) ^ M := by omega
      rw [heq]
      exact hsub
  -- Invoke RAdicMahlerLifting to conclude λ = 0!
  have hlam_zero : ∀ i : Fin L.S.t, lam i = 0 :=
    hLift r q p k L.s L.S hr hq hqp hcop hrq hk L.hreg lam hlam_radic
  have hmu0_eq : (den : Int) * L.μ ⟨0, L.S.ht⟩ = (L.D : Int) * num := by
    have h0 := hlam_zero ⟨0, L.S.ht⟩
    dsimp only [lam] at h0; simp only [↓reduceIte] at h0; omega
  have hmu_tail : ∀ i : Fin L.S.t, i.1 ≠ 0 → L.μ i = 0 := by
    intro i hi
    have h0 := hlam_zero i
    dsimp only [lam] at h0
    simp only [hi, ↓reduceIte] at h0
    exact (Int.mul_eq_zero.mp h0).resolve_left (by omega : (den : Int) ≠ 0)
  -- Therefore Hμ = μ_0 · oneSeries identically, so Hμ_∞(β) = μ_0 / 1.
  have hHμ_const : ∀ n, Hμ n = L.μ ⟨0, L.S.ht⟩ * oneSeries n := by
    intro n
    dsimp only [Hμ]
    rw [sumRange_extract _ L.S.ht]
    have ht0 : 0 < L.S.t := L.S.ht
    simp only [ht0, ↓reduceDIte, L.S.h_const]
    have htail0 : sumRange (fun j =>
        if hi : skipIdx 0 j < L.S.t then L.μ ⟨skipIdx 0 j, hi⟩ * L.S.h ⟨skipIdx 0 j, hi⟩ n else 0)
        0 (L.S.t - 1) = 0 := by
      have hz : sumRange (fun j =>
          if hi : skipIdx 0 j < L.S.t then L.μ ⟨skipIdx 0 j, hi⟩ * L.S.h ⟨skipIdx 0 j, hi⟩ n else 0)
          0 (L.S.t - 1) = sumRange (fun _ => (0 : Int)) 0 (L.S.t - 1) := by
        apply sumRange_congr_local
        intro j _
        simp only [Nat.zero_add]
        by_cases hi : skipIdx 0 j < L.S.t
        · simp only [hi, ↓reduceDIte]
          have hne : skipIdx 0 j ≠ 0 := by unfold skipIdx; simp
          rw [hmu_tail ⟨skipIdx 0 j, hi⟩ hne, Int.zero_mul]
        · simp [hi]
      rw [hz, sumRange_zero_fn_local]
    rw [htail0, Int.add_zero]
  have hHμ_arch : HasArchimedeanValue (q ^ (k ^ L.s)) (p ^ (k ^ L.s)) Hμ (L.μ ⟨0, L.S.ht⟩) 1 := by
    refine ⟨Nat.le_refl 1, fun M _ => ⟨1, fun N hN => ?_⟩⟩
    rcases N with _ | N'
    · omega
    · simp only [Nat.add_sub_cancel, Int.natCast_one, Int.one_mul]
      have hfun : Hμ = fun n => L.μ ⟨0, L.S.ht⟩ * oneSeries n := funext hHμ_const
      have hone : scaledPartialSum oneSeries (q ^ (k ^ L.s)) (p ^ (k ^ L.s)) (N' + 1) =
          ((p ^ (k ^ L.s) : Nat) : Int) ^ N' := scaledPartialSum_oneSeries ..
      rw [hfun, scaledPartialSum_const_mul, hone]
      simp only [Int.sub_self, Int.natAbs_zero, Int.natCast_zero, Int.mul_zero]
      exact_mod_cast Nat.pow_pos (Nat.pow_pos (a := p) (n := k ^ L.s) (by omega))
  -- Transfer via the Archimedean link to W_∞(q/p) = μ_0 / D = num / den.
  have hW_arch_D := L.harch_link (L.μ ⟨0, L.S.ht⟩) 1 hHμ_arch
  rw [Nat.mul_one] at hW_arch_D
  refine ⟨hden1, fun M hM => ?_⟩
  rcases hW_arch_D.2 (M * den) (Nat.mul_pos hM hden1) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  have hbound := hN₀ N hN
  have hscale : (L.D : Int) * ((den : Int) * scaledPartialSum w q p N - num * (p : Int) ^ (N - 1)) =
      (den : Int) * ((L.D : Int) * scaledPartialSum w q p N - L.μ ⟨0, L.S.ht⟩ * (p : Int) ^ (N - 1)) := by
    rw [Int.mul_sub, Int.mul_sub]
    have h1 : (L.D : Int) * ((den : Int) * scaledPartialSum w q p N) =
        (den : Int) * ((L.D : Int) * scaledPartialSum w q p N) := by ac_rfl
    have h2 : (L.D : Int) * (num * (p : Int) ^ (N - 1)) =
        (den : Int) * (L.μ ⟨0, L.S.ht⟩ * (p : Int) ^ (N - 1)) := by
      calc (L.D : Int) * (num * (p : Int) ^ (N - 1))
          = ((L.D : Int) * num) * (p : Int) ^ (N - 1) := by ac_rfl
        _ = ((den : Int) * L.μ ⟨0, L.S.ht⟩) * (p : Int) ^ (N - 1) := by rw [← hmu0_eq]
        _ = (den : Int) * (L.μ ⟨0, L.S.ht⟩ * (p : Int) ^ (N - 1)) := by ac_rfl
    omega
  have habs_eq := congrArg Int.natAbs hscale
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at habs_eq
  have hle_abs : Int.natAbs ((den : Int) * scaledPartialSum w q p N - num * (p : Int) ^ (N - 1)) ≤
      den * Int.natAbs ((L.D : Int) * scaledPartialSum w q p N - L.μ ⟨0, L.S.ht⟩ * (p : Int) ^ (N - 1)) := by
    calc Int.natAbs ((den : Int) * scaledPartialSum w q p N - num * (p : Int) ^ (N - 1))
        = 1 * Int.natAbs ((den : Int) * scaledPartialSum w q p N - num * (p : Int) ^ (N - 1)) :=
          (Nat.one_mul _).symm
      _ ≤ L.D * Int.natAbs ((den : Int) * scaledPartialSum w q p N - num * (p : Int) ^ (N - 1)) :=
          Nat.mul_le_mul_right _ L.hD
      _ = den * Int.natAbs ((L.D : Int) * scaledPartialSum w q p N - L.μ ⟨0, L.S.ht⟩ * (p : Int) ^ (N - 1)) :=
          habs_eq
  have hle_mul : (M : Int) * (Int.natAbs ((den : Int) * scaledPartialSum w q p N - num * (p : Int) ^ (N - 1)) : Int) ≤
      ((M * den : Nat) : Int) *
        (Int.natAbs ((L.D : Int) * scaledPartialSum w q p N - L.μ ⟨0, L.S.ht⟩ * (p : Int) ^ (N - 1)) : Int) := by
    have hnat : M * Int.natAbs ((den : Int) * scaledPartialSum w q p N - num * (p : Int) ^ (N - 1)) ≤
        (M * den) * Int.natAbs ((L.D : Int) * scaledPartialSum w q p N - L.μ ⟨0, L.S.ht⟩ * (p : Int) ^ (N - 1)) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left M hle_abs
    exact_mod_cast hnat
  omega

/-- **Corollary 3(1) — Full Arbitrary-Rank Non-`k`-Regularity of All Ceiling Remainder Words:**
For every coprime `1 < q < p`, divisor `r ≥ 2` of `q`, seed `u₀ ≥ 1`, and base `k ≥ 2`,
`RAdicMahlerLifting` and `KRegularBasisReduction` imply `(ceilRem p q u₀)` is not `k`-regular. -/
theorem ceiling_orbit_not_k_regular_of_lifting
    (hLift : RAdicMahlerLifting) (hRed : KRegularBasisReduction)
    {r p q u₀ k : Nat}
    (hr : 2 ≤ r) (hq : 1 ≤ q) (hqp : q < p) (hcop : Nat.Coprime p q) (hrq : r ∣ q)
    (hu₀ : 1 ≤ u₀) (hk : 2 ≤ k) :
    ¬ IsKRegularSeq k (fun n => (ceilRem p q u₀ n : Int)) := by
  intro hreg
  rcases hRed r q p k _ hr hq hqp hcop hrq hk hreg with ⟨L⟩
  have hradic : HasRAdicValue r q p (fun n => (ceilRem p q u₀ n : Int)) (-((p * u₀ : Nat) : Int)) 1 := by
    refine ⟨Nat.le_refl 1, fun N hN => ?_⟩
    have h := ceil_radic_congruence hq hrq hN (p := p) (u₀ := u₀)
    have hrew : ((1 : Nat) : Int) * scaledPartialSum (fun n => (ceilRem p q u₀ n : Int)) q p N -
        (-((p * u₀ : Nat) : Int)) * (p : Int) ^ (N - 1) =
        scaledPartialSum (fun n => (ceilRem p q u₀ n : Int)) q p N +
        ((p * u₀ : Nat) : Int) * (p : Int) ^ (N - 1) := by
      rw [Int.natCast_one, Int.one_mul, Int.neg_mul]; omega
    rw [hrew]; exact h
  have hgap : HasArchimedeanValueGap q p (fun n => (ceilRem p q u₀ n : Int)) (-((p * u₀ : Nat) : Int)) 1 := by
    refine ⟨Nat.le_refl 1, p * u₀, Nat.mul_pos (by omega) hu₀, 1, fun N hN => ?_⟩
    have hsep := ceil_archimedean_separation (p := p) (q := q) hu₀ hN
    have hrew : ((1 : Nat) : Int) * scaledPartialSum (fun n => (ceilRem p q u₀ n : Int)) q p N -
        (-((p * u₀ : Nat) : Int)) * (p : Int) ^ (N - 1) =
        scaledPartialSum (fun n => (ceilRem p q u₀ n : Int)) q p N -
        (-((p * u₀ : Nat) : Int)) * (p : Int) ^ (N - 1) := by
      rw [Int.natCast_one, Int.one_mul]
    rw [hrew]
    have hp_pos : (0 : Int) ≤ ((p * u₀ : Nat) : Int) * (p : Int) ^ (N - 1) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (Int.natCast_nonneg _))
    omega
  have hval := biplace_value_equality_of_lifting hLift hr hq hqp hcop hrq hk L hradic
  exact archimedeanValue_not_gap (by omega) hval hgap

/-- **Corollary 3(2) — Full Arbitrary-Rank Non-`k`-Regularity of All Non-Constant Floor Remainder Words:**
For every coprime `1 < q < p`, divisor `r ≥ 2` of `q`, seed `(p - q) a₀ > q - 1`, and base `k ≥ 2`,
`RAdicMahlerLifting` and `KRegularBasisReduction` imply `(floorRem p q a₀)` is not `k`-regular. -/
theorem floor_orbit_not_k_regular_of_lifting
    (hLift : RAdicMahlerLifting) (hRed : KRegularBasisReduction)
    {r p q a₀ k : Nat}
    (hr : 2 ≤ r) (hq : 1 ≤ q) (hqp : q < p) (hcop : Nat.Coprime p q) (hrq : r ∣ q)
    (hgt : q - 1 < (p - q) * a₀) (hk : 2 ≤ k) :
    ¬ IsKRegularSeq k (fun n => (floorRem p q a₀ n : Int)) := by
  intro hreg
  rcases hRed r q p k _ hr hq hqp hcop hrq hk hreg with ⟨L⟩
  have hradic : HasRAdicValue r q p (fun n => (floorRem p q a₀ n : Int))
      (((p - q) * (p * a₀) : Nat) : Int) (p - q) := by
    refine ⟨by omega, fun N hN => ?_⟩
    rcases floor_radic_congruence hrq hN (p := p) (a₀ := a₀) with ⟨c, hc⟩
    refine ⟨((p - q : Nat) : Int) * c, ?_⟩
    have heq : ((p - q : Nat) : Int) * scaledPartialSum (fun n => (floorRem p q a₀ n : Int)) q p N -
        (((p - q) * (p * a₀) : Nat) : Int) * (p : Int) ^ (N - 1) =
        ((p - q : Nat) : Int) * (scaledPartialSum (fun n => (floorRem p q a₀ n : Int)) q p N -
          ((p * a₀ : Nat) : Int) * (p : Int) ^ (N - 1)) := by
      have hcast : (((p - q) * (p * a₀) : Nat) : Int) = ((p - q : Nat) : Int) * ((p * a₀ : Nat) : Int) := by
        exact_mod_cast rfl
      rw [hcast, Int.mul_sub, Int.mul_assoc]
    rw [heq, hc]; ac_rfl
  have hgap : HasArchimedeanValueGap q p (fun n => (floorRem p q a₀ n : Int))
      (((p - q) * (p * a₀) : Nat) : Int) (p - q) := by
    refine ⟨by omega, p * ((p - q) * a₀ - (q - 1)), Nat.mul_pos (by omega) (by omega), 1, fun N hN => ?_⟩
    have hsep := floor_archimedean_separation hq hqp hgt hN
    have heq : ((p - q : Nat) : Int) *
        (((p * a₀ : Nat) : Int) * (p : Int) ^ (N - 1) -
          scaledPartialSum (fun n => (floorRem p q a₀ n : Int)) q p N) =
        -(((p - q : Nat) : Int) * scaledPartialSum (fun n => (floorRem p q a₀ n : Int)) q p N -
          (((p - q) * (p * a₀) : Nat) : Int) * (p : Int) ^ (N - 1)) := by
      have hcast : (((p - q) * (p * a₀) : Nat) : Int) = ((p - q : Nat) : Int) * ((p * a₀ : Nat) : Int) := by
        exact_mod_cast rfl
      rw [hcast, Int.mul_sub, Int.mul_assoc]; omega
    rw [heq] at hsep
    omega
  have hval := biplace_value_equality_of_lifting hLift hr hq hqp hcop hrq hk L hradic
  exact archimedeanValue_not_gap (by omega) hval hgap

/-- **Corollary 3(3a) — General Floor Mod-`m` Non-`k`-Automaticity (`m ≥ q`, `k ≥ 2`):** -/
theorem floor_orbit_mod_m_not_k_automatic_of_lifting
    (hLift : RAdicMahlerLifting) (hRed : KRegularBasisReduction)
    {r p q a₀ m k : Nat}
    (hr : 2 ≤ r) (hq : 1 ≤ q) (hqp : q < p) (hcop : Nat.Coprime p q) (hrq : r ∣ q)
    (hgt : q - 1 < (p - q) * a₀) (hm : q ≤ m) (hk : 2 ≤ k) :
    ¬ IsKAutomaticSeq k (fun n => ((floorOrbit p q a₀ n % m : Nat) : Int)) := by
  intro hauto
  rcases isKAutomatic_floorRem_of_mod hq hm (by omega) hauto with ⟨W⟩
  exact floor_orbit_not_k_regular_of_lifting hLift hRed hr hq hqp hcop hrq hgt hk ⟨W.toKRegular hk⟩

/-- **Corollary 3(3b) — General Ceiling Mod-`m` Non-`k`-Automaticity (`m ≥ q`, `k ≥ 2`):** -/
theorem ceil_orbit_mod_m_not_k_automatic_of_lifting
    (hLift : RAdicMahlerLifting) (hRed : KRegularBasisReduction)
    {r p q u₀ m k : Nat}
    (hr : 2 ≤ r) (hq : 1 ≤ q) (hqp : q < p) (hcop : Nat.Coprime p q) (hrq : r ∣ q)
    (hu₀ : 1 ≤ u₀) (hm : q ≤ m) (hk : 2 ≤ k) :
    ¬ IsKAutomaticSeq k (fun n => ((ceilOrbit p q u₀ n % m : Nat) : Int)) := by
  intro hauto
  rcases isKAutomatic_ceilRem_of_mod hq hm (by omega) hauto with ⟨W⟩
  exact ceiling_orbit_not_k_regular_of_lifting hLift hRed hr hq hqp hcop hrq hu₀ hk ⟨W.toKRegular hk⟩

/-- **Corollary 3(4a) — Antihydra (`a₀ = 8`) Non-`k`-Regularity for Every `k ≥ 2`:** -/
theorem antihydra_not_k_regular_of_lifting
    (hLift : RAdicMahlerLifting) (hRed : KRegularBasisReduction)
    {k : Nat} (hk : 2 ≤ k) :
    ¬ IsKRegularSeq k (fun n => ((seqA n % 2 : Nat) : Int)) := by
  have h := floor_orbit_not_k_regular_of_lifting hLift hRed
    (r := 2) (p := 3) (q := 2) (a₀ := 8) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hk
  have hfun : (fun n => (floorRem 3 2 8 n : Int)) = (fun n => ((seqA n % 2 : Nat) : Int)) := by
    funext n; rw [floorRem_3_2_eq_mod2, ← seqA_eq_iterStepA]
  rwa [hfun] at h

/-- **Corollary 3(4b) — Antihydra (`a₀ = 8`) Non-`k`-Automaticity for Every `k ≥ 2`:** -/
theorem antihydra_not_k_automatic_of_lifting
    (hLift : RAdicMahlerLifting) (hRed : KRegularBasisReduction)
    {k : Nat} (hk : 2 ≤ k) :
    ¬ IsKAutomaticSeq k (fun n => ((seqA n % 2 : Nat) : Int)) := by
  intro ⟨W⟩
  exact antihydra_not_k_regular_of_lifting hLift hRed hk ⟨W.toKRegular hk⟩

/-- **Corollary 3(4c) — Minimal Base-`3/2` Word `g_{3/2}` (`u₀ = 1`) Non-`k`-Regularity & Non-`k`-Automaticity:** -/
theorem g32_not_k_regular_of_lifting
    (hLift : RAdicMahlerLifting) (hRed : KRegularBasisReduction)
    {k : Nat} (hk : 2 ≤ k) :
    ¬ IsKRegularSeq k (fun n => ((uSeq 1 n % 2 : Nat) : Int)) := by
  have h := ceiling_orbit_not_k_regular_of_lifting hLift hRed
    (r := 2) (p := 3) (q := 2) (u₀ := 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hk
  have hfun : (fun n => (ceilRem 3 2 1 n : Int)) = (fun n => ((uSeq 1 n % 2 : Nat) : Int)) := by
    funext n; rw [ceilRem_3_2_eq_mod2]
  rwa [hfun] at h

theorem g32_not_k_automatic_of_lifting
    (hLift : RAdicMahlerLifting) (hRed : KRegularBasisReduction)
    {k : Nat} (hk : 2 ≤ k) :
    ¬ IsKAutomaticSeq k (fun n => ((uSeq 1 n % 2 : Nat) : Int)) := by
  intro ⟨W⟩
  exact g32_not_k_regular_of_lifting hLift hRed hk ⟨W.toKRegular hk⟩

/-- **Corollary 3(4d) — Antihydra Modulo-`m` Non-`k`-Automaticity for Every `m ≥ 2` and `k ≥ 2`:** -/
theorem antihydra_mod_m_not_k_automatic_of_lifting
    (hLift : RAdicMahlerLifting) (hRed : KRegularBasisReduction)
    {m k : Nat} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    ¬ IsKAutomaticSeq k (fun n => ((seqA n % m : Nat) : Int)) := by
  have h := floor_orbit_mod_m_not_k_automatic_of_lifting hLift hRed
    (r := 2) (p := 3) (q := 2) (a₀ := 8) (m := m) (k := k)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hm hk
  have hfun : (fun n => ((floorOrbit 3 2 8 n % m : Nat) : Int)) =
      (fun n => ((seqA n % m : Nat) : Int)) := by
    funext n; rw [floorOrbit_3_2_8_eq_seqA]
  rwa [hfun] at h

end Antihydra.NonAutomaticity
