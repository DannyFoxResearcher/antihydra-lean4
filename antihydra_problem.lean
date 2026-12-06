/-!
# Formalization of the Abstracted Antihydra Problem

The **Antihydra** is a 6-state, 2-symbol Turing machine (a BB(6) cryptid) whose
halting problem reduces to a Collatz-like arithmetic dynamical system on pairs
`(a, b)`:

* Start at `a₀ = 8`, `b₀ = 0`.
* At each step:
  * `a ← a + a / 2` (equivalently `3 * k` if `a = 2 * k`, and `3 * k + 1` if `a = 2 * k + 1`).
  * `b ← b + 2` if `a` is even, and `b ← b - 1` if `a` is odd.
* The machine **halts** if `b` ever reaches `-1` (equivalently, when `a` is odd
  and `b = 0`).

This file formalizes the dynamics, equivalent formulations (integer counter,
halting `Option` machine, and even/odd step counts), and the Antihydra
non-halting conjecture as a Lean 4 `Prop`. It intentionally does **not**
attempt to prove the conjecture itself.
-/

namespace Antihydra

/-- The arithmetic update on `a`: `a ↦ a + ⌊a / 2⌋`. -/
def stepA (a : Nat) : Nat :=
  a + a / 2

/-- On an even input `2 * k`, `stepA` produces `3 * k`. -/
theorem stepA_even (k : Nat) : stepA (2 * k) = 3 * k := by
  unfold stepA
  omega

/-- On an odd input `2 * k + 1`, `stepA` produces `3 * k + 1`. -/
theorem stepA_odd (k : Nat) : stepA (2 * k + 1) = 3 * k + 1 := by
  unfold stepA
  omega

/-- The `a`-sequence starting from `a₀ = 8`. -/
def seqA : Nat → Nat
  | 0 => 8
  | n + 1 => stepA (seqA n)

/-- The counter update on `b : Int`: `+ 2` when `a` is even, `- 1` when `a` is odd. -/
def stepB (a : Nat) (b : Int) : Int :=
  if a % 2 = 0 then b + 2 else b - 1

/-- State of the unconditional abstracted Antihydra dynamical system. -/
structure State where
  a : Nat
  b : Int
  deriving Repr, DecidableEq

/-- Initial state `(a = 8, b = 0)`. -/
def initialState : State :=
  { a := 8, b := 0 }

/-- One step of the unconditional abstracted Antihydra dynamics. -/
def step (s : State) : State :=
  { a := stepA s.a, b := stepB s.a s.b }

/-- The state `(aₙ, bₙ)` after `n` steps from `(8, 0)`. -/
def trajectory : Nat → State
  | 0 => initialState
  | n + 1 => step (trajectory n)

/-- Halting-aware single step on `Nat × Nat`, returning `none` upon halting
(`a` odd and `b = 0`, corresponding to `b` reaching `-1`). -/
def stepHalting (a b : Nat) : Option (Nat × Nat) :=
  if a % 2 = 0 then
    some (stepA a, b + 2)
  else
    match b with
    | 0 => none
    | b' + 1 => some (stepA a, b')

/-- Lift `stepHalting` to `Option (Nat × Nat)` with `none` as an absorbing halted state. -/
def stepOption : Option (Nat × Nat) → Option (Nat × Nat)
  | none => none
  | some (a, b) => stepHalting a b

/-- Execution of the halting-aware Antihydra abstraction for `n` steps from `(8, 0)`. -/
def run : Nat → Option (Nat × Nat)
  | 0 => some (8, 0)
  | n + 1 => stepOption (run n)

/-- Number of even `aₖ` encountered in the first `n` transitions (`0 ≤ k < n`). -/
def evenSteps : Nat → Nat
  | 0 => 0
  | n + 1 => evenSteps n + if seqA n % 2 = 0 then 1 else 0

/-- Number of odd `aₖ` encountered in the first `n` transitions (`0 ≤ k < n`). -/
def oddSteps : Nat → Nat
  | 0 => 0
  | n + 1 => oddSteps n + if seqA n % 2 = 1 then 1 else 0

/-! ### Formal Statement of the Abstracted Antihydra Conjecture -/

/-- **Abstracted Antihydra Non-Halting Conjecture (counter formulation):**
starting from `(8, 0)`, the counter `b` never reaches `-1`. -/
def AntihydraNeverHalts : Prop :=
  ∀ n : Nat, (trajectory n).b ≠ -1

/-- Equivalent formulation: the counter `b` stays non-negative at every step. -/
def AntihydraNonNegative : Prop :=
  ∀ n : Nat, 0 ≤ (trajectory n).b

/-- Equivalent formulation: the halting-aware `Option` transition system never halts. -/
def AntihydraOptionNeverHalts : Prop :=
  ∀ n : Nat, run n ≠ none

/-- Equivalent formulation: in every prefix of transitions, odd steps never exceed
twice the number of even steps. -/
def AntihydraCountBound : Prop :=
  ∀ n : Nat, oddSteps n ≤ 2 * evenSteps n

/-- Canonical name for the abstracted Antihydra conjecture. -/
abbrev AntihydraConjecture : Prop :=
  AntihydraNeverHalts

/-! ### Basic Structural Lemmas & Equivalence of Formulations -/

theorem trajectory_a (n : Nat) : (trajectory n).a = seqA n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [trajectory, step, seqA, ih]

theorem evenSteps_add_oddSteps (n : Nat) : evenSteps n + oddSteps n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [evenSteps, oddSteps]
    split <;> split <;> omega

theorem trajectory_b_eq_counts (n : Nat) :
    (trajectory n).b = 2 * (evenSteps n : Int) - (oddSteps n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [trajectory, step, stepB, trajectory_a, evenSteps, oddSteps]
    by_cases h : seqA n % 2 = 0
    · simp [h]; omega
    · have h1 : seqA n % 2 = 1 := by omega
      simp [h1]; omega

theorem nonNegative_iff_neverHalts :
    AntihydraNonNegative ↔ AntihydraNeverHalts := by
  constructor
  · intro h n
    have hnn := h n
    omega
  · intro h n
    induction n with
    | zero => decide
    | succ n ih =>
      have hne := h (n + 1)
      simp only [trajectory, step, stepB] at hne ⊢
      split at hne <;> split <;> omega

theorem nonNegative_iff_countBound :
    AntihydraNonNegative ↔ AntihydraCountBound := by
  constructor
  · intro h n
    have hb := h n
    rw [trajectory_b_eq_counts] at hb
    omega
  · intro h n
    have hc := h n
    rw [trajectory_b_eq_counts]
    omega

private theorem run_eq_some_of_nonNegative (n : Nat)
    (h : ∀ k, k ≤ n → 0 ≤ (trajectory k).b) :
    run n = some ((trajectory n).a, (trajectory n).b.toNat) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev := ih (fun k hk => h k (Nat.le_succ_of_le hk))
    have hb_prev : 0 ≤ (trajectory n).b := h n (Nat.le_succ n)
    have hb_curr : 0 ≤ (trajectory (n + 1)).b := h (n + 1) (Nat.le_refl _)
    simp only [run, hprev, stepOption, stepHalting]
    simp only [trajectory, step, stepB] at hb_curr ⊢
    by_cases heven : (trajectory n).a % 2 = 0
    · simp only [heven, ↓reduceIte] at hb_curr ⊢
      congr 1
      apply Prod.ext
      · rfl
      · omega
    · simp only [heven, ↓reduceIte] at hb_curr ⊢
      cases hbn : (trajectory n).b.toNat with
      | zero => omega
      | succ b' =>
        dsimp only
        congr 1
        apply Prod.ext
        · rfl
        · omega

private theorem run_some_sound (n : Nat) {a b : Nat} (h : run n = some (a, b)) :
    a = (trajectory n).a ∧ (b : Int) = (trajectory n).b := by
  induction n generalizing a b with
  | zero =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [run] at h
    cases hprev : run n with
    | none =>
      simp [hprev, stepOption] at h
    | some p =>
      rcases p with ⟨a₀, b₀⟩
      have ⟨ha₀, hb₀⟩ := ih hprev
      simp only [hprev, stepOption, stepHalting] at h
      simp only [trajectory, step, stepB, ← ha₀, ← hb₀]
      by_cases heven : a₀ % 2 = 0
      · simp only [heven, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, by omega⟩
      · simp only [heven, ↓reduceIte] at h ⊢
        cases b₀ with
        | zero => simp at h
        | succ b' =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, by omega⟩

theorem optionNeverHalts_iff_nonNegative :
    AntihydraOptionNeverHalts ↔ AntihydraNonNegative := by
  constructor
  · intro h n
    cases hrun : run n with
    | none => exact absurd hrun (h n)
    | some p =>
      have ⟨_, hb⟩ := run_some_sound n hrun
      omega
  · intro h n
    rw [run_eq_some_of_nonNegative n (fun k _ => h k)]
    simp

/-! ### Sanity Checks on Initial Steps -/

example : trajectory 0 = { a := 8, b := 0 } := rfl
example : trajectory 1 = { a := 12, b := 2 } := rfl
example : trajectory 2 = { a := 18, b := 4 } := rfl
example : trajectory 3 = { a := 27, b := 6 } := rfl
example : trajectory 4 = { a := 40, b := 5 } := rfl
example : trajectory 5 = { a := 60, b := 7 } := rfl
example : trajectory 6 = { a := 90, b := 9 } := rfl
example : trajectory 7 = { a := 135, b := 11 } := rfl
example : trajectory 8 = { a := 202, b := 10 } := rfl

end Antihydra
