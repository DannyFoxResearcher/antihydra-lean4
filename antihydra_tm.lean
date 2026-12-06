import antihydra_problem

/-!
# Standalone Lean 4 Formalization of the BB(6) Antihydra Turing Machine (`antihydra_tm.lean`)

This module proves the exact halting equivalence between the concrete 6-state,
2-symbol Busy Beaver Turing machine **Antihydra** (BBChallenge TNF code
`1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA`) and the abstracted arithmetic
conjecture `Antihydra.AntihydraConjecture` in `antihydra_problem.lean`:

```
  AntihydraTMNeverHalts ↔ Antihydra.AntihydraConjecture
```

## Architecture
1. **Section 1 — Concrete 6-State, 2-Symbol Turing Machine & Bi-Infinite Tape Soundness:**
   Exact transition table, normalized zipper tape (proven cell-by-cell faithful
   to the standard bi-infinite `Int → Bool` tape semantics), and `tmIter`/`tmRun`.
2. **Section 2 — Canonical Macro-Configurations & 11-Step Preamble:**
   `macroConfig a b` representing `0^∞ 1^b 0 1^(a - 4) E> 0^∞` and `tm_preamble_11`.
3. **Section 3 — Inductive Shift Rules (`A`, `C`, `E`) & Inner Parity-Reduction Loop.**
4. **Section 4 — Exact Macro-Step Transitions (Even, Odd Non-Halting, Odd Halting).**
5. **Section 5 — Bisimulation & Exact Halting Equivalence (`antihydra_tm_never_halts_iff`).**
-/

namespace AntihydraTM

/-! ## Section 1: Concrete 6-State, 2-Symbol Turing Machine Definition -/

/-- The 6 control states of the Antihydra BB(6) Turing machine. -/
inductive State where
  | A | B | C | D | E | F
  deriving Repr, DecidableEq

/-- Tape head movement direction. -/
inductive Dir where
  | L | R
  deriving Repr, DecidableEq

/-- Exact BBChallenge TNF transition table `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA`:
returns `none` on the unique halting transition `(F, false)` and
`some (writeSymbol, direction, nextState)` otherwise. -/
def transition : State → Bool → Option (Bool × Dir × State)
  | .A, false => some (true,  .R, .B)
  | .A, true  => some (true,  .R, .A)
  | .B, false => some (false, .L, .C)
  | .B, true  => some (true,  .L, .E)
  | .C, false => some (true,  .L, .D)
  | .C, true  => some (true,  .L, .C)
  | .D, false => some (true,  .L, .A)
  | .D, true  => some (false, .L, .B)
  | .E, false => some (true,  .L, .F)
  | .E, true  => some (true,  .R, .E)
  | .F, false => none
  | .F, true  => some (false, .R, .A)

/-- Push a symbol onto a zero-normalized tape half (empty list represents `0^∞`). -/
def pushTape (w : Bool) (xs : List Bool) : List Bool :=
  match w, xs with
  | false, [] => []
  | w, xs => w :: xs

/-- Pop the nearest cell from a tape half (reading `false` from `0^∞`). -/
def popTape : List Bool → Bool × List Bool
  | [] => (false, [])
  | x :: xs => (x, xs)

/-- Machine configuration using a zipper tape (`left` stored closest-to-head first,
`right` stored closest-to-head first, infinite `false` padding beyond both lists). -/
structure Config where
  state : State
  left  : List Bool
  head  : Bool
  right : List Bool
  deriving Repr, DecidableEq

/-- Initial blank-tape configuration: state `A` on an all-`0` bi-infinite tape. -/
def blankConfig : Config :=
  { state := .A, left := [], head := false, right := [] }

/-- Single micro-step of the Antihydra Turing machine (`none` on halt). -/
def tmStep (c : Config) : Option Config :=
  match transition c.state c.head with
  | none => none
  | some (w, .R, ns) =>
    let (nh, nr) := popTape c.right
    some { state := ns, left := pushTape w c.left, head := nh, right := nr }
  | some (w, .L, ns) =>
    let (nh, nl) := popTape c.left
    some { state := ns, left := nl, head := nh, right := pushTape w c.right }

/-- Lift `tmStep` to `Option Config` with `none` as an absorbing halted state. -/
def tmStepOpt : Option Config → Option Config
  | none => none
  | some c => tmStep c

/-- Execute `t` micro-steps starting from an `Option Config`. -/
def tmRunFrom : Nat → Option Config → Option Config
  | 0, oc => oc
  | t + 1, oc => tmRunFrom t (tmStepOpt oc)

/-- Execute `t` micro-steps starting from a concrete configuration `c`. -/
def tmIter (t : Nat) (c : Config) : Option Config :=
  tmRunFrom t (some c)

/-- Execute `t` micro-steps starting from the all-blank tape in state `A`. -/
def tmRun (t : Nat) : Option Config :=
  tmIter t blankConfig

/-- Non-halting proposition for the concrete Antihydra Turing machine. -/
def AntihydraTMNeverHalts : Prop :=
  ∀ t : Nat, tmRun t ≠ none

/-! ### Bi-Infinite Tape Semantics Faithfulness -/

/-- Read cell at relative integer offset `z` (`0` = head, `-(i+1)` = left, `+(i+1)` = right). -/
def readTape (c : Config) (z : Int) : Bool :=
  if z = 0 then
    c.head
  else if 0 < z then
    c.right.getD (z.toNat - 1) false
  else
    c.left.getD ((-z).toNat - 1) false

private theorem getD_pushTape (w : Bool) (xs : List Bool) (i : Nat) :
    (pushTape w xs).getD i false =
      match i with
      | 0 => w
      | j + 1 => xs.getD j false := by
  cases w <;> cases xs <;> cases i <;> rfl

private theorem popTape_read (xs : List Bool) :
    (popTape xs).1 = xs.getD 0 false ∧
    ∀ i : Nat, (popTape xs).2.getD i false = xs.getD (i + 1) false := by
  cases xs with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons x xs => exact ⟨rfl, fun _ => rfl⟩

/-- Cell-by-cell faithfulness of `tmStep` to standard bi-infinite `Int → Bool` tape semantics:
moving right shifts relative coordinates by `+1` and writes `w` at `-1`;
moving left shifts relative coordinates by `-1` and writes `w` at `+1`. -/
theorem tmStep_biInf_faithful (c c' : Config) (w : Bool) (d : Dir) (ns : State)
    (htr : transition c.state c.head = some (w, d, ns))
    (hstep : tmStep c = some c') :
    c'.state = ns ∧
    ∀ z : Int,
      readTape c' z =
        match d with
        | .R => if z = -1 then w else readTape c (z + 1)
        | .L => if z = 1 then w else readTape c (z - 1) := by
  cases d with
  | R =>
    simp only [tmStep, htr, Option.some.injEq] at hstep
    subst hstep
    refine ⟨rfl, fun z => ?_⟩
    have hpop := popTape_read c.right
    by_cases hz : z = -1
    · subst hz
      simp only [readTape, ↓reduceIte]
      have h0 : (-1 : Int) ≠ 0 := by decide
      have h1 : ¬ (0 : Int) < -1 := by decide
      simp only [h0, h1, ↓reduceIte]
      exact getD_pushTape w c.left 0
    · simp only [hz, ↓reduceIte]
      by_cases hz0 : z = 0
      · subst hz0
        simp only [Int.zero_add, readTape, ↓reduceIte]
        have hpos : (0 : Int) < 1 := by decide
        have hne : (1 : Int) ≠ 0 := by decide
        simp only [hne, hpos, ↓reduceIte]
        exact hpop.1
      · by_cases hzpos : 0 < z
        · have hz1pos : 0 < z + 1 := by omega
          have hz1ne : z + 1 ≠ 0 := by omega
          simp only [readTape, hz0, hzpos, hz1ne, hz1pos, ↓reduceIte]
          have hidx : (z + 1).toNat - 1 = (z.toNat - 1) + 1 := by omega
          rw [hidx]
          exact hpop.2 (z.toNat - 1)
        · have hzneg : z ≤ -2 := by omega
          have hz1ne : z + 1 ≠ 0 := by omega
          have hz1notpos : ¬ (0 < z + 1) := by omega
          simp only [readTape, hz0, hzpos, hz1ne, hz1notpos, ↓reduceIte]
          have hidx : (-z).toNat - 1 = ((-(z + 1)).toNat - 1) + 1 := by omega
          rw [hidx]
          exact getD_pushTape w c.left (((-(z + 1)).toNat - 1) + 1)
  | L =>
    simp only [tmStep, htr, Option.some.injEq] at hstep
    subst hstep
    refine ⟨rfl, fun z => ?_⟩
    have hpop := popTape_read c.left
    by_cases hz : z = 1
    · subst hz
      simp only [readTape, ↓reduceIte]
      have h0 : (1 : Int) ≠ 0 := by decide
      have h1 : (0 : Int) < 1 := by decide
      simp only [h0, h1, ↓reduceIte]
      exact getD_pushTape w c.right 0
    · simp only [hz, ↓reduceIte]
      by_cases hz0 : z = 0
      · subst hz0
        simp only [Int.zero_sub, readTape, ↓reduceIte]
        have hne : (-1 : Int) ≠ 0 := by decide
        have hnp : ¬ (0 : Int) < -1 := by decide
        simp only [hne, hnp, ↓reduceIte]
        exact hpop.1
      · by_cases hzpos : 0 < z
        · have hzge2 : 2 ≤ z := by omega
          have hz1ne : z - 1 ≠ 0 := by omega
          have hz1pos : 0 < z - 1 := by omega
          simp only [readTape, hz0, hzpos, hz1ne, hz1pos, ↓reduceIte]
          have hidx : z.toNat - 1 = ((z - 1).toNat - 1) + 1 := by omega
          rw [hidx]
          exact getD_pushTape w c.right (((z - 1).toNat - 1) + 1)
        · have hz1ne : z - 1 ≠ 0 := by omega
          have hz1notpos : ¬ (0 < z - 1) := by omega
          simp only [readTape, hz0, hzpos, hz1ne, hz1notpos, ↓reduceIte]
          have hidx : (-(z - 1)).toNat - 1 = ((-z).toNat - 1) + 1 := by omega
          rw [hidx]
          exact hpop.2 ((-z).toNat - 1)

/-! ### Iteration & Composition Lemmas -/

theorem tmRunFrom_none (t : Nat) : tmRunFrom t none = none := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem tmRunFrom_add (t₁ t₂ : Nat) (oc : Option Config) :
    tmRunFrom (t₁ + t₂) oc = tmRunFrom t₂ (tmRunFrom t₁ oc) := by
  induction t₁ generalizing oc with
  | zero =>
    simp [tmRunFrom]
  | succ t₁ ih =>
    rw [Nat.succ_add]
    exact ih (tmStepOpt oc)

theorem tmIter_add (t₁ t₂ : Nat) (c₁ c₂ : Config)
    (h : tmIter t₁ c₁ = some c₂) :
    tmIter (t₁ + t₂) c₁ = tmIter t₂ c₂ := by
  unfold tmIter at h ⊢
  rw [tmRunFrom_add, h]

theorem tmIter_add_none (t₁ t₂ : Nat) (c : Config)
    (h : tmIter t₁ c = none) :
    tmIter (t₁ + t₂) c = none := by
  unfold tmIter at h ⊢
  rw [tmRunFrom_add, h, tmRunFrom_none]

theorem tmRun_none_mono {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (h : tmRun t₁ = none) :
    tmRun t₂ = none := by
  have hsub : t₁ + (t₂ - t₁) = t₂ := Nat.add_sub_of_le hle
  rw [← hsub]
  exact tmIter_add_none t₁ (t₂ - t₁) blankConfig h

theorem tmIter_step_some {t : Nat} {c c' : Config} (h : tmStep c = some c') :
    tmIter (t + 1) c = tmIter t c' := by
  simp [tmIter, tmRunFrom, tmStepOpt, h]

theorem tmIter_step_none {t : Nat} {c : Config} (h : tmStep c = none) :
    tmIter (t + 1) c = none := by
  simp [tmIter, tmRunFrom, tmStepOpt, h, tmRunFrom_none]

/-! ## Section 2: Canonical Macro-Configurations & 11-Step Blank-Tape Preamble -/

/-- Run of `n` consecutive `1` (`true`) symbols. -/
def ones (n : Nat) : List Bool :=
  List.replicate n true

theorem ones_zero : ones 0 = [] := rfl

theorem ones_succ (n : Nat) : ones (n + 1) = true :: ones n := rfl

theorem ones_add (m n : Nat) : ones (m + n) = ones m ++ ones n := by
  induction m with
  | zero => simp [ones]
  | succ m ih =>
    rw [Nat.succ_add, ones_succ, ones_succ, List.cons_append, ih]

/-- Zero-normalized left suffix representing `0^∞ 1^b 0` to the left of `1^(a - 4)`.
When `b = 0`, `0^∞ 0` normalizes to `[]`; when `b > 0`, it is `false :: ones b`. -/
def leftBase : Nat → List Bool
  | 0 => []
  | b' + 1 => false :: ones (b' + 1)

theorem pushTape_false_ones (b : Nat) : pushTape false (ones b) = leftBase b := by
  cases b <;> rfl

/-- Canonical macro-configuration for `(a, b)` with `a ≥ 4`, representing the
bi-infinite tape `0^∞ 1^b 0 1^(a - 4) E> 0^∞` (head in state `E` on the `0`
immediately to the right of `1^(a - 4)`). -/
def macroConfig (a b : Nat) : Config :=
  { state := .E
    left  := ones (a - 4) ++ leftBase b
    head  := false
    right := [] }

/-- After 11 micro-steps from the all-blank tape, Antihydra reaches `macroConfig 8 0`. -/
theorem tm_preamble_11 : tmRun 11 = some (macroConfig 8 0) := by
  rfl

/-- Antihydra does not halt during its first 11 micro-steps. -/
theorem tm_preamble_no_halt : ∀ t : Nat, t ≤ 11 → tmRun t ≠ none := by
  intro t ht hnone
  have h11 : tmRun 11 = none := tmRun_none_mono ht hnone
  rw [tm_preamble_11] at h11
  cases h11

/-! ## Section 3: Inductive Shift Rules (`A`, `C`, `E`) & Inner Parity-Reduction Loop -/

private theorem ones_succ_append (n : Nat) (xs : List Bool) :
    ones (n + 1) ++ xs = ones n ++ (true :: xs) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true :: (ones (n + 1) ++ xs) = true :: (ones n ++ (true :: xs))
    rw [ih]

/-- Right-scan `A` rule: scanning right across `s + 1` ones in state `A`. -/
theorem tm_shift_A_right (s : Nat) (L R : List Bool) :
    tmIter (s + 1) { state := .A, left := L, head := true, right := ones s ++ R } =
    some { state := .A, left := ones (s + 1) ++ L, head := (popTape R).1, right := (popTape R).2 } := by
  induction s generalizing L with
  | zero =>
    rfl
  | succ s ih =>
    have hstep :
        tmStep { state := .A, left := L, head := true, right := ones (s + 1) ++ R } =
        some { state := .A, left := true :: L, head := true, right := ones s ++ R } := rfl
    rw [tmIter_step_some hstep, ih (true :: L), ← ones_succ_append]

/-- Left-scan `C` rule: scanning left across `s + 1` ones in state `C`. -/
theorem tm_shift_C_left (s : Nat) (L R : List Bool) :
    tmIter (s + 1) { state := .C, left := ones s ++ L, head := true, right := R } =
    some { state := .C, left := (popTape L).2, head := (popTape L).1, right := ones (s + 1) ++ R } := by
  induction s generalizing R with
  | zero =>
    rfl
  | succ s ih =>
    have hstep :
        tmStep { state := .C, left := ones (s + 1) ++ L, head := true, right := R } =
        some { state := .C, left := ones s ++ L, head := true, right := true :: R } := rfl
    rw [tmIter_step_some hstep, ih (true :: R), ← ones_succ_append]

/-- Right-scan `E` rule: scanning right across `s + 1` ones in state `E`. -/
theorem tm_shift_E_right (s : Nat) (L R : List Bool) :
    tmIter (s + 1) { state := .E, left := L, head := true, right := ones s ++ R } =
    some { state := .E, left := ones (s + 1) ++ L, head := (popTape R).1, right := (popTape R).2 } := by
  induction s generalizing L with
  | zero =>
    rfl
  | succ s ih =>
    have hstep :
        tmStep { state := .E, left := L, head := true, right := ones (s + 1) ++ R } =
        some { state := .E, left := true :: L, head := true, right := ones s ++ R } := rfl
    rw [tmIter_step_some hstep, ih (true :: L), ← ones_succ_append]

/-- Inner loop state `P(L, m, k)` representing `L_rev 1^m E> 0 1^k 0^∞`. -/
def loopConfig (L : List Bool) (m k : Nat) : Config :=
  { state := .E, left := ones m ++ L, head := false, right := ones k }

/-- Shared `2 * k + 8`-step prefix of each inner-loop cycle:
from `loopConfig L (m + 2) k` to state `D` reading the second peeled `1`,
with `k + 3` ones accumulated on the right. -/
theorem tm_loop_prefix (L : List Bool) (m k : Nat) :
    tmIter (2 * k + 8) (loopConfig L (m + 2) k) =
    some { state := .D, left := ones m ++ L, head := true, right := ones (k + 3) } := by
  have h1 :
      tmIter 2 (loopConfig L (m + 2) k) =
      some { state := .A
             left  := false :: ones (m + 1) ++ L
             head  := true
             right := ones k ++ [] } := by
    simp [tmIter, tmRunFrom, tmStepOpt, tmStep, transition, loopConfig,
          ones_succ, popTape, pushTape]
  have h2 :
      tmIter (k + 1)
        { state := .A
          left  := false :: ones (m + 1) ++ L
          head  := true
          right := ones k ++ [] } =
      some { state := .A
             left  := ones (k + 1) ++ (false :: ones (m + 1) ++ L)
             head  := false
             right := [] } :=
    tm_shift_A_right k (false :: ones (m + 1) ++ L) []
  have h3 :
      tmIter 2
        { state := .A
          left  := ones (k + 1) ++ (false :: ones (m + 1) ++ L)
          head  := false
          right := [] } =
      some { state := .C
             left  := ones (k + 1) ++ (false :: ones (m + 1) ++ L)
             head  := true
             right := [] } := by
    simp [tmIter, tmRunFrom, tmStepOpt, tmStep, transition, popTape, pushTape]
  have h4 :
      tmIter (k + 2)
        { state := .C
          left  := ones (k + 1) ++ (false :: ones (m + 1) ++ L)
          head  := true
          right := [] } =
      some { state := .C
             left  := ones (m + 1) ++ L
             head  := false
             right := ones (k + 2) } := by
    simpa [popTape] using tm_shift_C_left (k + 1) (false :: ones (m + 1) ++ L) []
  have h5 :
      tmIter 1
        { state := .C
          left  := ones (m + 1) ++ L
          head  := false
          right := ones (k + 2) } =
      some { state := .D
             left  := ones m ++ L
             head  := true
             right := ones (k + 3) } := by
    simp [tmIter, tmRunFrom, tmStepOpt, tmStep, transition, ones_succ, popTape, pushTape]
  have hsum : 2 * k + 8 = 2 + ((k + 1) + (2 + ((k + 2) + 1))) := by omega
  rw [hsum]
  rw [tmIter_add _ _ _ _ h1]
  rw [tmIter_add _ _ _ _ h2]
  rw [tmIter_add _ _ _ _ h3]
  rw [tmIter_add _ _ _ _ h4]
  exact h5

/-- Single complete inner-loop cycle: `P(L, m + 4, k) →^(2k+12) P(L, m + 2, k + 3)`. -/
theorem tm_loop_step (L : List Bool) (m k : Nat) :
    tmIter (2 * k + 12) (loopConfig L (m + 4) k) =
    some (loopConfig L (m + 2) (k + 3)) := by
  have hpre := tm_loop_prefix L (m + 2) k
  have htail :
      tmIter 4 { state := .D, left := ones (m + 2) ++ L, head := true, right := ones (k + 3) } =
      some (loopConfig L (m + 2) (k + 3)) := by
    simp [tmIter, tmRunFrom, tmStepOpt, tmStep, transition, loopConfig,
          ones_succ, popTape, pushTape]
  have hsum : 2 * k + 12 = (2 * k + 8) + 4 := by omega
  rw [hsum, tmIter_add _ _ _ _ hpre]
  exact htail

/-- Iterated inner-loop reduction: `P(L, 2 * q + r + 2, k) →^* P(L, r + 2, k + 3 * q)`. -/
theorem tm_loop_iter (L : List Bool) (r q k : Nat) :
    ∃ t : Nat,
      tmIter t (loopConfig L (2 * q + r + 2) k) =
      some (loopConfig L (r + 2) (k + 3 * q)) := by
  induction q generalizing k with
  | zero =>
    exact ⟨0, by simp [tmIter, tmRunFrom]⟩
  | succ q ih =>
    have hstep :
        tmIter (2 * k + 12) (loopConfig L (2 * (q + 1) + r + 2) k) =
        some (loopConfig L (2 * q + r + 2) (k + 3)) := by
      have hm : 2 * (q + 1) + r + 2 = (2 * q + r) + 4 := by omega
      have hm' : 2 * q + r + 2 = (2 * q + r) + 2 := by omega
      rw [hm, hm']
      exact tm_loop_step L (2 * q + r) k
    rcases ih (k + 3) with ⟨t', ht'⟩
    refine ⟨(2 * k + 12) + t', ?_⟩
    rw [tmIter_add _ _ _ _ hstep]
    have hk : k + 3 + 3 * q = k + 3 * (q + 1) := by omega
    rw [← hk]
    exact ht'

/-! ## Section 4: Exact Macro-Step Transitions (Even, Odd Non-Halting, Odd Halting) -/

private theorem popTape_leftBase (b : Nat) : popTape (leftBase b) = (false, ones b) := by
  cases b <;> rfl

private theorem tm_B0_to_C0 (b : Nat) (R : List Bool) :
    tmIter (b + 1) { state := .B, left := ones b, head := false, right := false :: R } =
    some { state := .C, left := [], head := false, right := ones b ++ (false :: false :: R) } := by
  cases b with
  | zero =>
    rfl
  | succ b' =>
    have h1 :
        tmStep { state := .B, left := ones (b' + 1), head := false, right := false :: R } =
        some { state := .C
               left  := ones b' ++ []
               head  := true
               right := false :: false :: R } := by
      simp [tmStep, transition, ones_succ, popTape, pushTape]
    rw [Nat.add_comm (b' + 1) 1, Nat.add_comm 1 (b' + 1)]
    rw [tmIter_step_some h1]
    exact tm_shift_C_left b' [] (false :: false :: R)

/-- Even exit from `loopConfig (leftBase b) 2 k` to `ones (k + 5) ++ leftBase (b + 2)`. -/
theorem tm_even_exit (b k : Nat) :
    tmIter (3 * k + 2 * b + 26) (loopConfig (leftBase b) 2 k) =
    some { state := .E
           left  := ones (k + 5) ++ leftBase (b + 2)
           head  := false
           right := [] } := by
  have h1 :
      tmIter (2 * k + 8) (loopConfig (leftBase b) 2 k) =
      some { state := .D, left := leftBase b, head := true, right := ones (k + 3) } := by
    simpa [ones_zero] using tm_loop_prefix (leftBase b) 0 k
  have h2 :
      tmIter 1 { state := .D, left := leftBase b, head := true, right := ones (k + 3) } =
      some { state := .B, left := ones b, head := false, right := false :: ones (k + 3) } := by
    simp [tmIter, tmRunFrom, tmStepOpt, tmStep, transition, popTape_leftBase, ones_succ, pushTape]
  have h3 :
      tmIter (b + 1) { state := .B, left := ones b, head := false, right := false :: ones (k + 3) } =
      some { state := .C
             left  := []
             head  := false
             right := ones b ++ (false :: false :: ones (k + 3)) } :=
    tm_B0_to_C0 b (ones (k + 3))
  have h4 :
      tmIter 4
        { state := .C
          left  := []
          head  := false
          right := ones b ++ (false :: false :: ones (k + 3)) } =
      some { state := .E
             left  := []
             head  := true
             right := ones (b + 2) ++ (false :: false :: ones (k + 3)) } := by
    simp [tmIter, tmRunFrom, tmStepOpt, tmStep, transition, ones_succ, popTape, pushTape]
  have h5 :
      tmIter (b + 3)
        { state := .E
          left  := []
          head  := true
          right := ones (b + 2) ++ (false :: false :: ones (k + 3)) } =
      some { state := .E
             left  := ones (b + 3)
             head  := false
             right := false :: ones (k + 3) } := by
    simpa [popTape] using tm_shift_E_right (b + 2) [] (false :: false :: ones (k + 3))
  have h6 :
      tmIter 5
        { state := .E
          left  := ones (b + 3)
          head  := false
          right := false :: ones (k + 3) } =
      some { state := .E
             left  := true :: false :: ones (b + 2)
             head  := true
             right := ones (k + 3) ++ [] } := by
    simp [tmIter, tmRunFrom, tmStepOpt, tmStep, transition, ones_succ, popTape, pushTape]
  have h7 :
      tmIter (k + 4)
        { state := .E
          left  := true :: false :: ones (b + 2)
          head  := true
          right := ones (k + 3) ++ [] } =
      some { state := .E
             left  := ones (k + 5) ++ leftBase (b + 2)
             head  := false
             right := [] } := by
    have hs := tm_shift_E_right (k + 3) (true :: false :: ones (b + 2)) []
    simpa [popTape, ← ones_succ_append, leftBase] using hs
  have hsum :
      3 * k + 2 * b + 26 =
      (2 * k + 8) + (1 + ((b + 1) + (4 + ((b + 3) + (5 + (k + 4)))))) := by omega
  rw [hsum]
  rw [tmIter_add _ _ _ _ h1]
  rw [tmIter_add _ _ _ _ h2]
  rw [tmIter_add _ _ _ _ h3]
  rw [tmIter_add _ _ _ _ h4]
  rw [tmIter_add _ _ _ _ h5]
  rw [tmIter_add _ _ _ _ h6]
  exact h7

/-- Odd non-halting exit from `loopConfig (leftBase (b' + 1)) 3 k` to `ones (k + 6) ++ leftBase b'`. -/
theorem tm_odd_succ_exit (b' k : Nat) :
    tmIter (3 * k + 20) (loopConfig (leftBase (b' + 1)) 3 k) =
    some { state := .E
           left  := ones (k + 6) ++ leftBase b'
           head  := false
           right := [] } := by
  have h1 :
      tmIter (2 * k + 8) (loopConfig (leftBase (b' + 1)) 3 k) =
      some { state := .D
             left  := true :: leftBase (b' + 1)
             head  := true
             right := ones (k + 3) } := by
    simpa [ones_succ, ones_zero] using tm_loop_prefix (leftBase (b' + 1)) 1 k
  have h2 :
      tmIter 4
        { state := .D
          left  := true :: leftBase (b' + 1)
          head  := true
          right := ones (k + 3) } =
      some { state := .A
             left  := leftBase b'
             head  := true
             right := true :: false :: ones (k + 3) } := by
    cases b' <;>
      simp [tmIter, tmRunFrom, tmStepOpt, tmStep, transition, leftBase,
            ones_succ, ones_zero, popTape, pushTape]
  have h3 :
      tmIter 4
        { state := .A
          left  := leftBase b'
          head  := true
          right := true :: false :: ones (k + 3) } =
      some { state := .E
             left  := true :: true :: leftBase b'
             head  := true
             right := ones (k + 3) ++ [] } := by
    simp [tmIter, tmRunFrom, tmStepOpt, tmStep, transition, ones_succ, popTape, pushTape]
  have h4 :
      tmIter (k + 4)
        { state := .E
          left  := true :: true :: leftBase b'
          head  := true
          right := ones (k + 3) ++ [] } =
      some { state := .E
             left  := ones (k + 6) ++ leftBase b'
             head  := false
             right := [] } := by
    have hs := tm_shift_E_right (k + 3) (true :: true :: leftBase b') []
    simpa [popTape, ← ones_succ_append] using hs
  have hsum : 3 * k + 20 = (2 * k + 8) + (4 + (4 + (k + 4))) := by omega
  rw [hsum]
  rw [tmIter_add _ _ _ _ h1]
  rw [tmIter_add _ _ _ _ h2]
  rw [tmIter_add _ _ _ _ h3]
  exact h4

/-- Odd halting exit from `loopConfig [] 3 k` to `none` (state `F` reading `0`). -/
theorem tm_odd_halt_exit (k : Nat) :
    tmIter (2 * k + 12) (loopConfig [] 3 k) = none := by
  have h1 :
      tmIter (2 * k + 8) (loopConfig [] 3 k) =
      some { state := .D, left := [true], head := true, right := ones (k + 3) } := by
    simpa [ones_succ, ones_zero] using tm_loop_prefix [] 1 k
  have h2 :
      tmIter 4 { state := .D, left := [true], head := true, right := ones (k + 3) } = none := by
    simp [tmIter, tmRunFrom, tmStepOpt, tmStep, transition, popTape, pushTape]
  have hsum : 2 * k + 12 = (2 * k + 8) + 4 := by omega
  rw [hsum, tmIter_add _ _ _ _ h1]
  exact h2

/-- **Even Macro-Step Rule:** for every `a ≥ 8` with `a` even and every `b : Nat`,
`macroConfig a b` transitions in strictly positive steps to `macroConfig (stepA a) (b + 2)`. -/
theorem tm_macro_even (a b : Nat) (ha : 8 ≤ a) (heven : a % 2 = 0) :
    ∃ t : Nat, 0 < t ∧
      tmIter t (macroConfig a b) = some (macroConfig (Antihydra.stepA a) (b + 2)) := by
  let q := (a - 6) / 2
  have hloop := tm_loop_iter (leftBase b) 0 q 0
  rcases hloop with ⟨t₁, ht₁⟩
  have hm : a - 4 = 2 * q + 0 + 2 := by omega
  have hstart : macroConfig a b = loopConfig (leftBase b) (2 * q + 0 + 2) 0 := by
    simp [macroConfig, loopConfig, hm, ones_zero]
  have hexit := tm_even_exit b (3 * q)
  have hend :
      { state := .E, left := ones (3 * q + 5) ++ leftBase (b + 2), head := false, right := [] } =
      macroConfig (Antihydra.stepA a) (b + 2) := by
    have hstep : Antihydra.stepA a - 4 = 3 * q + 5 := by
      unfold Antihydra.stepA
      omega
    simp [macroConfig, hstep]
  refine ⟨t₁ + (3 * (3 * q) + 2 * b + 26), by omega, ?_⟩
  rw [hstart, tmIter_add _ _ _ _ ht₁]
  simpa [Nat.zero_add, hend] using hexit

/-- **Odd Non-Halting Macro-Step Rule:** for every `a ≥ 8` with `a` odd and every `b' : Nat`,
`macroConfig a (b' + 1)` transitions in strictly positive steps to `macroConfig (stepA a) b'`. -/
theorem tm_macro_odd_succ (a b' : Nat) (ha : 8 ≤ a) (hodd : a % 2 = 1) :
    ∃ t : Nat, 0 < t ∧
      tmIter t (macroConfig a (b' + 1)) = some (macroConfig (Antihydra.stepA a) b') := by
  let q := (a - 7) / 2
  have hloop := tm_loop_iter (leftBase (b' + 1)) 1 q 0
  rcases hloop with ⟨t₁, ht₁⟩
  have hm : a - 4 = 2 * q + 1 + 2 := by omega
  have hstart : macroConfig a (b' + 1) = loopConfig (leftBase (b' + 1)) (2 * q + 1 + 2) 0 := by
    simp [macroConfig, loopConfig, hm, ones_zero]
  have hexit := tm_odd_succ_exit b' (3 * q)
  have hend :
      { state := .E, left := ones (3 * q + 6) ++ leftBase b', head := false, right := [] } =
      macroConfig (Antihydra.stepA a) b' := by
    have hstep : Antihydra.stepA a - 4 = 3 * q + 6 := by
      unfold Antihydra.stepA
      omega
    simp [macroConfig, hstep]
  refine ⟨t₁ + (3 * (3 * q) + 20), by omega, ?_⟩
  rw [hstart, tmIter_add _ _ _ _ ht₁]
  simpa [Nat.zero_add, hend] using hexit

/-- **Odd Halting Macro-Step Rule:** for every `a ≥ 8` with `a` odd,
`macroConfig a 0` halts (`none`) in strictly positive steps. -/
theorem tm_macro_odd_halt (a : Nat) (ha : 8 ≤ a) (hodd : a % 2 = 1) :
    ∃ t : Nat, 0 < t ∧ tmIter t (macroConfig a 0) = none := by
  let q := (a - 7) / 2
  have hloop := tm_loop_iter [] 1 q 0
  rcases hloop with ⟨t₁, ht₁⟩
  have hm : a - 4 = 2 * q + 1 + 2 := by omega
  have hstart : macroConfig a 0 = loopConfig [] (2 * q + 1 + 2) 0 := by
    simp [macroConfig, loopConfig, leftBase, hm, ones_zero]
  have hexit := tm_odd_halt_exit (3 * q)
  refine ⟨t₁ + (2 * (3 * q) + 12), by omega, ?_⟩
  rw [hstart, tmIter_add _ _ _ _ ht₁]
  simpa [Nat.zero_add] using hexit

/-! ## Section 5: Bisimulation & Exact Halting Equivalence -/

/-- Exact macro-step bisimulation: every non-halting state `(a, b)` reached by
`Antihydra.run k` satisfies `8 ≤ a` and is realized by `tmRun t = some (macroConfig a b)`
at a micro-step index `t ≥ k`. -/
theorem antihydra_bisimulation (k a b : Nat) (hrun : Antihydra.run k = some (a, b)) :
    8 ≤ a ∧ ∃ t : Nat, k ≤ t ∧ tmRun t = some (macroConfig a b) := by
  induction k generalizing a b with
  | zero =>
    simp only [Antihydra.run, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩
    exact ⟨by omega, 11, by omega, tm_preamble_11⟩
  | succ k ih =>
    simp only [Antihydra.run] at hrun
    cases hprev : Antihydra.run k with
    | none =>
      simp [hprev, Antihydra.stepOption] at hrun
    | some p =>
      rcases p with ⟨a₀, b₀⟩
      rcases ih a₀ b₀ hprev with ⟨ha₀, t₀, ht₀, htm₀⟩
      simp only [hprev, Antihydra.stepOption, Antihydra.stepHalting] at hrun
      by_cases heven : a₀ % 2 = 0
      · simp only [heven, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
        rcases hrun with ⟨rfl, rfl⟩
        rcases tm_macro_even a₀ b₀ ha₀ heven with ⟨dt, hdt, hstep⟩
        refine ⟨by unfold Antihydra.stepA; omega, t₀ + dt, by omega, ?_⟩
        unfold tmRun at htm₀ ⊢
        rw [tmIter_add _ _ _ _ htm₀]
        exact hstep
      · simp only [heven, ↓reduceIte] at hrun
        have hodd : a₀ % 2 = 1 := by omega
        cases b₀ with
        | zero =>
          simp at hrun
        | succ b' =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hrun
          rcases hrun with ⟨rfl, rfl⟩
          rcases tm_macro_odd_succ a₀ b' ha₀ hodd with ⟨dt, hdt, hstep⟩
          refine ⟨by unfold Antihydra.stepA; omega, t₀ + dt, by omega, ?_⟩
          unfold tmRun at htm₀ ⊢
          rw [tmIter_add _ _ _ _ htm₀]
          exact hstep

private theorem exists_halting_witness (n : Nat) (h : Antihydra.run n = none) :
    ∃ k a : Nat, 8 ≤ a ∧ a % 2 = 1 ∧ Antihydra.run k = some (a, 0) := by
  induction n with
  | zero =>
    simp [Antihydra.run] at h
  | succ n ih =>
    cases hprev : Antihydra.run n with
    | none =>
      exact ih hprev
    | some p =>
      rcases p with ⟨a, b⟩
      have ha8 : 8 ≤ a := (antihydra_bisimulation n a b hprev).1
      simp only [Antihydra.run, hprev, Antihydra.stepOption, Antihydra.stepHalting] at h
      by_cases heven : a % 2 = 0
      · simp [heven] at h
      · have hodd : a % 2 = 1 := by omega
        cases b with
        | zero =>
          exact ⟨n, a, ha8, hodd, hprev⟩
        | succ b' =>
          simp [heven] at h

/-- **Exact Halting Equivalence (`BB(6)` Antihydra TM ↔ `Antihydra.AntihydraConjecture`):**
The concrete 6-state, 2-symbol Turing machine `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA`
started on the all-blank tape never halts if and only if `Antihydra.AntihydraConjecture` holds. -/
theorem antihydra_tm_never_halts_iff :
    AntihydraTMNeverHalts ↔ Antihydra.AntihydraConjecture := by
  unfold Antihydra.AntihydraConjecture
  rw [← Antihydra.nonNegative_iff_neverHalts, ← Antihydra.optionNeverHalts_iff_nonNegative]
  constructor
  · intro hTM n hnone
    rcases exists_halting_witness n hnone with ⟨k, a, ha8, hodd, hrun⟩
    rcases (antihydra_bisimulation k a 0 hrun).2 with ⟨t₀, _, htm₀⟩
    rcases tm_macro_odd_halt a ha8 hodd with ⟨dt, _, hhalt⟩
    have htm_halt : tmRun (t₀ + dt) = none := by
      unfold tmRun at htm₀ ⊢
      rw [tmIter_add _ _ _ _ htm₀]
      exact hhalt
    exact hTM (t₀ + dt) htm_halt
  · intro hOpt t hnone
    cases hrun : Antihydra.run t with
    | none =>
      exact hOpt t hrun
    | some p =>
      rcases p with ⟨a, b⟩
      rcases (antihydra_bisimulation t a b hrun).2 with ⟨t', hle, htm'⟩
      have hnone' : tmRun t' = none := tmRun_none_mono hle hnone
      rw [htm'] at hnone'
      cases hnone'

end AntihydraTM
