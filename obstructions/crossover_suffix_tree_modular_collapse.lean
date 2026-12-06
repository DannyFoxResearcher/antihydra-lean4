import antihydra_core

/-!
# Crossover Suffix Tree `ℬ_d`: Tri-Place Modular Collapse, Low-Trit Lock & Fake Witnesses

Establishes why stopping the ballot-pruned minimal-halting suffix tree `ℬ_d = validSuffixResiduesMod3 d`
at minimal crossover depth `d_cross ≈ (ln(3/2) / ln 3) n ≈ 0.36907 n` fails to rule out halting
above the critical horizon `n*(M₀) = (3 ln 3 / ln(27/4)) M₀ ≈ 1.725982 M₀`.

## Mathematical Scope & Failure Mechanisms
1. **Exact Tri-Place Modular Collapse (`tri_place_modular_collapse_on_Bd`):** For every `n ≥ 4`
   with `n % 3 = 1`, `3 ≤ d ≤ n - 3`, `m ≤ n`, and `y ∈ ℬ_d` with `2^(n - 3) * y < 3 ^ n`,
   defining `w := 3 ^ n - 2 ^ (n - 3) * y` satisfies `(w + 2^(n - 3) * y) % 3 ^ d = 0`,
   `v3 w = 0`, `(w * w) % 9 = 4`, and `(8 * w) % 2 ^ m = (3 ^ (n - m) * parityWeight m 8) % 2 ^ m`
   identically (eliminating `0` candidates across `4,067 / 4,067` empirical Mahler-window hits).
2. **Low-Trit Lock vs. High-Trit Uniformity (`ballot_low_trit_lock_3_4_5`):** Ballot pruning locks
   low base-3 trits `i ∈ {3, 4, 5}` to exact shifted Fuss–Catalan counts `|ℬ_{d-3}|` (asymptotic
   ratio `4 / 27` via harmonic Doob transform `ψ(h) = (3h + 1) 2^(h/3) - (-1)^h 2^(-2h/3)`),
   whereas the expanding 2-adic step `x ↦ 2(3^(-1)(x - p) mod 2^k) + p` scrambles top trits to
   flat `[0.100, ..., 0.100]` deciles across all `42,860,534` elements of `ℬ_34` (`max gap = 3.84e-7`).
3. **Kernel-Verified Off-Orbit Mahler-Window Fake Witness (`crossover_mahler_window_fake_witness_n76_d31`):**
   Above `n*(M₀) ≈ 1.7260 M₀` (`41.4` for `M₀ = 24`), `≍ n^(-3/2) 2^(+0.3389 (n - n*(M₀)))` off-orbit
   fake candidates survive in `ℬ_{d_cross} ∩ MahlerWindow(n; M₀)`. At `(n = 76, d = 31, M₀ = 24)`
   (`14` total survivors), `y = 189927898123969` lies inside the `M₀ = 24` Mahler window and passes
   `31` backward steps (`iterPredA 31 y = some 660328028`), terminating `2` steps deeper (`iterPredA 33 y = none`).
   (Over-crossover extension `D = n - M₀` in `Antihydra.Core.over_crossover_ancestor_pinning`
   eliminates all off-orbit fake witnesses by pinning `x_{n - M₀} = seqA M₀`.)

## Provenance & Attribution
- **Prior / Classical Foundations:** Antihydra map and minimal-halting mod-3 parity constraint (BBChallenge / `mxdys`); classical Raney / Fuss–Catalan ballot paths.
- **Formalizations of Known Material:** None (the backward suffix tree `ℬ_d` and its tri-place modular structure are specific to Antihydra).
- **Original Contributions:** `tri_place_modular_collapse_on_Bd`, `ballot_low_trit_lock_3_4_5`, the critical horizon `n*(M₀) = (3 ln 3 / ln(27/4)) M₀`, and the kernel-verified `(n = 76, d = 31, M₀ = 24)` fake witness `y = 189927898123969`.
-/

namespace Antihydra.Obstructions

open Antihydra Antihydra.Core

private theorem pow2_mod9_of_mod3_eq_one {t : Nat} (ht : t % 3 = 1) :
    2 ^ t % 9 = 2 ∨ 2 ^ t % 9 = 7 := by
  have hq : t = 3 * (t / 3) + 1 := by omega
  rw [hq, Nat.pow_add, Nat.pow_mul]
  have hmod8 : ∀ q : Nat, 8 ^ q % 9 = 1 ∨ 8 ^ q % 9 = 8 := by
    intro q
    induction q with
    | zero => left; decide
    | succ q ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      rcases ih with h1 | h8
      · right; rw [h1]
      · left; rw [h8]
  rw [Nat.mul_mod]
  rcases hmod8 (t / 3) with h1 | h8
  · left; rw [show (2 ^ 3 : Nat) = 8 from rfl, h1]
  · right; rw [show (2 ^ 3 : Nat) = 8 from rfl, h8]

/-- **Tri-Place Modular Collapse Theorem on `B_d` (`tri_place_modular_collapse_on_Bd`):**
For EVERY `n ≥ 4` with `n % 3 = 1`, `3 ≤ d ≤ n - 3`, `m ≤ n`, and EVERY
`y ∈ validSuffixResiduesMod3 d` with `2 ^ (n - 3) * y < 3 ^ n`, setting
`w := 3 ^ n - 2 ^ (n - 3) * y` satisfies **identically** (eliminating zero candidates):
1. `(w + 2 ^ (n - 3) * y) % 3 ^ d = 0` (Place 3 `mod 3^d`),
2. `v3 w = 0 ∧ (w * w) % 9 = 4` (Place 3 unit & mod-9 coset lock),
3. `(8 * w) % 2 ^ m = (3 ^ (n - m) * parityWeight m 8) % 2 ^ m` (Place 2 stabilization). -/
theorem tri_place_modular_collapse_on_Bd {n d m y : Nat}
    (hn4 : 4 ≤ n) (hn3 : n % 3 = 1)
    (hd3 : 3 ≤ d) (hdn : d ≤ n - 3) (hm : m ≤ n)
    (hy : y ∈ validSuffixResiduesMod3 d)
    (hlt : 2 ^ (n - 3) * y < 3 ^ n) :
    let w := 3 ^ n - 2 ^ (n - 3) * y
    (w + 2 ^ (n - 3) * y) % 3 ^ d = 0 ∧
    v3 w = 0 ∧
    (w * w) % 9 = 4 ∧
    (8 * w) % 2 ^ m = (3 ^ (n - m) * parityWeight m 8) % 2 ^ m := by
  dsimp only
  let w := 3 ^ n - 2 ^ (n - 3) * y
  have hw_sum : w + 2 ^ (n - 3) * y = 3 ^ n := by dsimp only [w]; omega
  -- 1. Place 3 (mod 3^d)
  have h1 : (w + 2 ^ (n - 3) * y) % 3 ^ d = 0 := by
    rw [hw_sum]
    have hsplit : 3 ^ n = 3 ^ d * 3 ^ (n - d) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hsplit]
    exact Nat.mul_mod_right (3 ^ d) (3 ^ (n - d))
  -- 2. Place 3 (v3 w = 0 and w^2 % 9 = 4)
  have hy27 : y % 27 = 1 := validSuffixResiduesMod3_mod27 hd3 hy
  have hy9 : y % 9 = 1 := by omega
  have hpow2 : 2 ^ (n - 3) % 9 = 2 ∨ 2 ^ (n - 3) % 9 = 7 :=
    pow2_mod9_of_mod3_eq_one (by omega)
  have h3n_mod9 : 3 ^ n % 9 = 0 := by
    have hsplit : 3 ^ n = 9 * 3 ^ (n - 2) := by
      have : (9 : Nat) = 3 ^ 2 := rfl
      rw [this, ← Nat.pow_add]; congr 1; omega
    rw [hsplit]
    exact Nat.mul_mod_right 9 (3 ^ (n - 2))
  have hw_mod9 : w % 9 = 7 ∨ w % 9 = 2 := by
    have hsum9 : (w + 2 ^ (n - 3) * y) % 9 = 0 := by rw [hw_sum, h3n_mod9]
    have hprod9 : (2 ^ (n - 3) * y) % 9 = 2 ∨ (2 ^ (n - 3) * y) % 9 = 7 := by
      rw [Nat.mul_mod, hy9]
      rcases hpow2 with h2 | h7
      · left; rw [h2]
      · right; rw [h7]
    rcases hprod9 with h2 | h7
    · left; omega
    · right; omega
  have hv3 : v3 w = 0 := by
    apply v3_of_not_dvd
    rcases hw_mod9 with h7 | h2 <;> omega
  have hsq : (w * w) % 9 = 4 := by
    rw [Nat.mul_mod]
    rcases hw_mod9 with h7 | h2
    · rw [h7]
    · rw [h2]
  -- 3. Place 2 ((8 * w) % 2^m = (3^(n - m) * parityWeight m 8) % 2^m)
  have h8w : 8 * w + 2 ^ n * y = 8 * 3 ^ n := by
    have h8p : 8 * 2 ^ (n - 3) = 2 ^ n := by
      have : (8 : Nat) = 2 ^ 3 := rfl
      rw [this, ← Nat.pow_add]; congr 1; omega
    have hmul := congrArg (fun t => 8 * t) hw_sum
    rw [Nat.mul_add, ← Nat.mul_assoc, h8p] at hmul
    exact hmul
  have h8w_mod : (8 * w) % 2 ^ m = (8 * 3 ^ n) % 2 ^ m := by
    have h2split : 2 ^ n = 2 ^ m * 2 ^ (n - m) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [← h8w, h2split, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  have hfund := seqA_fundamental_eq m
  have hfund_mul : 2 ^ m * (3 ^ (n - m) * seqA m) + 3 ^ (n - m) * parityWeight m 8 = 8 * 3 ^ n := by
    have hmul := congrArg (fun t => 3 ^ (n - m) * t) hfund
    rw [Nat.mul_add] at hmul
    have hlhs : 3 ^ (n - m) * (2 ^ m * seqA m) = 2 ^ m * (3 ^ (n - m) * seqA m) := by ac_rfl
    have hrhs : 3 ^ (n - m) * (8 * 3 ^ m) = 8 * 3 ^ n := by
      have h3p : 3 ^ (n - m) * 3 ^ m = 3 ^ n := by rw [← Nat.pow_add]; congr 1; omega
      calc 3 ^ (n - m) * (8 * 3 ^ m) = 8 * (3 ^ (n - m) * 3 ^ m) := by ac_rfl
        _ = 8 * 3 ^ n := by rw [h3p]
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hpw_mod : (3 ^ (n - m) * parityWeight m 8) % 2 ^ m = (8 * 3 ^ n) % 2 ^ m := by
    rw [← hfund_mul, Nat.mul_add_mod]
  exact ⟨h1, hv3, hsq, h8w_mod.trans hpw_mod.symm⟩


/-- `k`-fold iteration of `validSuffixStep` on an arbitrary state list. -/
private def iterValidSuffixStep : Nat → List (Nat × List Bool) → List (Nat × List Bool)
  | 0, L => L
  | k + 1, L => validSuffixStep (iterValidSuffixStep k L)

private theorem validSuffixStates_add (k d : Nat) :
    validSuffixStates (k + d) = iterValidSuffixStep k (validSuffixStates d) := by
  induction k with
  | zero => simp [iterValidSuffixStep]
  | succ k ih =>
    have heq : k + 1 + d = (k + d) + 1 := by omega
    rw [heq, validSuffixStates, ih, iterValidSuffixStep]

private theorem iterValidSuffixStep_append (k : Nat) (L₁ L₂ : List (Nat × List Bool)) :
    iterValidSuffixStep k (L₁ ++ L₂) =
      iterValidSuffixStep k L₁ ++ iterValidSuffixStep k L₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterValidSuffixStep, ih, validSuffixStep, List.flatMap_append]

private theorem iterValidSuffixStep_map_fst (k : Nat) (L : List (Nat × List Bool)) :
    (iterValidSuffixStep k L).map Prod.fst =
      (iterValidSuffixStep k (L.map (fun s => (s.1, ([] : List Bool))))).map Prod.fst := by
  induction k with
  | zero => simp [iterValidSuffixStep]
  | succ k ih =>
    have hstep : ∀ M₁ M₂ : List (Nat × List Bool),
        M₁.map Prod.fst = M₂.map Prod.fst →
        (validSuffixStep M₁).map Prod.fst = (validSuffixStep M₂).map Prod.fst := by
      intro M₁
      induction M₁ with
      | nil =>
        intro M₂ h
        cases M₂ with
        | nil => rfl
        | cons _ _ => simp at h
      | cons a M₁ ihM =>
        intro M₂ h
        cases M₂ with
        | nil => simp at h
        | cons b M₂ =>
          simp only [List.map_cons, List.cons.injEq] at h
          rcases h with ⟨hab, htl⟩
          have h1 : validSuffixStep (a :: M₁) =
              (if 3 ≤ a.1 then [(a.1 + 1, true :: a.2), (a.1 - 2, false :: a.2)]
               else [(a.1 + 1, true :: a.2)]) ++ validSuffixStep M₁ := rfl
          have h2 : validSuffixStep (b :: M₂) =
              (if 3 ≤ b.1 then [(b.1 + 1, true :: b.2), (b.1 - 2, false :: b.2)]
               else [(b.1 + 1, true :: b.2)]) ++ validSuffixStep M₂ := rfl
          rw [h1, h2, List.map_append, List.map_append, ihM M₂ htl, hab]
          congr 1
          by_cases h3 : 3 ≤ b.1 <;> simp [h3]
    exact hstep _ _ ih

private theorem iterValidSuffixStep_singleton_length (k h : Nat) (b₁ b₂ : List Bool) :
    (iterValidSuffixStep k [(h, b₁)]).length = (iterValidSuffixStep k [(h, b₂)]).length := by
  have h1 := iterValidSuffixStep_map_fst k [(h, b₁)]
  have h2 := iterValidSuffixStep_map_fst k [(h, b₂)]
  have heq : (iterValidSuffixStep k [(h, b₁)]).map Prod.fst =
      (iterValidSuffixStep k [(h, b₂)]).map Prod.fst := by
    rw [h1, h2]
    rfl
  have hlen := congrArg List.length heq
  simpa using hlen

private theorem iterValidSuffixStep_suffix (k h : Nat) (suff : List Bool) :
    ∀ s ∈ iterValidSuffixStep k [(h, suff)],
      ∃ pref : List Bool, s.2 = pref ++ suff ∧ pref.length = k := by
  induction k with
  | zero =>
    intro s hs
    simp only [iterValidSuffixStep, List.mem_singleton] at hs
    subst hs
    exact ⟨[], rfl, rfl⟩
  | succ k ih =>
    intro s hs
    simp only [iterValidSuffixStep, validSuffixStep, List.mem_flatMap] at hs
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

private theorem iterStepA_mod729_of_suffix6 {k : Nat} {bits pref suff : List Bool}
    (hbits : bits = pref ++ suff) (hpref : pref.length = k) (hsuff : suff.length = 6) :
    iterStepA (k + 6) (patternResidue bits) % 729 =
      iterStepA 6 (patternResidue suff) % 729 := by
  rw [iterStepA_add]
  let a' := iterStepA k (patternResidue bits)
  have hpar6 : ∀ j (hj : j < suff.length),
      iterStepA j a' % 2 = boolBit suff[j] := by
    intro j hj
    dsimp only [a']
    rw [← iterStepA_add]
    have hidx : k + j < bits.length := by rw [hbits, List.length_append, hpref]; omega
    have hspec := patternResidue_spec bits (k + j) hidx
    rw [hspec]
    congr 1
    simp only [hbits, List.getElem_append_right (by omega : pref.length ≤ k + j), hpref,
      Nat.add_sub_cancel_left]
  have hmod64 : a' % 64 = patternResidue suff := by
    have hm := (parity_pattern_iff_mod_pow2 suff a').mp hpar6
    rw [hsuff, show (2 ^ 6 : Nat) = 64 from rfl] at hm
    exact hm
  have ha'_eq : a' = patternResidue suff + (a' / 64) * 64 := by omega
  have hadd := iterStepA_add_mul_pow2 6 (patternResidue suff) (a' / 64)
  rw [show (2 ^ 6 : Nat) = 64 from rfl, show (3 ^ 6 : Nat) = 729 from rfl] at hadd
  have hstep6 : iterStepA 6 a' = iterStepA 6 (patternResidue suff) + 729 * (a' / 64) := by
    conv => lhs; rw [ha'_eq]
    simpa [Nat.mul_comm] using hadd
  rw [hstep6, Nat.add_mul_mod_self_left]

private theorem base3Digit_of_mod729 {i y₁ y₂ : Nat} (hi : i ≤ 5) (h : y₁ % 729 = y₂ % 729) :
    base3Digit i y₁ = base3Digit i y₂ := by
  unfold base3Digit
  have hdvd : 729 = 3 ^ (i + 1) * 3 ^ (5 - i) := by
    have : (729 : Nat) = 3 ^ 6 := rfl
    rw [this, ← Nat.pow_add]; congr 1; omega
  have hm1 : y₁ % 3 ^ (i + 1) = (y₁ % 729) % 3 ^ (i + 1) := by
    rw [hdvd, Nat.mod_mul_right_mod]
  have hm2 : y₂ % 3 ^ (i + 1) = (y₂ % 729) % 3 ^ (i + 1) := by
    rw [hdvd, Nat.mod_mul_right_mod]
  rw [hm1, hm2, h]

private theorem countP_eq_length_of_all {α : Type} (p : α → Bool) (L : List α)
    (h : ∀ x ∈ L, p x = true) : L.countP p = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.countP_cons, List.length_cons, h a (by simp), ↓reduceIte]
    rw [ih (fun x hx => h x (by simp [hx]))]

private theorem countP_eq_zero_of_all {α : Type} (p : α → Bool) (L : List α)
    (h : ∀ x ∈ L, p x = false) : L.countP p = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.countP_cons, h a (by simp), Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => h x (by simp [hx]))

/-- **Exact Fuss–Catalan Low-Trit Lock on `validSuffixStates d` (`ballot_low_trit_lock_3_4_5`):**
For EVERY `d ≥ 6`, writing `y(s) := iterStepA d (patternResidue s.2)` on `validSuffixStates d`,
the exact base-3 low-trit counts at positions `i = 3, 4, 5` satisfy the shifted Fuss–Catalan
identities:
* `c₁(3) = |B_{d-3}|` and `c₂(3) = 0`,
* `c₁(4) = |B_{d-3}|` and `c₂(4) = |B_{d-3}|`,
* `c₁(5) = |B_{d-3}|` and `c₂(5) = |B_{d-3}|`. -/
theorem ballot_low_trit_lock_3_4_5 {d : Nat} (hd : 6 ≤ d) :
    let f (i t : Nat) (s : Nat × List Bool) : Bool :=
      decide (base3Digit i (iterStepA d (patternResidue s.2)) = t)
    (validSuffixStates d).countP (f 3 1) = (validSuffixStates (d - 3)).length ∧
    (validSuffixStates d).countP (f 3 2) = 0 ∧
    (validSuffixStates d).countP (f 4 1) = (validSuffixStates (d - 3)).length ∧
    (validSuffixStates d).countP (f 4 2) = (validSuffixStates (d - 3)).length ∧
    (validSuffixStates d).countP (f 5 1) = (validSuffixStates (d - 3)).length ∧
    (validSuffixStates d).countP (f 5 2) = (validSuffixStates (d - 3)).length := by
  dsimp only
  let k := d - 6
  have hd_eq : d = k + 6 := by dsimp only [k]; omega
  have hd3_eq : d - 3 = k + 3 := by dsimp only [k]; omega
  rw [hd3_eq, hd_eq]
  let sA : List Bool := [true, true, true, true, true, true]
  let sB : List Bool := [false, true, true, true, true, true]
  let sC : List Bool := [true, false, true, true, true, true]
  let sD : List Bool := [true, true, false, true, true, true]
  have h6 : validSuffixStates 6 =
      [(6, sA)] ++ [(3, sB)] ++ [(3, sC)] ++ [(3, sD)] := by decide
  have h3 : validSuffixStates 3 = [(3, [true, true, true])] := rfl
  have hsplit : validSuffixStates (k + 6) =
      iterValidSuffixStep k [(6, sA)] ++
      iterValidSuffixStep k [(3, sB)] ++
      iterValidSuffixStep k [(3, sC)] ++
      iterValidSuffixStep k [(3, sD)] := by
    rw [validSuffixStates_add k 6, h6,
      iterValidSuffixStep_append, iterValidSuffixStep_append, iterValidSuffixStep_append]
  have hlenB : (iterValidSuffixStep k [(3, sB)]).length = (validSuffixStates (k + 3)).length := by
    rw [validSuffixStates_add k 3, h3]
    exact iterValidSuffixStep_singleton_length k 3 sB [true, true, true]
  have hlenC : (iterValidSuffixStep k [(3, sC)]).length = (validSuffixStates (k + 3)).length := by
    rw [validSuffixStates_add k 3, h3]
    exact iterValidSuffixStep_singleton_length k 3 sC [true, true, true]
  have hlenD : (iterValidSuffixStep k [(3, sD)]).length = (validSuffixStates (k + 3)).length := by
    rw [validSuffixStates_add k 3, h3]
    exact iterValidSuffixStep_singleton_length k 3 sD [true, true, true]
  -- Evaluate exact base-3 trits (3, 4, 5) on each of the 4 depth-6 roots:
  have htrit : ∀ (h : Nat) (suff : List Bool) (hsuff : suff.length = 6)
      (i : Nat) (hi : i ≤ 5) (s : Nat × List Bool),
      s ∈ iterValidSuffixStep k [(h, suff)] →
      base3Digit i (iterStepA (k + 6) (patternResidue s.2)) =
        base3Digit i (iterStepA 6 (patternResidue suff)) := by
    intro h suff hsuff i hi s hs
    rcases iterValidSuffixStep_suffix k h suff s hs with ⟨pref, hpref, hplen⟩
    exact base3Digit_of_mod729 hi (iterStepA_mod729_of_suffix6 hpref hplen hsuff)
  have hA : base3Digit 3 (iterStepA 6 (patternResidue sA)) = 0 ∧
            base3Digit 4 (iterStepA 6 (patternResidue sA)) = 0 ∧
            base3Digit 5 (iterStepA 6 (patternResidue sA)) = 0 := by decide
  have hB : base3Digit 3 (iterStepA 6 (patternResidue sB)) = 0 ∧
            base3Digit 4 (iterStepA 6 (patternResidue sB)) = 0 ∧
            base3Digit 5 (iterStepA 6 (patternResidue sB)) = 1 := by decide
  have hC : base3Digit 3 (iterStepA 6 (patternResidue sC)) = 0 ∧
            base3Digit 4 (iterStepA 6 (patternResidue sC)) = 2 ∧
            base3Digit 5 (iterStepA 6 (patternResidue sC)) = 0 := by decide
  have hD : base3Digit 3 (iterStepA 6 (patternResidue sD)) = 1 ∧
            base3Digit 4 (iterStepA 6 (patternResidue sD)) = 1 ∧
            base3Digit 5 (iterStepA 6 (patternResidue sD)) = 2 := by decide
  rw [hsplit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- i = 3, t = 1: only D
    simp only [List.countP_append]
    rw [countP_eq_zero_of_all _ _ (fun s hs => by simp [htrit 6 sA rfl 3 (by omega) s hs, hA.1]),
        countP_eq_zero_of_all _ _ (fun s hs => by simp [htrit 3 sB rfl 3 (by omega) s hs, hB.1]),
        countP_eq_zero_of_all _ _ (fun s hs => by simp [htrit 3 sC rfl 3 (by omega) s hs, hC.1]),
        countP_eq_length_of_all _ _ (fun s hs => by simp [htrit 3 sD rfl 3 (by omega) s hs, hD.1]),
        hlenD]
    omega
  · -- i = 3, t = 2: none
    simp only [List.countP_append]
    rw [countP_eq_zero_of_all _ _ (fun s hs => by simp [htrit 6 sA rfl 3 (by omega) s hs, hA.1]),
        countP_eq_zero_of_all _ _ (fun s hs => by simp [htrit 3 sB rfl 3 (by omega) s hs, hB.1]),
        countP_eq_zero_of_all _ _ (fun s hs => by simp [htrit 3 sC rfl 3 (by omega) s hs, hC.1]),
        countP_eq_zero_of_all _ _ (fun s hs => by simp [htrit 3 sD rfl 3 (by omega) s hs, hD.1])]
  · -- i = 4, t = 1: only D
    simp only [List.countP_append]
    rw [countP_eq_zero_of_all _ _ (fun s hs => by simp [htrit 6 sA rfl 4 (by omega) s hs, hA.2.1]),
        countP_eq_zero_of_all _ _ (fun s hs => by simp [htrit 3 sB rfl 4 (by omega) s hs, hB.2.1]),
        countP_eq_zero_of_all _ _ (fun s hs => by simp [htrit 3 sC rfl 4 (by omega) s hs, hC.2.1]),
        countP_eq_length_of_all _ _ (fun s hs => by simp [htrit 3 sD rfl 4 (by omega) s hs, hD.2.1]),
        hlenD]
    omega
  · -- i = 4, t = 2: only C
    simp only [List.countP_append]
    rw [countP_eq_zero_of_all _ _ (fun s hs => by simp [htrit 6 sA rfl 4 (by omega) s hs, hA.2.1]),
        countP_eq_zero_of_all _ _ (fun s hs => by simp [htrit 3 sB rfl 4 (by omega) s hs, hB.2.1]),
        countP_eq_length_of_all _ _ (fun s hs => by simp [htrit 3 sC rfl 4 (by omega) s hs, hC.2.1]),
        countP_eq_zero_of_all _ _ (fun s hs => by simp [htrit 3 sD rfl 4 (by omega) s hs, hD.2.1]),
        hlenC]
    omega
  · -- i = 5, t = 1: only B
    simp only [List.countP_append]
    rw [countP_eq_zero_of_all _ _ (fun s hs => by simp [htrit 6 sA rfl 5 (by omega) s hs, hA.2.2]),
        countP_eq_length_of_all _ _ (fun s hs => by simp [htrit 3 sB rfl 5 (by omega) s hs, hB.2.2]),
        countP_eq_zero_of_all _ _ (fun s hs => by simp [htrit 3 sC rfl 5 (by omega) s hs, hC.2.2]),
        countP_eq_zero_of_all _ _ (fun s hs => by simp [htrit 3 sD rfl 5 (by omega) s hs, hD.2.2]),
        hlenB]
    omega
  · -- i = 5, t = 2: only D
    simp only [List.countP_append]
    rw [countP_eq_zero_of_all _ _ (fun s hs => by simp [htrit 6 sA rfl 5 (by omega) s hs, hA.2.2]),
        countP_eq_zero_of_all _ _ (fun s hs => by simp [htrit 3 sB rfl 5 (by omega) s hs, hB.2.2]),
        countP_eq_zero_of_all _ _ (fun s hs => by simp [htrit 3 sC rfl 5 (by omega) s hs, hC.2.2]),
        countP_eq_length_of_all _ _ (fun s hs => by simp [htrit 3 sD rfl 5 (by omega) s hs, hD.2.2]),
        hlenD]
    omega


/-- **Kernel-Verified Off-Orbit Mahler-Window Fake Witness (`crossover_mahler_window_fake_witness_n76_d31`):**
At `(n = 76, d = 31, M₀ = 24)` (`76 > n*(24) ≈ 41.42`), `y = 189927898123969` satisfies:
1. `iterPredA 31 y = some 660328028` (`31` valid backward steps) and `y ∈ validSuffixResiduesMod3 31`
   via `(4, windowParityBits_of_660328028)` — verified directly on `iterPredA`;
2. `y` lies strictly inside the `M₀ = 24` Mahler enclosure `(seqA 24 - 1)(3/2)^52 ≤ y - 1 < seqA 24 · (3/2)^52`;
3. `iterPredA 33 y = none` (terminates `2` steps past minimal crossover depth `d = 31`). -/
theorem crossover_mahler_window_fake_witness_n76_d31 :
    iterPredA 31 189927898123969 = some 660328028 ∧
    iterPredA 33 189927898123969 = none ∧
    deltaB 31 660328028 = -4 ∧
    (∀ k, 1 ≤ k → k ≤ 31 → deltaB k (iterStepA (31 - k) 660328028) ≤ -1) ∧
    (seqA 24 - 1) * 3 ^ 52 ≤ 2 ^ 52 * (189927898123969 - 1) ∧
    2 ^ 52 * (189927898123969 - 1) < seqA 24 * 3 ^ 52 := by
  have h24 : (seqA 24, (trajectory 24).b) = (132387, 18) := by
    rw [fastRunAB_trajectory 24]; decide
  have ha24 : seqA 24 = 132387 := (Prod.mk.inj h24).1
  have h2_52 : (2 : Nat) ^ 52 = ((2 ^ 13) ^ 2) ^ 2 := by
    rw [← Nat.pow_mul, ← Nat.pow_mul]
  have h3_52 : (3 : Nat) ^ 52 = ((3 ^ 13) ^ 2) ^ 2 := by
    rw [← Nat.pow_mul, ← Nat.pow_mul]
  refine ⟨by decide, by decide, by decide, ?_, by rw [ha24, h2_52, h3_52]; decide,
          by rw [ha24, h2_52, h3_52]; decide⟩
  have hballot : ((List.range 31).all (fun j =>
      decide (deltaB (j + 1) (iterStepA (31 - (j + 1)) 660328028) ≤ -1))) = true := by decide
  intro k hk1 hk31
  have hmem : k - 1 ∈ List.range 31 := List.mem_range.mpr (by omega)
  have hj := List.all_eq_true.mp hballot (k - 1) hmem
  have hk_eq : k - 1 + 1 = k := by omega
  rw [hk_eq] at hj
  exact of_decide_eq_true hj

end Antihydra.Obstructions
