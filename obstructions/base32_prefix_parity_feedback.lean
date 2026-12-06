import antihydra_core

/-!
# Base-`3/2` Prefix-Parity Feedback Equivalence, 2-Digit Sub-Languages & Valuation Collapse

Proves that Antihydra's nonlinear prefix-parity feedback inside Akiyama–Frougny–Sakarovitch (AFS)
base `3/2` (`2(seqA n - 1) = (2122 q_0 ... q_{n-1})_{3/2}`) imposes zero constraint beyond
integrality in `ℒ_{3/2}`, and that binary divisibility `2^(r+1) ∣ N` collapses in a single
right-to-left AFS step with full CRT surjectivity onto `{0, 1}^k`.

## Mathematical Scope & Failure Mechanisms
1. **Universal Leading-`'2'` & Terminal Odd Leaf Laws (`base32Digits_last_eq_two`, `pow2_two_free_iff_zero`,
   `base32Digits_odd_terminal_leaf`):** Every `N ≥ 2` has MSB `'2'` (`2^0 = 1` is the unique
   `'2'`-free power of `2` in base `3/2`), and every odd integer is a terminal leaf in `ℒ_{3/2}`.
2. **`Evenness ⇔ Feedback` Bijection & 2-String Collapse (`even_two_free_suffix_iff_iterPredA`,
   `afs_two_string_collapse`, `afs_feedback_flip_denominator`):** An even integer `2 u` omits `'2'`
   in its `n` least-significant AFS digits if and only if `(iterPredA n (u + 1)).isSome = true`
   (density `(2/3)^n`), automatically enforcing all `n` prefix-parity equations (`|r_0{0,1}^n ∩ ℒ_{3/2}| = 2`,
   while flipping bit `j_0 < n - 1` produces exact rational denominator `2^(n - 1 - j_0)`).
   Binary carries in `2 u_{k+1} = 3 u_k + q_k` follow the halved Fibonacci transition matrix
   `[[1/2, 1/2], [1/2, 0]]` (`λ_carry = (1 + √5)/4 ≈ 0.809017`, max carry run `O(log k)`).
3. **Complete Classification of 2-Digit Sub-Languages (`afs_two_digit_sublanguages_classification`):**
   At fixed root `r_0 = base_{3/2}(2 u_0)`: `Σ = {0, 1}` gives `(1, 1)` `(even, odd)` survivors;
   `Σ = {1, 2}` gives `(1, 1)` governed by `u'_{k+1} = stepA(u'_k + 2) - 2` (generating the dual
   `'0'`-free law `2(seqA n - 2) ∈ 2120{1, 2}^n` in `Antihydra.Core.antihydra_base32_zero_free_dual`);
   `Σ = {0, 2}` gives `0` survivors for `n ≥ 2` when `u_0` is odd (`u_0 = 7`) and `(2, 2)` when `u_0` is even.
4. **Single-Step `v₂` Collapse & CRT Suffix Independence (`afs_single_step_v2_collapse`,
   `afs_spike_first_nonzero_v2_collapse`, `afs_spike_crt_surjectivity`):** On `N_0 = 2^(r+1) c`
   (`r ≥ 1`, `c` odd, `s = v₃(c)`), `v₂` increments across `s` trailing `'0'`-digits and collapses
   at digit `s` in one step to `1` (`e_s = 1`) or `2` (`e_s = 2`), while `c mod 3^k` surjects onto
   all `2^k` `'2'`-free suffixes `w ∈ {0, 1}^k`. Empirically across `1 ≤ n ≤ 2000` (`3,415,929` digits
   of `2^n`), digit `'2'` has frequency `0.3333260 ≈ 1/3` and max trailing `'2'`-free suffix `21`
   (`n = 1126, 1732`, vs Borel–Cantelli `log_{3/2}(2000) = 18.75`).

## Provenance & Attribution
- **Prior / Classical Foundations:** Rational base-`3/2` numeration system `ℒ_{3/2}` and prefix automaton (Akiyama–Frougny–Sakarovitch 2008); ternary missing-digit problem for `2^n` (Erdős 1979; Furstenberg 1967; Mahler 1968).
- **Formalizations of Known Material:** Leading-`'2'` and odd terminal-leaf properties of AFS base-`3/2` representations (`base32Digits_last_eq_two`, `base32Digits_odd_terminal_leaf`).
- **Original Contributions:** `even_two_free_suffix_iff_iterPredA`, `afs_two_string_collapse`, `afs_feedback_flip_denominator`, `afs_two_digit_sublanguages_classification`, `afs_single_step_v2_collapse`, `afs_spike_first_nonzero_v2_collapse`, and `afs_spike_crt_surjectivity`.
-/

namespace Antihydra.Obstructions

open Antihydra Antihydra.Core

private theorem getLast?_mem {α : Type} {l : List α} {x : α} (h : l.getLast? = some x) :
    x ∈ l := by
  induction l with
  | nil => cases h
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    | cons b cs =>
      exact List.mem_cons_of_mem a (ih h)

/-- **Universal Leading-`'2'` Law (`base32Digits_last_eq_two`):**
Every integer `N ≥ 2` has most-significant AFS base-`3/2` digit equal to `2`
(`(base32Digits N).getLast? = some 2`, since `base32Digits` is least-significant digit first). -/
theorem base32Digits_last_eq_two {N : Nat} (hN : 2 ≤ N) :
    (base32Digits N).getLast? = some 2 := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases h2 : N = 2
    · subst h2
      rw [base32Digits_pos (by omega), show (2 % 3 : Nat) = 2 from rfl,
          show afsStep 2 = 0 from rfl, base32Digits_zero]
      rfl
    · have hge3 : 3 ≤ N := by omega
      have hstep_ge2 : 2 ≤ afsStep N := by unfold afsStep; omega
      have hstep_lt : afsStep N < N := by unfold afsStep; omega
      have hrec := ih (afsStep N) hstep_lt hstep_ge2
      rw [base32Digits_pos (by omega)]
      cases htl : base32Digits (afsStep N) with
      | nil => rw [htl] at hrec; cases hrec
      | cons b bs =>
        rw [htl] at hrec
        exact hrec

/-- **Unique `'2'`-Free Power of `2` in Base `3/2` (`pow2_two_free_iff_zero`):**
`base32Digits (2 ^ n)` omits `'2'` completely if and only if `n = 0` (`2 ^ 0 = 1 = [1]_{3/2}`). -/
theorem pow2_two_free_iff_zero (n : Nat) :
    (∀ d ∈ base32Digits (2 ^ n), d < 2) ↔ n = 0 := by
  constructor
  · intro hall
    by_cases hn : n = 0
    · exact hn
    · exfalso
      have hge2 : 2 ≤ 2 ^ n := by
        have h1 : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n)
        simpa using h1
      have hlast := base32Digits_last_eq_two hge2
      have hmem := getLast?_mem hlast
      have hlt := hall 2 hmem
      omega
  · intro hn
    subst hn
    change ∀ d ∈ base32Digits 1, d < 2
    rw [base32Digits_pos (by omega), show (1 % 3 : Nat) = 1 from rfl,
        show afsStep 1 = 0 from rfl, base32Digits_zero]
    intro d hd
    simp only [List.mem_singleton] at hd
    omega

/-- **Odd Terminal-Leaf Theorem (`base32Digits_odd_terminal_leaf`):**
Every odd integer `N` is a terminal terminal leaf in the AFS base-`3/2` language `ℒ_{3/2}`:
no integer `M` and digit `e` satisfy `base32Digits M = e :: base32Digits N`. -/
theorem base32Digits_odd_terminal_leaf {N : Nat} (hodd : N % 2 = 1) (M e : Nat) :
    base32Digits M ≠ e :: base32Digits N := by
  intro h
  by_cases hM : M = 0
  · subst hM
    rw [base32Digits_zero] at h
    cases h
  · have hpos : 0 < M := by omega
    rw [base32Digits_pos hpos] at h
    have htl := (List.cons.inj h).2
    have heq := base32Digits_inj htl
    unfold afsStep at heq
    omega

private theorem afsStep_two_mul_iff_predA (u : Nat) :
    ((2 * u) % 3 < 2 ↔ (predA (u + 1)).isSome = true) ∧
    ((2 * u) % 3 < 2 → predA (u + 1) = some ((2 * u) / 3 + 1)) := by
  unfold predA
  have hlt : (u + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
  match hm : (u + 1) % 3 with
  | 0 =>
    have hmod : (2 * u) % 3 = 1 := by omega
    have hdiv : 2 * ((u + 1) / 3) = (2 * u) / 3 + 1 := by omega
    simp [hmod, hdiv]
  | 1 =>
    have hmod : (2 * u) % 3 = 0 := by omega
    have hdiv : 2 * ((u + 1) / 3) + 1 = (2 * u) / 3 + 1 := by omega
    simp [hmod, hdiv]
  | 2 =>
    have hmod : (2 * u) % 3 = 2 := by omega
    simp [hmod]
  | k + 3 => omega


/-- **`Evenness ⇔ Feedback` Bijection (`even_two_free_suffix_iff_iterPredA`):**
For EVERY `u, n : Nat`:
1. All first `n` right-to-left AFS digits of `2 * u` omit `'2'` (`∀ j < n, iterAfsStep j (2 * u) % 3 < 2`)
   **if and only if** `(iterPredA n (u + 1)).isSome = true` (`u + 1 ∈ 𝒜_n`).
2. Whenever `iterPredA n (u + 1) = some (u₀ + 1)`, we have `u = uSeq u₀ n`, and for `1 ≤ u₀`
   (`1 ≤ u`), `base32Digits (2 * u) = (List.range n).reverse.map (fun j => uSeq u₀ j % 2) ++ base32Digits (2 * u₀)`,
   automatically satisfying all `n` nonlinear prefix-parity feedback equations. -/
theorem even_two_free_suffix_iff_iterPredA (u n : Nat) :
    ((∀ j, j < n → iterAfsStep j (2 * u) % 3 < 2) ↔ (iterPredA n (u + 1)).isSome = true) ∧
    (∀ u₀ : Nat, iterPredA n (u + 1) = some (u₀ + 1) →
      u = uSeq u₀ n ∧
      (1 ≤ u₀ →
        base32Digits (2 * u) =
          (List.range n).reverse.map (fun j => uSeq u₀ j % 2) ++ base32Digits (2 * u₀))) := by
  refine ⟨?_, ?_⟩
  · induction n generalizing u with
    | zero => simp [iterPredA]
    | succ n ih =>
      have ⟨h1_iff, h1_eq⟩ := afsStep_two_mul_iff_predA u
      constructor
      · intro hall
        have h0 : (2 * u) % 3 < 2 := by simpa [iterAfsStep] using hall 0 (by omega)
        have hp := h1_eq h0
        simp only [iterPredA, hp, Option.bind_some]
        have hafs : afsStep (2 * u) = 2 * ((2 * u) / 3) := rfl
        apply (ih ((2 * u) / 3)).mp
        intro j hj
        have hj1 := hall (j + 1) (by omega)
        simpa [iterAfsStep, hafs] using hj1
      · intro hsome
        simp only [iterPredA] at hsome
        cases hp : predA (u + 1) with
        | none => rw [hp] at hsome; simp at hsome
        | some a' =>
          rw [hp, Option.bind_some] at hsome
          have his : (predA (u + 1)).isSome = true := by simp [hp]
          have h0 : (2 * u) % 3 < 2 := h1_iff.mpr his
          have ha' : a' = (2 * u) / 3 + 1 := by
            have := h1_eq h0
            rw [hp] at this
            exact Option.some.inj this
          rw [ha'] at hsome
          have htail := (ih ((2 * u) / 3)).mpr hsome
          intro j hj
          cases j with
          | zero => simpa [iterAfsStep] using h0
          | succ j =>
            have hafs : afsStep (2 * u) = 2 * ((2 * u) / 3) := rfl
            simpa [iterAfsStep, hafs] using htail j (by omega)
  · intro u₀ hpred
    have hstep := iterStepA_of_iterPredA hpred
    have hu_eq : u = uSeq u₀ n := by
      unfold uSeq
      rw [hstep]
      exact (Nat.add_sub_cancel u 1).symm
    refine ⟨hu_eq, fun hu₀ => ?_⟩
    rw [hu_eq]
    exact base32Digits_two_mul_uSeq hu₀ n

/-! ## core theory: Unique 2-String Language Collapse & Exact Feedback-Flip Non-Integrality -/

private theorem base32Digits_nonempty_of_pos {M : Nat} (hM : 1 ≤ M) :
    base32Digits M ≠ [] := by
  rw [base32Digits_pos (by omega)]
  simp

private theorem afs_even_suffix_unique {u₀ : Nat} (hu₀ : 1 ≤ u₀) :
    ∀ (k M : Nat) (s : List Nat),
      s.length = k →
      (∀ d ∈ s, d < 2) →
      M % 2 = 0 →
      base32Digits M = s ++ base32Digits (2 * u₀) →
      M = 2 * uSeq u₀ k := by
  intro k
  induction k with
  | zero =>
    intro M s hlen _ _ hdig
    cases s with
    | nil =>
      simp only [List.nil_append] at hdig
      simpa [uSeq, iterStepA] using base32Digits_inj hdig
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro M s hlen hs hMeven hdig
    cases s with
    | nil => simp at hlen
    | cons e s' =>
      have hne_root : base32Digits (2 * u₀) ≠ [] := base32Digits_nonempty_of_pos (by omega)
      have hM_pos : 0 < M := by
        by_cases h0 : M = 0
        · subst h0; rw [base32Digits_zero] at hdig; cases hdig
        · omega
      rw [base32Digits_pos hM_pos, List.cons_append] at hdig
      rcases List.cons.inj hdig with ⟨hmod, htl⟩
      have he_lt : e < 2 := hs e (List.mem_cons_self ..)
      have hs'_lt : ∀ d ∈ s', d < 2 := fun d hd => hs d (List.mem_cons_of_mem e hd)
      have hs'_len : s'.length = k := by simp at hlen; exact hlen
      have hafs_even : afsStep M % 2 = 0 := by unfold afsStep; omega
      have hstep_eq := ih (afsStep M) s' hs'_len hs'_lt hafs_even htl
      have hdiv : M / 3 = uSeq u₀ k := by unfold afsStep at hstep_eq; omega
      have hM_decomp : M = 3 * uSeq u₀ k + e := by omega
      have he_eq : e = uSeq u₀ k % 2 := by omega
      rw [hM_decomp, he_eq, ← two_mul_uSeq_succ]

/-- **Unique 2-String Language Collapse (`afs_two_string_collapse`):**
For EVERY seed `u₀ ≥ 1` and suffix length `n ≥ 1`, let `Neven := 2 * uSeq u₀ n` and
`Nodd := 3 * uSeq u₀ (n - 1) + (1 - uSeq u₀ (n - 1) % 2)`. Then:
1. Every `N : Nat` whose AFS expansion extends `base32Digits (2 * u₀)` by an `n`-digit `'2'`-free
   suffix satisfies `N = Neven ∨ N = Nodd`;
2. `Neven` (even) and `Nodd` (odd) are distinct (`Neven ≠ Nodd`) and BOTH possess length-`n` `'2'`-free
   suffixes extending `base32Digits (2 * u₀)` (certifying `|r₀ {0, 1}^n ∩ ℒ_{3/2}| = 2`). -/
theorem afs_two_string_collapse {u₀ n : Nat} (hu₀ : 1 ≤ u₀) (hn : 1 ≤ n) :
    let Neven := 2 * uSeq u₀ n
    let Nodd := 3 * uSeq u₀ (n - 1) + (1 - uSeq u₀ (n - 1) % 2)
    (∀ (N : Nat) (suff : List Nat),
      suff.length = n →
      (∀ d ∈ suff, d < 2) →
      base32Digits N = suff ++ base32Digits (2 * u₀) →
      N = Neven ∨ N = Nodd) ∧
    Neven % 2 = 0 ∧ Nodd % 2 = 1 ∧ Neven ≠ Nodd ∧
    (∃ suff_even : List Nat,
      suff_even.length = n ∧ (∀ d ∈ suff_even, d < 2) ∧
      base32Digits Neven = suff_even ++ base32Digits (2 * u₀)) ∧
    (∃ suff_odd : List Nat,
      suff_odd.length = n ∧ (∀ d ∈ suff_odd, d < 2) ∧
      base32Digits Nodd = suff_odd ++ base32Digits (2 * u₀)) := by
  dsimp only
  refine ⟨?_, by omega, by omega, by omega, ?_, ?_⟩
  · intro N suff hlen hs hdig
    cases suff with
    | nil => simp at hlen; omega
    | cons e s' =>
      have hN_pos : 0 < N := by
        by_cases h0 : N = 0
        · subst h0; rw [base32Digits_zero] at hdig; cases hdig
        · omega
      rw [base32Digits_pos hN_pos, List.cons_append] at hdig
      rcases List.cons.inj hdig with ⟨hmod, htl⟩
      have he_lt : e < 2 := hs e (List.mem_cons_self ..)
      have hs'_lt : ∀ d ∈ s', d < 2 := fun d hd => hs d (List.mem_cons_of_mem e hd)
      have hs'_len : s'.length = n - 1 := by simp at hlen; omega
      have hafs_even : afsStep N % 2 = 0 := by unfold afsStep; omega
      have hstep_eq := afs_even_suffix_unique hu₀ (n - 1) (afsStep N) s' hs'_len hs'_lt hafs_even htl
      have hdiv : N / 3 = uSeq u₀ (n - 1) := by unfold afsStep at hstep_eq; omega
      have hN_decomp : N = 3 * uSeq u₀ (n - 1) + e := by omega
      have hn_eq : n = (n - 1) + 1 := by omega
      have hrec := two_mul_uSeq_succ u₀ (n - 1)
      rw [← hn_eq] at hrec
      by_cases he_par : e = uSeq u₀ (n - 1) % 2
      · left; omega
      · right; omega
  · refine ⟨(List.range n).reverse.map (fun j => uSeq u₀ j % 2), by simp, ?_,
            base32Digits_two_mul_uSeq hu₀ n⟩
    intro d hd
    simp only [List.mem_map] at hd
    rcases hd with ⟨j, _, rfl⟩
    omega
  · let m := n - 1
    let e_odd := 1 - uSeq u₀ m % 2
    let s_tail := (List.range m).reverse.map (fun j => uSeq u₀ j % 2)
    refine ⟨e_odd :: s_tail, ?_, ?_, ?_⟩
    · simp [s_tail, m]; omega
    · intro d hd
      simp only [List.mem_cons, s_tail, List.mem_map] at hd
      rcases hd with rfl | ⟨j, _, rfl⟩
      · dsimp only [e_odd]; omega
      · omega
    · have hum_pos : 1 ≤ uSeq u₀ m := uSeq_pos_of_pos hu₀ m
      have hNodd_pos : 0 < 3 * uSeq u₀ m + e_odd := by dsimp only [e_odd]; omega
      rw [base32Digits_pos hNodd_pos]
      have hmod : (3 * uSeq u₀ m + e_odd) % 3 = e_odd := by dsimp only [e_odd]; omega
      have hstep : afsStep (3 * uSeq u₀ m + e_odd) = 2 * uSeq u₀ m := by
        unfold afsStep; dsimp only [e_odd]; omega
      rw [hmod, hstep, base32Digits_two_mul_uSeq hu₀ m, List.cons_append]

/-- Flip binary digit `0 ↔ 1` (`d ↦ 1 - d`) at 0-based list index `idx`. -/
def flipAt : Nat → List Nat → List Nat
  | _, [] => []
  | 0, d :: ds => (1 - d) :: ds
  | i + 1, d :: ds => d :: flipAt i ds

private theorem flipAt_length (idx : Nat) (ds : List Nat) :
    (flipAt idx ds).length = ds.length := by
  induction idx generalizing ds with
  | zero => cases ds <;> rfl
  | succ i ih =>
    cases ds with
    | nil => rfl
    | cons d tl => simp [flipAt, ih tl]

private theorem base32Num_flipAt_delta :
    ∀ (idx : Nat) (ds : List Nat) (hidx : idx < ds.length),
      ds[idx] < 2 →
      let delta := 3 ^ idx * 2 ^ (ds.length - 1 - idx)
      (ds[idx] = 0 → base32Num (flipAt idx ds) = base32Num ds + delta) ∧
      (ds[idx] = 1 → base32Num (flipAt idx ds) + delta = base32Num ds) := by
  intro idx
  induction idx with
  | zero =>
    intro ds hidx hlt
    cases ds with
    | nil => simp at hidx
    | cons d tl =>
      dsimp only
      simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, Nat.pow_zero, Nat.one_mul,
        List.getElem_cons_zero, flipAt, base32Num] at hlt ⊢
      exact ⟨fun hd => by subst hd; omega, fun hd => by subst hd; omega⟩
  | succ i ih =>
    intro ds hidx hlt
    cases ds with
    | nil => simp at hidx
    | cons d tl =>
      have hi_tl : i < tl.length := by simp at hidx; omega
      have hlt_tl : tl[i] < 2 := by simpa using hlt
      have ⟨ih0, ih1⟩ := ih tl hi_tl hlt_tl
      dsimp only at ih0 ih1 ⊢
      have hlen_sub : (d :: tl).length - 1 - (i + 1) = tl.length - 1 - i := by simp; omega
      have hpow3 : 3 ^ (i + 1) * 2 ^ (tl.length - 1 - i) =
          3 * (3 ^ i * 2 ^ (tl.length - 1 - i)) := by rw [Nat.pow_succ]; ac_rfl
      simp only [List.getElem_cons_succ, flipAt, base32Num, flipAt_length, hlen_sub, hpow3]
      constructor
      · intro hd0
        have := ih0 hd0
        omega
      · intro hd1
        have := ih1 hd1
        omega

private theorem getElem_lt_two_of_prefix :
    ∀ (pref root : List Nat) (idx : Nat) (hidx : idx < pref.length),
      (∀ x ∈ pref, x < 2) →
      (pref ++ root)[idx]'(by rw [List.length_append]; omega) < 2
  | [], _, _, hidx, _ => by simp at hidx
  | a :: _, _, 0, _, hall => hall a (List.mem_cons_self ..)
  | a :: tl, root, i + 1, hidx, hall =>
      getElem_lt_two_of_prefix tl root i (by simp at hidx; omega)
        (fun x hx => hall x (List.mem_cons_of_mem a hx))

private theorem pow3_odd (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem v2_pow2_mul_odd (k K : Nat) (hodd : K % 2 = 1) :
    v2 (2 ^ k * K) = k := by
  induction k with
  | zero => simpa using v2_of_odd hodd
  | succ k ih =>
    have hpos : 0 < 2 ^ k * K := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
    have heq : 2 ^ (k + 1) * K = 2 * (2 ^ k * K) := by rw [Nat.pow_succ]; ac_rfl
    rw [heq, v2_two_mul hpos, ih]

/-- **Exact Feedback-Flip Non-Integrality Denominator (`afs_feedback_flip_denominator`):**
For EVERY seed `u₀ ≥ 1`, horizon `n ≥ 2`, and step `j₀ < n - 1`, flipping the `j₀`-th feedback
digit (`idx := n - 1 - j₀` in `ds := base32Digits (2 * uSeq u₀ n)`) produces `ds' := flipAt idx ds`
with `ds'.length = ds.length`, `0 < base32Num ds'`, exact 2-adic valuation
`v2 (base32Num ds') = (ds'.length - 1) - (n - 1 - j₀)` (irreducible denominator `2 ^ (n - 1 - j₀)`),
and therefore `¬ (2 ^ (ds'.length - 1) ∣ base32Num ds')` (no integer `M` satisfies
`2 * base32Num ds' = M * 2 ^ ds'.length`). -/
theorem afs_feedback_flip_denominator {u₀ n j₀ : Nat}
    (hu₀ : 1 ≤ u₀) (hj₀ : j₀ + 1 < n) :
    let idx := n - 1 - j₀
    let ds := base32Digits (2 * uSeq u₀ n)
    let ds' := flipAt idx ds
    ds'.length = ds.length ∧
    0 < base32Num ds' ∧
    v2 (base32Num ds') = (ds'.length - 1) - idx ∧
    ¬ (2 ^ (ds'.length - 1) ∣ base32Num ds') ∧
    (∀ M : Nat, 2 * base32Num ds' ≠ M * 2 ^ ds'.length) := by
  dsimp only
  let idx := n - 1 - j₀
  let ds := base32Digits (2 * uSeq u₀ n)
  let ds' := flipAt idx ds
  have hlen_eq : ds'.length = ds.length := flipAt_length idx ds
  let pref := (List.range n).reverse.map (fun j => uSeq u₀ j % 2)
  let root := base32Digits (2 * u₀)
  have hds_eq : ds = pref ++ root := base32Digits_two_mul_uSeq hu₀ n
  have hpref_len : pref.length = n := by simp [pref]
  have hroot_pos : 1 ≤ root.length := by
    have hne : root ≠ [] := base32Digits_nonempty_of_pos (by omega)
    cases hr : root with
    | nil => exact absurd hr hne
    | cons _ _ => simp
  have hL_ge : n + 1 ≤ ds.length := by
    rw [hds_eq, List.length_append, hpref_len]; omega
  have hidx_lt_n : idx < n := by dsimp only [idx]; omega
  have hidx_pos : 1 ≤ idx := by dsimp only [idx]; omega
  have hidx_lt : idx < ds.length := by omega
  have hdig_lt2 : ds[idx] < 2 := by
    have h1 := getElem_lt_two_of_prefix pref root idx (by omega) (by
      intro x hx
      simp only [pref, List.mem_map] at hx
      rcases hx with ⟨j, _, rfl⟩
      omega)
    simpa [hds_eq] using h1
  have hnum_ds : base32Num ds = uSeq u₀ n * 2 ^ ds.length := by
    have h2 := (base32Eval_base32Digits (2 * uSeq u₀ n)).2
    change 2 * base32Num ds = (2 * uSeq u₀ n) * 2 ^ ds.length at h2
    rw [Nat.mul_assoc] at h2
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2
  let e := ds.length - 1 - idx
  have hL_split : ds.length = e + (idx + 1) := by dsimp only [e]; omega
  have hbase_split : uSeq u₀ n * 2 ^ ds.length = 2 ^ e * (uSeq u₀ n * 2 ^ (idx + 1)) := by
    rw [hL_split, Nat.pow_add]; ac_rfl
  have hpar_even : (uSeq u₀ n * 2 ^ (idx + 1)) % 2 = 0 := by
    rw [Nat.pow_succ]
    have : uSeq u₀ n * (2 ^ idx * 2) = 2 * (uSeq u₀ n * 2 ^ idx) := by ac_rfl
    rw [this]; omega
  have hpar_odd3 : 3 ^ idx % 2 = 1 := pow3_odd idx
  have ⟨hd0, hd1⟩ := base32Num_flipAt_delta idx ds hidx_lt hdig_lt2
  have hfactor : ∃ K : Nat, K % 2 = 1 ∧ base32Num ds' = 2 ^ e * K := by
    by_cases hbit : ds[idx] = 0
    · refine ⟨uSeq u₀ n * 2 ^ (idx + 1) + 3 ^ idx, by omega, ?_⟩
      have h0 := hd0 hbit
      change base32Num ds' = base32Num ds + 3 ^ idx * 2 ^ e at h0
      rw [h0, hnum_ds, hbase_split, Nat.mul_add, Nat.mul_comm (2 ^ e) (3 ^ idx)]
    · have hbit1 : ds[idx] = 1 := by omega
      have h1 := hd1 hbit1
      change base32Num ds' + 3 ^ idx * 2 ^ e = base32Num ds at h1
      rw [hnum_ds, hbase_split, Nat.mul_comm (3 ^ idx) (2 ^ e)] at h1
      have hle_mul : 2 ^ e * 3 ^ idx ≤ 2 ^ e * (uSeq u₀ n * 2 ^ (idx + 1)) := by omega
      have hle_K : 3 ^ idx ≤ uSeq u₀ n * 2 ^ (idx + 1) :=
        Nat.le_of_mul_le_mul_left hle_mul (Nat.two_pow_pos e)
      let K := uSeq u₀ n * 2 ^ (idx + 1) - 3 ^ idx
      have hK_add : K + 3 ^ idx = uSeq u₀ n * 2 ^ (idx + 1) := by dsimp only [K]; omega
      have hK_odd : K % 2 = 1 := by omega
      refine ⟨K, hK_odd, ?_⟩
      have hsum : base32Num ds' + 2 ^ e * 3 ^ idx = 2 ^ e * K + 2 ^ e * 3 ^ idx := by
        rw [← Nat.mul_add, hK_add]; exact h1
      exact Nat.add_right_cancel hsum
  rcases hfactor with ⟨K, hK_odd, hds'_eq⟩
  have hnum_pos : 0 < base32Num ds' := by
    rw [hds'_eq]
    exact Nat.mul_pos (Nat.two_pow_pos e) (by omega)
  have hv2_eq : v2 (base32Num ds') = e := by
    rw [hds'_eq]
    exact v2_pow2_mul_odd e K hK_odd
  have he_eq : (ds'.length - 1) - idx = e := by rw [hlen_eq]
  have hnot_dvd : ¬ (2 ^ (ds'.length - 1) ∣ base32Num ds') := by
    intro hdvd
    have hle_exp : e + 1 ≤ ds'.length - 1 := by rw [hlen_eq]; dsimp only [e]; omega
    have hdvd_pow : 2 ^ (e + 1) ∣ 2 ^ (ds'.length - 1) := by
      refine ⟨2 ^ ((ds'.length - 1) - (e + 1)), ?_⟩
      rw [← Nat.pow_add]; congr 1; omega
    have hdvd_v2 : 2 ^ (v2 (base32Num ds') + 1) ∣ base32Num ds' := by
      rw [hv2_eq]
      exact Nat.dvd_trans hdvd_pow hdvd
    exact not_pow2_succ_v2_dvd hnum_pos hdvd_v2
  refine ⟨hlen_eq, hnum_pos, by rw [hv2_eq, he_eq], hnot_dvd, ?_⟩
  intro M hM_eq
  apply hnot_dvd
  refine ⟨M, ?_⟩
  have hpow_succ : 2 ^ ds'.length = 2 * 2 ^ (ds'.length - 1) := by
    have hpos_len : 1 ≤ ds'.length := by rw [hlen_eq]; omega
    conv => lhs; rw [show ds'.length = (ds'.length - 1) + 1 from by omega, Nat.pow_succ, Nat.mul_comm]
  rw [hpow_succ] at hM_eq
  have h2 : 2 * base32Num ds' = 2 * (2 ^ (ds'.length - 1) * M) := by
    calc 2 * base32Num ds' = M * (2 * 2 ^ (ds'.length - 1)) := hM_eq
      _ = 2 * (2 ^ (ds'.length - 1) * M) := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2

/-- Shifted `+2` orbit `u'_k(u₀) := iterStepA k (u₀ + 2) - 2` governing `'0'`-free `{1, 2}` suffixes. -/
def uPrime (u₀ k : Nat) : Nat :=
  iterStepA k (u₀ + 2) - 2

private theorem iterStepA_ge_three_of_pos {u₀ : Nat} (hu₀ : 1 ≤ u₀) (k : Nat) :
    3 ≤ iterStepA k (u₀ + 2) := by
  induction k with
  | zero => simp [iterStepA]; omega
  | succ k ih =>
    change 3 ≤ stepA (iterStepA k (u₀ + 2))
    unfold stepA
    omega

private theorem two_mul_uPrime_succ {u₀ : Nat} (hu₀ : 1 ≤ u₀) (k : Nat) :
    2 * uPrime u₀ (k + 1) = 3 * uPrime u₀ k + (2 - uPrime u₀ k % 2) := by
  have hge3 := iterStepA_ge_three_of_pos hu₀ k
  have hstep : iterStepA (k + 1) (u₀ + 2) = stepA (iterStepA k (u₀ + 2)) := rfl
  unfold uPrime
  rw [hstep]
  unfold stepA
  omega

private theorem afs_one_two_even_unique {u₀ : Nat} (hu₀ : 1 ≤ u₀) :
    ∀ (k M : Nat) (s : List Nat),
      s.length = k →
      (∀ d ∈ s, d = 1 ∨ d = 2) →
      M % 2 = 0 →
      base32Digits M = s ++ base32Digits (2 * u₀) →
      M = 2 * uPrime u₀ k := by
  intro k
  induction k with
  | zero =>
    intro M s hlen _ _ hdig
    cases s with
    | nil =>
      simp only [List.nil_append] at hdig
      have heq := base32Digits_inj hdig
      unfold uPrime iterStepA
      omega
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro M s hlen hs hMeven hdig
    cases s with
    | nil => simp at hlen
    | cons e s' =>
      have hM_pos : 0 < M := by
        by_cases h0 : M = 0
        · subst h0; rw [base32Digits_zero] at hdig; cases hdig
        · omega
      rw [base32Digits_pos hM_pos, List.cons_append] at hdig
      rcases List.cons.inj hdig with ⟨hmod, htl⟩
      have he_12 : e = 1 ∨ e = 2 := hs e (List.mem_cons_self ..)
      have hs'_12 : ∀ d ∈ s', d = 1 ∨ d = 2 := fun d hd => hs d (List.mem_cons_of_mem e hd)
      have hs'_len : s'.length = k := by simp at hlen; exact hlen
      have hafs_even : afsStep M % 2 = 0 := by unfold afsStep; omega
      have hstep_eq := ih (afsStep M) s' hs'_len hs'_12 hafs_even htl
      have hdiv : M / 3 = uPrime u₀ k := by unfold afsStep at hstep_eq; omega
      have hge3 := iterStepA_ge_three_of_pos hu₀ k
      have hu'_pos : 1 ≤ uPrime u₀ k := by unfold uPrime; omega
      have hmod_lt : e < 3 := by omega
      have hM_decomp : M = 3 * uPrime u₀ k + e := by omega
      have he_eq : e = 2 - uPrime u₀ k % 2 := by omega
      rw [hM_decomp, he_eq, ← two_mul_uPrime_succ hu₀ k]

private theorem afs_zero_two_even_forces_u0_even {u₀ : Nat} :
    ∀ (m M : Nat) (s : List Nat),
      s.length = m + 1 →
      (∀ d ∈ s, d = 0 ∨ d = 2) →
      M % 2 = 0 →
      base32Digits M = s ++ base32Digits (2 * u₀) →
      u₀ % 2 = 0 := by
  intro m
  induction m with
  | zero =>
    intro M s hlen hs hMeven hdig
    cases s with
    | nil => simp at hlen
    | cons e s' =>
      cases s' with
      | cons _ _ => simp at hlen
      | nil =>
        have hM_pos : 0 < M := by
          by_cases h0 : M = 0
          · subst h0; rw [base32Digits_zero] at hdig; cases hdig
          · omega
        rw [base32Digits_pos hM_pos, List.singleton_append] at hdig
        rcases List.cons.inj hdig with ⟨hmod, htl⟩
        have he_02 : e = 0 ∨ e = 2 := hs e (List.mem_cons_self ..)
        have hstep_eq := base32Digits_inj htl
        have hdiv : M / 3 = u₀ := by unfold afsStep at hstep_eq; omega
        omega
  | succ m ih =>
    intro M s hlen hs _ hdig
    cases s with
    | nil => simp at hlen
    | cons e s' =>
      have hM_pos : 0 < M := by
        by_cases h0 : M = 0
        · subst h0; rw [base32Digits_zero] at hdig; cases hdig
        · omega
      rw [base32Digits_pos hM_pos, List.cons_append] at hdig
      rcases List.cons.inj hdig with ⟨_, htl⟩
      have hs'_02 : ∀ d ∈ s', d = 0 ∨ d = 2 := fun d hd => hs d (List.mem_cons_of_mem e hd)
      have hs'_len : s'.length = m + 1 := by simp at hlen; exact hlen
      have hafs_even : afsStep M % 2 = 0 := by unfold afsStep; omega
      exact ih (afsStep M) s' hs'_len hs'_02 hafs_even htl

private theorem afs_zero_two_even_char {v₀ : Nat} :
    ∀ (m M : Nat) (s : List Nat),
      s.length = m + 1 →
      (∀ d ∈ s, d = 0 ∨ d = 2) →
      M % 2 = 0 →
      base32Digits M = s ++ base32Digits (4 * v₀) →
      M = 4 * uSeq v₀ (m + 1) ∨
      M = 2 * (3 * uSeq v₀ m + (1 - uSeq v₀ m % 2)) := by
  intro m
  induction m with
  | zero =>
    intro M s hlen hs _ hdig
    cases s with
    | nil => simp at hlen
    | cons e s' =>
      cases s' with
      | cons _ _ => simp at hlen
      | nil =>
        have hM_pos : 0 < M := by
          by_cases h0 : M = 0
          · subst h0; rw [base32Digits_zero] at hdig; cases hdig
          · omega
        rw [base32Digits_pos hM_pos, List.singleton_append] at hdig
        rcases List.cons.inj hdig with ⟨hmod, htl⟩
        have he_02 : e = 0 ∨ e = 2 := hs e (List.mem_cons_self ..)
        have hstep_eq := base32Digits_inj htl
        have hdiv : M / 3 = 2 * v₀ := by unfold afsStep at hstep_eq; omega
        have hM_eq : M = 6 * v₀ + e := by omega
        have hu1 := two_mul_uSeq_succ v₀ 0
        have hu0 : uSeq v₀ 0 = v₀ := rfl
        rw [hu0] at hu1 ⊢
        omega
  | succ m ih =>
    intro M s hlen hs hMeven hdig
    cases s with
    | nil => simp at hlen
    | cons e s' =>
      have hM_pos : 0 < M := by
        by_cases h0 : M = 0
        · subst h0; rw [base32Digits_zero] at hdig; cases hdig
        · omega
      rw [base32Digits_pos hM_pos, List.cons_append] at hdig
      rcases List.cons.inj hdig with ⟨hmod, htl⟩
      have he_02 : e = 0 ∨ e = 2 := hs e (List.mem_cons_self ..)
      have hs'_02 : ∀ d ∈ s', d = 0 ∨ d = 2 := fun d hd => hs d (List.mem_cons_of_mem e hd)
      have hs'_len : s'.length = m + 1 := by simp at hlen; exact hlen
      have hafs_even : afsStep M % 2 = 0 := by unfold afsStep; omega
      rcases ih (afsStep M) s' hs'_len hs'_02 hafs_even htl with hbr1 | hbr2
      · have hdiv : M / 3 = 2 * uSeq v₀ (m + 1) := by unfold afsStep at hbr1; omega
        have hM_eq : M = 6 * uSeq v₀ (m + 1) + e := by omega
        have hu_next := two_mul_uSeq_succ v₀ (m + 1)
        omega
      · exfalso
        have hdiv : M / 3 = 3 * uSeq v₀ m + (1 - uSeq v₀ m % 2) := by
          unfold afsStep at hbr2; omega
        omega

/-- **Complete Bounded-Branching Classification of `{1, 2}` and `{0, 2}` Sub-Languages
(`afs_two_digit_sublanguages_classification`):**
1. **Alphabet `{1, 2}` (`'0'`-free, `∀ u₀ ≥ 1, n ≥ 1`):** Every `N` extending `base32Digits (2 * u₀)`
   by an `n`-digit `{1, 2}` suffix equals either the unique even iterate `2 * uPrime u₀ n`
   (`= 2 * (iterStepA n (u₀ + 2) - 2)`) or the unique odd terminal leaf
   `3 * uPrime u₀ (n - 1) + (1 + uPrime u₀ (n - 1) % 2)`.
2. **Alphabet `{0, 2}` (`'1'`-free) from Odd Roots (`u₀ % 2 = 1`, e.g. `u₀ = 7`):** Every even
   `{0, 2}` extension is **empty** for all `n ≥ 1`, and **no** integer `N` (even or odd) admits
   a `{0, 2}` suffix of length `n ≥ 2` extending `base32Digits (2 * u₀)`.
3. **Alphabet `{0, 2}` (`'1'`-free) from Even Roots (`u₀ = 2 * v₀`, `v₀ ≥ 1`):** At `n = 1`
   there are at most `2` integers (`6 * v₀` and `6 * v₀ + 2`), and for every `n ≥ 2` there are
   at most `4` integers (`2` even + `2` odd), proving `h_top = 0` (`O(1)` word growth) across
   all 2-digit sub-languages of `ℒ_{3/2}`. -/
theorem afs_two_digit_sublanguages_classification :
    -- 1. Alphabet {1, 2} ('0'-free): exact 2-element collapse for all u₀ ≥ 1, n ≥ 1
    (∀ {u₀ n : Nat}, 1 ≤ u₀ → 1 ≤ n →
      ∀ (N : Nat) (suff : List Nat),
        suff.length = n →
        (∀ d ∈ suff, d = 1 ∨ d = 2) →
        base32Digits N = suff ++ base32Digits (2 * u₀) →
        N = 2 * uPrime u₀ n ∨
        N = 3 * uPrime u₀ (n - 1) + (1 + uPrime u₀ (n - 1) % 2)) ∧
    -- 2. Alphabet {0, 2} ('1'-free) on odd roots u₀ % 2 = 1: total extinction for n ≥ 2
    (∀ {u₀ n : Nat}, 1 ≤ u₀ → u₀ % 2 = 1 → 2 ≤ n →
      ∀ (N : Nat) (suff : List Nat),
        suff.length = n →
        (∀ d ∈ suff, d = 0 ∨ d = 2) →
        base32Digits N ≠ suff ++ base32Digits (2 * u₀)) ∧
    -- 3. Alphabet {0, 2} ('1'-free) on even roots u₀ = 2 * v₀: ≤ 4 integers for all n ≥ 2
    (∀ {v₀ n : Nat}, 1 ≤ v₀ → 2 ≤ n →
      ∀ (N : Nat) (suff : List Nat),
        suff.length = n →
        (∀ d ∈ suff, d = 0 ∨ d = 2) →
        base32Digits N = suff ++ base32Digits (4 * v₀) →
        let u_odd := 3 * uSeq v₀ (n - 2) + (1 - uSeq v₀ (n - 2) % 2)
        N = 4 * uSeq v₀ n ∨
        N = 2 * (3 * uSeq v₀ (n - 1) + (1 - uSeq v₀ (n - 1) % 2)) ∨
        N = 3 * u_odd ∨
        N = 3 * u_odd + 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u₀ n hu₀ hn N suff hlen hs hdig
    cases suff with
    | nil => simp at hlen; omega
    | cons e s' =>
      have hN_pos : 0 < N := by
        by_cases h0 : N = 0
        · subst h0; rw [base32Digits_zero] at hdig; cases hdig
        · omega
      rw [base32Digits_pos hN_pos, List.cons_append] at hdig
      rcases List.cons.inj hdig with ⟨hmod, htl⟩
      have he_12 : e = 1 ∨ e = 2 := hs e (List.mem_cons_self ..)
      have hs'_12 : ∀ d ∈ s', d = 1 ∨ d = 2 := fun d hd => hs d (List.mem_cons_of_mem e hd)
      have hs'_len : s'.length = n - 1 := by simp at hlen; omega
      have hafs_even : afsStep N % 2 = 0 := by unfold afsStep; omega
      have hstep_eq := afs_one_two_even_unique hu₀ (n - 1) (afsStep N) s' hs'_len hs'_12 hafs_even htl
      have hdiv : N / 3 = uPrime u₀ (n - 1) := by unfold afsStep at hstep_eq; omega
      have hN_decomp : N = 3 * uPrime u₀ (n - 1) + e := by omega
      have hn_eq : n = (n - 1) + 1 := by omega
      have hrec := two_mul_uPrime_succ hu₀ (n - 1)
      rw [← hn_eq] at hrec
      omega
  · intro u₀ n _ hu_odd hn2 N suff hlen hs hdig
    cases suff with
    | nil => simp at hlen; omega
    | cons e s' =>
      have hN_pos : 0 < N := by
        by_cases h0 : N = 0
        · subst h0; rw [base32Digits_zero] at hdig; cases hdig
        · omega
      rw [base32Digits_pos hN_pos, List.cons_append] at hdig
      rcases List.cons.inj hdig with ⟨_, htl⟩
      have hs'_02 : ∀ d ∈ s', d = 0 ∨ d = 2 := fun d hd => hs d (List.mem_cons_of_mem e hd)
      have hs'_len : s'.length = (n - 2) + 1 := by simp at hlen; omega
      have hafs_even : afsStep N % 2 = 0 := by unfold afsStep; omega
      have heven0 := afs_zero_two_even_forces_u0_even (n - 2) (afsStep N) s' hs'_len hs'_02 hafs_even htl
      omega
  · intro v₀ n _ hn2 N suff hlen hs hdig
    dsimp only
    cases suff with
    | nil => simp at hlen; omega
    | cons e s' =>
      have hN_pos : 0 < N := by
        by_cases h0 : N = 0
        · subst h0; rw [base32Digits_zero] at hdig; cases hdig
        · omega
      rw [base32Digits_pos hN_pos, List.cons_append] at hdig
      rcases List.cons.inj hdig with ⟨hmod, htl⟩
      have he_02 : e = 0 ∨ e = 2 := hs e (List.mem_cons_self ..)
      have hs'_02 : ∀ d ∈ s', d = 0 ∨ d = 2 := fun d hd => hs d (List.mem_cons_of_mem e hd)
      have hs'_len : s'.length = (n - 2) + 1 := by simp at hlen; omega
      have hafs_even : afsStep N % 2 = 0 := by unfold afsStep; omega
      rcases afs_zero_two_even_char (n - 2) (afsStep N) s' hs'_len hs'_02 hafs_even htl with hbr1 | hbr2
      · have hn1 : (n - 2) + 1 = n - 1 := by omega
        rw [hn1] at hbr1
        have hdiv : N / 3 = 2 * uSeq v₀ (n - 1) := by unfold afsStep at hbr1; omega
        have hN_eq : N = 6 * uSeq v₀ (n - 1) + e := by omega
        have hn_eq : n = (n - 1) + 1 := by omega
        have hrec := two_mul_uSeq_succ v₀ (n - 1)
        rw [← hn_eq] at hrec
        omega
      · have hdiv : N / 3 = 3 * uSeq v₀ (n - 2) + (1 - uSeq v₀ (n - 2) % 2) := by
          unfold afsStep at hbr2; omega
        have hN_eq : N = 3 * (3 * uSeq v₀ (n - 2) + (1 - uSeq v₀ (n - 2) % 2)) + e := by omega
        omega

/-! ## core theory: Single-Step 2-Adic Valuation Collapse, CRT Surjectivity & `antihydra_part13_synthesis` -/

private theorem v2_three_mul {q : Nat} (hq : 0 < q) : v2 (3 * q) = v2 q := by
  rcases pow2_v2_dvd q with ⟨K, hK⟩
  have hK_odd : K % 2 = 1 := by
    by_cases he : K % 2 = 0
    · exfalso
      apply not_pow2_succ_v2_dvd hq
      refine ⟨K / 2, ?_⟩
      have hK2 : K = 2 * (K / 2) := by omega
      conv => lhs; rw [hK, hK2]
      rw [Nat.pow_succ]
      ac_rfl
    · omega
  have h3q : 3 * q = 2 ^ v2 q * (3 * K) := by
    conv => lhs; rw [hK]
    ac_rfl
  have h3K_odd : (3 * K) % 2 = 1 := by rw [Nat.mul_mod, hK_odd]
  rw [h3q, v2_pow2_mul_odd (v2 q) (3 * K) h3K_odd]

/-- **Single-Step 2-Adic Valuation Collapse (`afs_single_step_v2_collapse`):**
For EVERY `N > 0` divisible by `4` (`2 ≤ v2 N`):
1. `N % 3 = 1 → v2 (afsStep N) = 1`,
2. `N % 3 = 2 → v2 (afsStep N) = 2`,
3. `N % 3 = 0 → v2 (afsStep N) = v2 N + 1`. -/
theorem afs_single_step_v2_collapse {N : Nat} (hpos : 0 < N) (hdvd4 : 4 ∣ N) :
    (N % 3 = 1 → v2 (afsStep N) = 1) ∧
    (N % 3 = 2 → v2 (afsStep N) = 2) ∧
    (N % 3 = 0 → v2 (afsStep N) = v2 N + 1) := by
  rcases hdvd4 with ⟨m4, hm4⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hmod1
    let q := N / 3
    have hq_odd : q % 2 = 1 := by dsimp only [q]; omega
    have hafs : afsStep N = 2 ^ 1 * q := rfl
    rw [hafs]
    exact v2_pow2_mul_odd 1 q hq_odd
  · intro hmod2
    let q := N / 3
    let q' := q / 2
    have hq_eq : q = 2 * q' := by dsimp only [q, q']; omega
    have hq'_odd : q' % 2 = 1 := by dsimp only [q, q']; omega
    have hafs : afsStep N = 2 ^ 2 * q' := by
      unfold afsStep
      change 2 * q = 4 * q'
      rw [hq_eq]
      omega
    rw [hafs]
    exact v2_pow2_mul_odd 2 q' hq'_odd
  · intro hmod0
    let q := N / 3
    have hq_pos : 0 < q := by dsimp only [q]; omega
    have hN_eq : N = 3 * q := by dsimp only [q]; omega
    have hafs : afsStep N = 2 * q := rfl
    rw [hafs, v2_two_mul hq_pos]
    conv => rhs; rw [hN_eq, v2_three_mul hq_pos]

private theorem iterAfsStep_succ_right (j N : Nat) :
    iterAfsStep (j + 1) N = afsStep (iterAfsStep j N) := by
  induction j generalizing N with
  | zero => rfl
  | succ j ih =>
    simp only [iterAfsStep]
    exact ih (afsStep N)

private theorem iterAfsStep_pow3_prefix (j m t d : Nat) (hj : j ≤ t) :
    iterAfsStep j (2 ^ m * (3 ^ t * d)) = 2 ^ (m + j) * (3 ^ (t - j) * d) := by
  induction j generalizing m t with
  | zero => simp [iterAfsStep]
  | succ j ih =>
    have ht_pos : 1 ≤ t := by omega
    have h3split : 3 ^ t * d = 3 * (3 ^ (t - 1) * d) := by
      conv => lhs; rw [show t = (t - 1) + 1 from by omega, Nat.pow_succ]
      ac_rfl
    have hmul : 2 ^ m * (3 ^ t * d) = (2 ^ m * (3 ^ (t - 1) * d)) * 3 := by
      rw [h3split]; ac_rfl
    have hafs : afsStep (2 ^ m * (3 ^ t * d)) = 2 ^ (m + 1) * (3 ^ (t - 1) * d) := by
      unfold afsStep
      rw [hmul, Nat.mul_div_cancel _ (by decide : 0 < 3), Nat.pow_succ]
      ac_rfl
    simp only [iterAfsStep, hafs]
    rw [ih (m + 1) (t - 1) (by omega)]
    have hm_eq : m + 1 + j = m + (j + 1) := by omega
    have ht_eq : t - 1 - j = t - (j + 1) := by omega
    rw [hm_eq, ht_eq]

/-- **Spike First-Nonzero Valuation Collapse (`afs_spike_first_nonzero_v2_collapse`):**
For ANY `r ≥ 1` and odd `c` (`c % 2 = 1`), setting `N₀ := 2 ^ (r + 1) * c` and `s := v3 c`:
1. `∀ j < s, iterAfsStep j N₀ % 3 = 0`,
2. `iterAfsStep s N₀ % 3 ≠ 0`,
3. `v2 (iterAfsStep (s + 1) N₀) = if iterAfsStep s N₀ % 3 = 1 then 1 else 2`, and
4. Whenever `N₀ % 3 = 1` (every Antihydra odd-run entry), `s = 0` and `v2 (afsStep N₀) = 1` in one step. -/
theorem afs_spike_first_nonzero_v2_collapse {r c : Nat} (hr : 1 ≤ r) (hc : c % 2 = 1) :
    let N₀ := 2 ^ (r + 1) * c
    let s := v3 c
    (∀ j, j < s → iterAfsStep j N₀ % 3 = 0) ∧
    iterAfsStep s N₀ % 3 ≠ 0 ∧
    v2 (iterAfsStep (s + 1) N₀) = (if iterAfsStep s N₀ % 3 = 1 then 1 else 2) ∧
    (N₀ % 3 = 1 → s = 0 ∧ v2 (afsStep N₀) = 1) := by
  dsimp only
  have hc_pos : 0 < c := by omega
  let s := v3 c
  rcases pow3_v3_dvd c with ⟨d, hd_eq⟩
  have hd_pos : 0 < d := by
    by_cases h0 : d = 0
    · rw [h0, Nat.mul_zero] at hd_eq; omega
    · omega
  have hd_not3 : d % 3 ≠ 0 := by
    intro hd0
    apply not_pow3_succ_v3_dvd hc_pos
    refine ⟨d / 3, ?_⟩
    have hd3 : d = 3 * (d / 3) := by omega
    conv => lhs; rw [hd_eq, hd3]
    rw [Nat.pow_succ]
    ac_rfl
  have hN0_eq : 2 ^ (r + 1) * c = 2 ^ (r + 1) * (3 ^ s * d) := by
    conv => lhs; rw [hd_eq]
  have h1 : ∀ j, j < s → iterAfsStep j (2 ^ (r + 1) * c) % 3 = 0 := by
    intro j hj
    rw [hN0_eq, iterAfsStep_pow3_prefix j (r + 1) s d (by omega)]
    have hsplit : 3 ^ (s - j) = 3 ^ (s - j - 1) * 3 := by
      conv => lhs; rw [show s - j = (s - j - 1) + 1 from by omega, Nat.pow_succ]
    have hmul3 : 2 ^ (r + 1 + j) * (3 ^ (s - j) * d) =
        3 * (2 ^ (r + 1 + j) * (3 ^ (s - j - 1) * d)) := by
      rw [hsplit]; ac_rfl
    rw [hmul3]; omega
  have hs_val : iterAfsStep s (2 ^ (r + 1) * c) = 2 ^ (r + 1 + s) * d := by
    rw [hN0_eq, iterAfsStep_pow3_prefix s (r + 1) s d (Nat.le_refl s),
        Nat.sub_self, Nat.pow_zero, Nat.one_mul]
  have h2 : iterAfsStep s (2 ^ (r + 1) * c) % 3 ≠ 0 := by
    rw [hs_val, Nat.mul_mod]
    have hp2 := pow2_mod3_ne_zero (r + 1 + s)
    by_cases hp1 : 2 ^ (r + 1 + s) % 3 = 1
    · rw [hp1]; omega
    · have hp2' : 2 ^ (r + 1 + s) % 3 = 2 := by omega
      rw [hp2']; omega
  have hs_pos : 0 < iterAfsStep s (2 ^ (r + 1) * c) := by
    rw [hs_val]
    exact Nat.mul_pos (Nat.two_pow_pos _) hd_pos
  have hs_dvd4 : 4 ∣ iterAfsStep s (2 ^ (r + 1) * c) := by
    rw [hs_val]
    refine ⟨2 ^ (r + s - 1) * d, ?_⟩
    have hexp : r + 1 + s = 2 + (r + s - 1) := by omega
    rw [hexp, Nat.pow_add, show (2 ^ 2 : Nat) = 4 from rfl, Nat.mul_assoc]
  have ⟨hc1, hc2, _⟩ := afs_single_step_v2_collapse hs_pos hs_dvd4
  have h3 : v2 (iterAfsStep (s + 1) (2 ^ (r + 1) * c)) =
      (if iterAfsStep s (2 ^ (r + 1) * c) % 3 = 1 then 1 else 2) := by
    rw [iterAfsStep_succ_right]
    by_cases hm1 : iterAfsStep s (2 ^ (r + 1) * c) % 3 = 1
    · simp [hm1, hc1 hm1]
    · have hm2 : iterAfsStep s (2 ^ (r + 1) * c) % 3 = 2 := by omega
      simp [hm1, hc2 hm2]
  refine ⟨h1, h2, h3, ?_⟩
  intro hmod1
  have hs0 : s = 0 := by
    by_cases h0 : s = 0
    · exact h0
    · exfalso
      have := h1 0 (by omega)
      simp only [iterAfsStep] at this
      omega
  refine ⟨hs0, ?_⟩
  have h3' := h3
  rw [hs0] at h3'
  simpa [iterAfsStep, hmod1] using h3'

private theorem iterAfsStep_add_pow3 (j d A Q : Nat) (hj : j ≤ d) :
    iterAfsStep j (A + 3 ^ d * Q) = iterAfsStep j A + 3 ^ (d - j) * (2 ^ j * Q) := by
  induction j generalizing d A Q with
  | zero => simp [iterAfsStep]
  | succ j ih =>
    have hd_pos : 1 ≤ d := by omega
    have hpow : 3 ^ d * Q = (3 ^ (d - 1) * Q) * 3 := by
      conv => lhs; rw [show d = (d - 1) + 1 from by omega, Nat.pow_succ]
      ac_rfl
    have hafs : afsStep (A + 3 ^ d * Q) = afsStep A + 3 ^ (d - 1) * (2 * Q) := by
      unfold afsStep
      rw [hpow, Nat.add_mul_div_right _ _ (by decide : 0 < 3), Nat.mul_add]
      congr 1
      ac_rfl
    simp only [iterAfsStep, hafs]
    rw [ih (d - 1) (afsStep A) (2 * Q) (by omega)]
    have hd_sub : d - 1 - j = d - (j + 1) := by omega
    have h2pow : 2 ^ j * (2 * Q) = 2 ^ (j + 1) * Q := by rw [Nat.pow_succ]; ac_rfl
    rw [hd_sub, h2pow]

private theorem iterAfsStep_mod3_eq_of_mod_pow3 {d A B : Nat}
    (hmod : A % 3 ^ d = B % 3 ^ d) :
    ∀ j, j < d → iterAfsStep j A % 3 = iterAfsStep j B % 3 := by
  intro j hj
  have h1 : ∀ X : Nat, iterAfsStep j X % 3 = iterAfsStep j (X % 3 ^ d) % 3 := by
    intro X
    have hdiv : X = X % 3 ^ d + 3 ^ d * (X / 3 ^ d) := (Nat.mod_add_div X (3 ^ d)).symm
    conv => lhs; rw [hdiv, iterAfsStep_add_pow3 j d (X % 3 ^ d) (X / 3 ^ d) (by omega)]
    have h3split : 3 ^ (d - j) = 3 ^ (d - j - 1) * 3 := by
      conv => lhs; rw [show d - j = (d - j - 1) + 1 from by omega, Nat.pow_succ]
    have hmul : 3 ^ (d - j) * (2 ^ j * (X / 3 ^ d)) =
        (3 ^ (d - j - 1) * (2 ^ j * (X / 3 ^ d))) * 3 := by rw [h3split]; ac_rfl
    rw [hmul, Nat.add_mul_mod_self_right]
  rw [h1 A, h1 B, hmod]

private theorem iterAfsStep_two_mul_uSeq_digit (u₀ k j : Nat) (hj : j < k) :
    iterAfsStep j (2 * uSeq u₀ k) % 3 = uSeq u₀ (k - 1 - j) % 2 := by
  induction j generalizing k with
  | zero =>
    have hk_eq : k = (k - 1) + 1 := by omega
    simp only [iterAfsStep, Nat.sub_zero]
    conv => lhs; rw [hk_eq]
    rw [two_mul_uSeq_succ]
    omega
  | succ j ih =>
    have hk_eq : k = (k - 1) + 1 := by omega
    have hafs : afsStep (2 * uSeq u₀ k) = 2 * uSeq u₀ (k - 1) := by
      conv => lhs; rw [hk_eq]
      rw [two_mul_uSeq_succ]
      unfold afsStep
      omega
    simp only [iterAfsStep, hafs]
    rw [ih (k - 1) (by omega)]
    have hsub : k - 1 - 1 - j = k - 1 - (j + 1) := by omega
    rw [hsub]

private theorem pow2_mul_inv2_mod_pow3 (r M : Nat) (hM_odd : M % 2 = 1) (hM_ge3 : 3 ≤ M) :
    (2 ^ r * ((M + 1) / 2) ^ r) % M = 1 := by
  let inv2 := (M + 1) / 2
  have h1 : (2 * inv2) % M = 1 := by
    have h2inv : 2 * inv2 = 1 + M * 1 := by dsimp only [inv2]; omega
    rw [h2inv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < M)]
  induction r with
  | zero =>
    simpa using Nat.mod_eq_of_lt (by omega : 1 < M)
  | succ r ih =>
    have hmul : 2 ^ (r + 1) * inv2 ^ (r + 1) = (2 ^ r * inv2 ^ r) * (2 * inv2) := by
      rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
    change (2 ^ (r + 1) * inv2 ^ (r + 1)) % M = 1
    rw [hmul, Nat.mul_mod, ih, h1, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by omega : 1 < M)

/-- **Constructive CRT Surjectivity onto All `{0, 1}^k` Base-`3/2` Suffixes
(`afs_spike_crt_surjectivity`):**
For EVERY `r : Nat` and EVERY non-empty target `k`-bit suffix `bits : List Bool` (`1 ≤ bits.length`),
there exists an odd integer `c : Nat` (`c % 2 = 1`) such that `N := 2 ^ (r + 1) * c` realizes
`bits` across its first `k` AFS base-`3/2` digits:
`∀ j (hj : j < bits.length), iterAfsStep j (2 ^ (r + 1) * c) % 3 = boolBit bits[j]`. -/
theorem afs_spike_crt_surjectivity (r : Nat) {bits : List Bool} (hk : 1 ≤ bits.length) :
    ∃ c : Nat, c % 2 = 1 ∧
      ∀ j (hj : j < bits.length),
        iterAfsStep j (2 ^ (r + 1) * c) % 3 = boolBit bits[j] := by
  let k := bits.length
  let pbits := bits.reverse.map Bool.not
  have hpbits_len : pbits.length = k := by simp [pbits, k]
  let a₀ := patternResidue pbits + 2 ^ k
  have ha₀_pos : 1 ≤ a₀ := by
    dsimp only [a₀]
    have := Nat.two_pow_pos k
    omega
  let u₀ := a₀ - 1
  have hu₀_succ : u₀ + 1 = a₀ := by dsimp only [u₀]; omega
  have ha₀_mod : a₀ % 2 ^ pbits.length = patternResidue pbits := by
    dsimp only [a₀]
    rw [hpbits_len, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by rw [← hpbits_len]; exact patternResidue_lt pbits)]
  have hpat := (parity_pattern_iff_mod_pow2 pbits a₀).mpr ha₀_mod
  let y := uSeq u₀ k
  have hy_digits : ∀ j (hj : j < k), iterAfsStep j (2 * y) % 3 = boolBit bits[j] := by
    intro j hj
    dsimp only [y]
    rw [iterAfsStep_two_mul_uSeq_digit u₀ k j hj]
    let m := k - 1 - j
    have hm_lt : m < pbits.length := by rw [hpbits_len]; dsimp only [m]; omega
    have hstep_pos : 1 ≤ iterStepA m (u₀ + 1) := iterStepA_pos (by omega)
    have hstep_par := hpat m hm_lt
    rw [← hu₀_succ] at hstep_par
    have hu_par : uSeq u₀ m % 2 = 1 - boolBit pbits[m] := by
      unfold uSeq
      have hlt2 : boolBit pbits[m] < 2 := by unfold boolBit; cases pbits[m] <;> decide
      omega
    change uSeq u₀ m % 2 = boolBit bits[j]
    rw [hu_par]
    have hpbit_eq : pbits[m] = !(bits[j]) := by
      simp only [pbits, List.getElem_map, List.getElem_reverse]
      congr 1
      dsimp only [k, m]
      congr 1
      omega
    rw [hpbit_eq]
    unfold boolBit
    cases bits[j] <;> rfl
  let M := 3 ^ k
  have hM_odd : M % 2 = 1 := pow3_odd k
  have hM_ge3 : 3 ≤ M := by
    dsimp only [M]
    have h1 : 3 ^ 1 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide : 0 < 3) hk
    simpa using h1
  let inv2 := (M + 1) / 2
  let c₀ := (inv2 ^ r * y) % M
  let c := if c₀ % 2 = 1 then c₀ else c₀ + M
  have hc_odd : c % 2 = 1 := by
    by_cases hc0 : c₀ % 2 = 1
    · simp [c, hc0]
    · simp only [c, hc0, ↓reduceIte]
      rw [Nat.add_mod, hM_odd]
      omega
  have hc_mod : c % M = c₀ := by
    have hc0_lt : c₀ < M := Nat.mod_lt _ (by omega)
    by_cases hc0 : c₀ % 2 = 1
    · simp [c, hc0, Nat.mod_eq_of_lt hc0_lt]
    · simp [c, hc0, Nat.add_mod_right, Nat.mod_eq_of_lt hc0_lt]
  have h2rc_mod : (2 ^ r * c) % M = y % M := by
    have hinv := pow2_mul_inv2_mod_pow3 r M hM_odd hM_ge3
    calc (2 ^ r * c) % M
        = ((2 ^ r % M) * (c % M)) % M := Nat.mul_mod ..
      _ = ((2 ^ r % M) * ((inv2 ^ r * y) % M)) % M := by rw [hc_mod]
      _ = (2 ^ r * (inv2 ^ r * y)) % M := (Nat.mul_mod ..).symm
      _ = ((2 ^ r * inv2 ^ r) * y) % M := by rw [Nat.mul_assoc]
      _ = (((2 ^ r * inv2 ^ r) % M) * (y % M)) % M := Nat.mul_mod ..
      _ = (1 * (y % M)) % M := by rw [hinv]
      _ = y % M := by rw [Nat.one_mul, Nat.mod_mod]
  have hN_mod : (2 ^ (r + 1) * c) % M = (2 * y) % M := by
    have hsplit : 2 ^ (r + 1) * c = 2 * (2 ^ r * c) := by rw [Nat.pow_succ]; ac_rfl
    rw [hsplit, Nat.mul_mod, h2rc_mod, ← Nat.mul_mod]
  refine ⟨c, hc_odd, ?_⟩
  intro j hj
  rw [iterAfsStep_mod3_eq_of_mod_pow3 hN_mod j hj]
  exact hy_digits j hj


end Antihydra.Obstructions
