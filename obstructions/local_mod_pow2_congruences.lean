import antihydra_core

/-!
# Impossibility of Local Modulo-`2^k` Congruence Obstructions

Formalizes why no local congruence system modulo `2 ^ k` (for any fixed `k ≥ 1`) can exclude
arbitrary parity words of `stepA` or arbitrary jump-valuation tuples of `syracuseEven`.

## Mathematical Scope & Failure Mechanism
- Every finite parity word `bits : List Bool` of length `k` is realized by a unique residue
  class modulo `2 ^ k` (`parity_pattern_exists_unique` in `Antihydra.Core`), and hence by
  infinitely many arbitrarily large integers `a ≥ A₀` (`local_parity_congruence_surjection`).
- Every finite list `rs = [r₀, ..., r_{m-1}]` of compressed Syracuse jump valuations is
  realized by a unique half-state residue class modulo `2 ^ syracuseListBits rs`
  (`syracuse_k_step_residue_lock`), with exact Haar count `2 ^ (k - syracuseListBits rs)` in
  `{2, 4, ..., 2 ^ (k + 1)}` (`syracuse_k_step_exact_independence`).

## Provenance & Attribution
- **Prior / Classical Foundations:** Antihydra map `stepA` (BBChallenge / `mxdys`); classical 2-adic shift conjugacy of Collatz-type parity vectors on `ℤ / 2^k ℤ`.
- **Formalizations of Known Material:** Zero-Mathlib Lean 4 formalization of 2-adic parity-cylinder bijectivity and `m`-step Syracuse jump independence over dyadic residue rings.
- **Original Contributions:** Exact residue-lock and dyadic counting theorems specialized to `Antihydra.Core.syracuseEven` and `syracuseValList`.
-/

namespace Antihydra.Obstructions

open Antihydra Antihydra.Core

/-- For every finite parity word `bits : List Bool` and every threshold `A₀ : Nat`, there exists
an integer `a ≥ A₀` executing `bits` step-by-step under `iterStepA`; thus no local `mod 2^k`
congruence obstruction can rule out any finite parity pattern. -/
theorem local_parity_congruence_surjection (bits : List Bool) (A₀ : Nat) :
    ∃ a : Nat, A₀ ≤ a ∧
      ∀ j (hj : j < bits.length),
        iterStepA j a % 2 = boolBit (bits[j]'hj) := by
  let k := bits.length
  let a := patternResidue bits + A₀ * 2 ^ k
  have hp2 : 0 < 2 ^ k := Nat.two_pow_pos k
  have ha_ge : A₀ ≤ a := by
    dsimp only [a]
    have hmul : A₀ * 1 ≤ A₀ * 2 ^ k := Nat.mul_le_mul_left A₀ hp2
    omega
  refine ⟨a, ha_ge, ?_⟩
  apply (parity_pattern_iff_mod_pow2 bits a).mpr
  dsimp only [a, k]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (patternResidue_lt bits)]

/-- **Arbitrary-`k`-Step Syracuse Residue Lock Theorem (Full 2-Adic Shift Conjugacy):**
For EVERY finite list `rs : List Nat` of target Syracuse jump lengths (of ANY length `k`),
there exists a UNIQUE residue `R < 2 ^ syracuseListBits rs` such that for EVERY `m ≥ 1`:
`syracuseValList rs.length (2 * m) = rs ↔ m % 2 ^ syracuseListBits rs = R`. -/
theorem syracuse_k_step_residue_lock (rs : List Nat) :
    ∃ R : Nat, R < 2 ^ syracuseListBits rs ∧
      ∀ m : Nat, 1 ≤ m →
        (syracuseValList rs.length (2 * m) = rs ↔ m % 2 ^ syracuseListBits rs = R) := by
  induction rs with
  | nil =>
    refine ⟨0, by decide, fun m _ => ?_⟩
    simp [syracuseValList, syracuseListBits, Nat.mod_one]
  | cons r rest ih =>
    rcases ih with ⟨R', hR'_lt, hiff'⟩
    let B := syracuseListBits rest
    let M₂ := 2 ^ (B + 1)
    let M := 2 ^ (r + 1 + B)
    have hM_pos : 0 < M := Nat.two_pow_pos _
    have hM₂_ge2 : 2 ≤ M₂ := by
      dsimp only [M₂]; rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := B); omega
    have h3pow_odd : 3 ^ r % 2 = 1 := by
      have h : ∀ t : Nat, 3 ^ t % 2 = 1 := by
        intro t; induction t with | zero => decide | succ t iht => rw [Nat.pow_succ, Nat.mul_mod, iht]
      exact h r
    -- Target for 3^r * u mod M₂ is (2 * R' + M₂ - 1) % M₂ (which is ODD)
    let rhs₂ := (2 * R' + M₂ - 1) % M₂
    have hrhs₂_lt : rhs₂ < M₂ := Nat.mod_lt _ (by omega)
    let u₀ := (invOddPow2 (3 ^ r) (B + 1) * rhs₂) % M₂
    have hu₀_lt : u₀ < M₂ := Nat.mod_lt _ (by omega)
    have hinv3r := invOddPow2_mod h3pow_odd (B + 1) (by omega)
    have h3r_u0 : (3 ^ r * u₀) % M₂ = rhs₂ := by
      calc (3 ^ r * u₀) % M₂
          = (3 ^ r * (invOddPow2 (3 ^ r) (B + 1) * rhs₂)) % M₂ := by
              dsimp only [u₀]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((3 ^ r * invOddPow2 (3 ^ r) (B + 1)) * rhs₂) % M₂ := by rw [Nat.mul_assoc]
        _ = ((3 ^ r * invOddPow2 (3 ^ r) (B + 1)) % M₂ * (rhs₂ % M₂)) % M₂ := Nat.mul_mod ..
        _ = (1 * (rhs₂ % M₂)) % M₂ := by rw [hinv3r]
        _ = rhs₂ % M₂ := by rw [Nat.one_mul, Nat.mod_mod]
        _ = rhs₂ := Nat.mod_eq_of_lt hrhs₂_lt
    have h2R'_lt : 2 * R' < M₂ := by
      dsimp only [M₂, B] at hR'_lt ⊢; rw [Nat.pow_succ]; omega
    have h1_add_3r_u0 : (1 + 3 ^ r * u₀) % M₂ = 2 * R' := by
      have h1 : (1 + rhs₂) % M₂ = 2 * R' := by
        have hsplit : 1 + (2 * R' + M₂ - 1) = 2 * R' + M₂ := by omega
        calc (1 + rhs₂) % M₂
            = (1 % M₂ + (2 * R' + M₂ - 1) % M₂ % M₂) % M₂ := Nat.add_mod ..
          _ = (1 % M₂ + (2 * R' + M₂ - 1) % M₂) % M₂ := by rw [Nat.mod_mod]
          _ = (1 + (2 * R' + M₂ - 1)) % M₂ := (Nat.add_mod ..).symm
          _ = (2 * R' + M₂) % M₂ := by rw [hsplit]
          _ = (2 * R') % M₂ := Nat.add_mod_right ..
          _ = 2 * R' := Nat.mod_eq_of_lt h2R'_lt
      calc (1 + 3 ^ r * u₀) % M₂
          = (1 % M₂ + (3 ^ r * u₀) % M₂) % M₂ := Nat.add_mod ..
        _ = (1 % M₂ + rhs₂ % M₂) % M₂ := by rw [h3r_u0, Nat.mod_eq_of_lt hrhs₂_lt]
        _ = (1 + rhs₂) % M₂ := (Nat.add_mod ..).symm
        _ = 2 * R' := h1
    have hu₀_odd : u₀ % 2 = 1 := by
      have hdvd2 : 2 ∣ M₂ := by dsimp only [M₂]; rw [Nat.pow_succ]; exact ⟨2 ^ B, by omega⟩
      have hmod2 : (1 + 3 ^ r * u₀) % 2 = 0 := by
        have h := Nat.mod_mod_of_dvd (1 + 3 ^ r * u₀) hdvd2
        rw [← h, h1_add_3r_u0]; omega
      have hmul2 : (3 ^ r * u₀) % 2 = u₀ % 2 := by
        rw [Nat.mul_mod, h3pow_odd, Nat.one_mul, Nat.mod_mod]
      omega
    -- Now solve 3 * m ≡ 1 + 2^r * u₀ (mod M = 2^(r + 1 + B) = 2^r * M₂).
    have hM_split : M = 2 ^ r * M₂ := by
      dsimp only [M, M₂]; rw [← Nat.pow_add]; congr 1; omega
    let T := 1 + 2 ^ r * u₀
    let R := (inv3Pow2 (r + 1 + B) * T) % M
    have hR_lt : R < M := Nat.mod_lt _ hM_pos
    have h3R : (3 * R) % M = T % M := by
      have hinv := three_mul_inv3Pow2_mod (r + 1 + B) (by omega)
      calc (3 * R) % M
          = (3 * (inv3Pow2 (r + 1 + B) * T)) % M := by
              dsimp only [R]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((3 * inv3Pow2 (r + 1 + B)) * T) % M := by rw [Nat.mul_assoc]
        _ = ((3 * inv3Pow2 (r + 1 + B)) % M * (T % M)) % M := Nat.mul_mod ..
        _ = (1 * (T % M)) % M := by rw [hinv]
        _ = T % M := by rw [Nat.one_mul, Nat.mod_mod]
    have hcancel : ∀ (K c : Nat), 0 < K → Nat.Coprime K c →
        ∀ x y : Nat, x < K → y < K → (c * x) % K = (c * y) % K → x = y := by
      intro K c hK hcop
      have hle_c : ∀ u v : Nat, u < K → v < K → v ≤ u → (c * u) % K = (c * v) % K → u = v := by
        intro u v hu hv hvu huv
        have hdvd_mul : K ∣ c * (u - v) := by
          rw [Nat.mul_sub_left_distrib]
          have hd1 := Nat.div_add_mod (c * u) K
          have hd2 := Nat.div_add_mod (c * v) K
          have hle3 : c * v ≤ c * u := Nat.mul_le_mul_left c hvu
          refine ⟨(c * u) / K - (c * v) / K, ?_⟩
          rw [Nat.mul_sub_left_distrib]; omega
        rcases hcop.dvd_of_dvd_mul_left hdvd_mul with ⟨q, hq⟩
        cases q with
        | zero => omega
        | succ q =>
          have hge : K ≤ K * (q + 1) := Nat.le_mul_of_pos_right K (Nat.succ_pos q)
          omega
      intro x y hx hy hxy
      rcases Nat.le_total y x with h | h
      · exact hle_c x y hx hy h hxy
      · exact (hle_c y x hy hx h hxy.symm).symm
    have hcop3M : Nat.Coprime M 3 := Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 3)
    have hcop3rM₂ : Nat.Coprime M₂ (3 ^ r) :=
      (Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 3)).pow_right r
    refine ⟨R, hR_lt, ?_⟩
    intro m hm
    have h2m_ge2 : 2 ≤ 2 * m := by omega
    have h2m_even : (2 * m) % 2 = 0 := by omega
    have h2m_div : (2 * m) / 2 = m := by omega
    have hsyr_val_eq : syracuseVal (2 * m) = v2 (3 * m - 1) := by
      unfold syracuseVal; rw [h2m_div]
    have ⟨_, _, hsyr_even, hsyr_ge2, _⟩ := syracuseEven_spec h2m_ge2 h2m_even
    let m' := syracuseEven (2 * m) / 2
    have hm'_ge1 : 1 ≤ m' := by omega
    have h2m'_eq : 2 * m' = syracuseEven (2 * m) := by dsimp only [m']; omega
    simp only [List.length_cons, syracuseValList, List.cons.injEq, syracuseListBits]
    rw [← h2m'_eq, hiff' m' hm'_ge1, hsyr_val_eq]
    constructor
    · intro ⟨hv_r, hm'_mod⟩
      have ⟨hu_odd, hdecomp, hsyr_eq, _⟩ := two_mul_next_syracuse_arg h2m_ge2 h2m_even
      rw [h2m_div, hsyr_val_eq, hv_r] at hu_odd hdecomp hsyr_eq
      let u := (3 * m - 1) / 2 ^ r
      have h2m'_mod : (1 + 3 ^ r * u) % M₂ = 2 * R' := by
        have h2eq : 1 + 3 ^ r * u = 2 * m' := by rw [← hsyr_eq, h2m'_eq]
        rw [h2eq]
        dsimp only [M₂]
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ B) 2, Nat.mul_mod_mul_left, hm'_mod]
      have hu_mod_eq : u % M₂ = u₀ := by
        have hmul_eq : (3 ^ r * (u % M₂)) % M₂ = (3 ^ r * u₀) % M₂ := by
          have h1 : (1 + (3 ^ r * (u % M₂)) % M₂) % M₂ = 2 * R' := by
            have hmul : (3 ^ r * (u % M₂)) % M₂ = (3 ^ r * u) % M₂ := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            rw [hmul]
            have h := Nat.add_mod 1 (3 ^ r * u) M₂
            rw [Nat.mod_eq_of_lt (by omega : 1 < M₂)] at h
            omega
          have h2 : (1 + (3 ^ r * u₀) % M₂) % M₂ = 2 * R' := by
            have h := Nat.add_mod 1 (3 ^ r * u₀) M₂
            rw [Nat.mod_eq_of_lt (by omega : 1 < M₂)] at h
            omega
          have ha1 : (3 ^ r * (u % M₂)) % M₂ < M₂ := Nat.mod_lt _ (by omega)
          have ha2 : (3 ^ r * u₀) % M₂ < M₂ := Nat.mod_lt _ (by omega)
          have hcancel1 : ∀ x y : Nat, x < M₂ → y < M₂ → (1 + x) % M₂ = (1 + y) % M₂ → x = y := by
            intro x y hx hy hxy
            by_cases hx1 : 1 + x < M₂
            · by_cases hy1 : 1 + y < M₂
              · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hxy; omega
              · have hyM : 1 + y = M₂ := by omega
                rw [Nat.mod_eq_of_lt hx1, hyM, Nat.mod_self] at hxy; omega
            · have hxM : 1 + x = M₂ := by omega
              by_cases hy1 : 1 + y < M₂
              · rw [hxM, Nat.mod_self, Nat.mod_eq_of_lt hy1] at hxy; omega
              · omega
          exact hcancel1 _ _ ha1 ha2 (h1.trans h2.symm)
        exact hcancel M₂ (3 ^ r) (by omega) hcop3rM₂ (u % M₂) u₀ (Nat.mod_lt _ (by omega)) hu₀_lt hmul_eq
      have h3m_mod : (3 * m) % M = T % M := by
        have h3m_eq : 3 * m = 1 + 2 ^ r * u := by dsimp only [u]; omega
        rw [h3m_eq]
        have hmul_mod : (2 ^ r * u) % M = (2 ^ r * u₀) % M := by
          rw [hM_split, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hu_mod_eq, Nat.mod_eq_of_lt hu₀_lt]
        calc (1 + 2 ^ r * u) % M
            = (1 % M + (2 ^ r * u) % M) % M := Nat.add_mod ..
          _ = (1 % M + (2 ^ r * u₀) % M) % M := by rw [hmul_mod]
          _ = (1 + 2 ^ r * u₀) % M := (Nat.add_mod ..).symm
      have h3m_r : (3 * (m % M)) % M = (3 * R) % M := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, h3m_mod, h3R]
      exact hcancel M 3 hM_pos hcop3M (m % M) R (Nat.mod_lt m hM_pos) hR_lt h3m_r
    · intro hm_mod
      have h3m_mod : (3 * m) % M = T % M := by
        calc (3 * m) % M
            = (3 % M * (m % M)) % M := Nat.mul_mod ..
          _ = (3 % M * (R % M)) % M := by rw [hm_mod, Nat.mod_eq_of_lt hR_lt]
          _ = (3 * R) % M := (Nat.mul_mod ..).symm
          _ = T % M := h3R
      have hT_lt : 2 ^ r * u₀ < M := by
        rw [hM_split]; exact Nat.mul_lt_mul_of_pos_left hu₀_lt (Nat.two_pow_pos r)
      have hM_ge2 : 2 ≤ M := by
        rw [hM_split]
        calc 2 = 1 * 2 := rfl
          _ ≤ 2 ^ r * M₂ := Nat.mul_le_mul Nat.one_le_two_pow hM₂_ge2
      have hsub_mod : (3 * m - 1) % M = 2 ^ r * u₀ := by
        have h3m_eq : 3 * m = (3 * m - 1) + 1 := by omega
        have hT_eq : T = 2 ^ r * u₀ + 1 := by dsimp only [T]; omega
        rw [h3m_eq, hT_eq] at h3m_mod
        have hlt_a : (3 * m - 1) % M < M := Nat.mod_lt _ hM_pos
        have hadd1 := Nat.add_mod (3 * m - 1) 1 M
        have hadd2 := Nat.add_mod (2 ^ r * u₀) 1 M
        rw [Nat.mod_eq_of_lt (by omega : 1 < M)] at hadd1 hadd2
        rw [Nat.mod_eq_of_lt hT_lt] at hadd2
        have hsucc_eq : ((3 * m - 1) % M + 1) % M = (2 ^ r * u₀ + 1) % M := by omega
        have hcancel1 : ∀ x y : Nat, x < M → y < M → (x + 1) % M = (y + 1) % M → x = y := by
          intro x y hx hy hxy
          by_cases hx1 : x + 1 < M
          · by_cases hy1 : y + 1 < M
            · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at hxy; omega
            · have hyM : y + 1 = M := by omega
              rw [Nat.mod_eq_of_lt hx1, hyM, Nat.mod_self] at hxy; omega
          · have hxM : x + 1 = M := by omega
            by_cases hy1 : y + 1 < M
            · rw [hxM, Nat.mod_self, Nat.mod_eq_of_lt hy1] at hxy; omega
            · omega
        exact hcancel1 _ _ hlt_a hT_lt hsucc_eq
      have hdiv_r : 2 ^ r ∣ (3 * m - 1) := by
        have hM_dvd : 2 ^ r ∣ M := ⟨M₂, hM_split⟩
        have hmod0 : (3 * m - 1) % 2 ^ r = 0 := by
          have h1 := Nat.mod_mod_of_dvd (3 * m - 1) hM_dvd
          rw [← h1, hsub_mod, Nat.mul_mod_right]
        exact Nat.dvd_of_mod_eq_zero hmod0
      let u := (3 * m - 1) / 2 ^ r
      have hdecomp : 3 * m - 1 = 2 ^ r * u := by
        have hdm := Nat.div_add_mod (3 * m - 1) (2 ^ r)
        have hm0 := Nat.mod_eq_zero_of_dvd hdiv_r
        dsimp only [u]; omega
      have hu_mod : u % M₂ = u₀ := by
        have hmul_eq : 2 ^ r * (u % M₂) = 2 ^ r * u₀ := by
          have h1 := hsub_mod
          rw [hdecomp, hM_split, Nat.mul_mod_mul_left] at h1
          exact h1
        exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r) hmul_eq
      have hu_odd : u % 2 = 1 := by
        have hdvd2 : 2 ∣ M₂ := by dsimp only [M₂]; rw [Nat.pow_succ]; exact ⟨2 ^ B, by omega⟩
        have h := Nat.mod_mod_of_dvd u hdvd2
        rw [← h, hu_mod, hu₀_odd]
      have hv1 : v2 (3 * m - 1) = r := by rw [hdecomp, v2_pow2_mul_odd r u hu_odd]
      have ⟨_, _, hsyr_eq, _⟩ := two_mul_next_syracuse_arg h2m_ge2 h2m_even
      rw [h2m_div, hsyr_val_eq, hv1] at hsyr_eq
      have h2m'_mod : (2 * m') % M₂ = 2 * R' := by
        have hmul_u : (3 ^ r * u) % M₂ = (3 ^ r * (u % M₂)) % M₂ := by
          symm; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have h2eq : 2 * m' = 1 + 3 ^ r * u := by rw [h2m'_eq, hsyr_eq]
        rw [h2eq]
        calc (1 + 3 ^ r * u) % M₂
            = (1 % M₂ + (3 ^ r * u) % M₂) % M₂ := Nat.add_mod ..
          _ = (1 % M₂ + (3 ^ r * (u % M₂)) % M₂) % M₂ := by rw [hmul_u]
          _ = (1 % M₂ + (3 ^ r * u₀) % M₂) % M₂ := by rw [hu_mod]
          _ = (1 + 3 ^ r * u₀) % M₂ := (Nat.add_mod ..).symm
          _ = 2 * R' := h1_add_3r_u0
      have hm'_mod : m' % 2 ^ B = R' := by
        dsimp only [M₂] at h2m'_mod
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ B) 2, Nat.mul_mod_mul_left] at h2m'_mod
        omega
      exact ⟨hv1, hm'_mod⟩

/-- **Exact Arbitrary-`k`-Step 2-Adic Independence of the Syracuse Process:**
For EVERY finite list `rs : List Nat` of target Syracuse jump lengths and EVERY `k ≥ syracuseListBits rs`,
the exact number of inputs `m ∈ [1, 2^k]` realizing `rs` is `2 ^ (k - syracuseListBits rs)`
(exact Haar probability `∏_{r ∈ rs} 2^{-(r + 1)}`, proving full `k`-fold independence). -/
theorem syracuse_k_step_exact_independence {rs : List Nat} {k : Nat}
    (hk : syracuseListBits rs ≤ k) :
    countPred (fun m => decide (syracuseValList rs.length (2 * m) = rs)) 1 (2 ^ k) =
      2 ^ (k - syracuseListBits rs) := by
  rcases syracuse_k_step_residue_lock rs with ⟨R, hR_lt, hiff⟩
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
        rw [h1] at hd1; rw [h2] at hd2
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
      countPred (fun m => decide (syracuseValList rs.length (2 * m) = rs)) 1 L =
      countPred (fun m => decide (m % 2 ^ syracuseListBits rs = R)) 1 L := by
    intro L
    induction L with
    | zero => rfl
    | succ L ih =>
      simp only [countPred, ih]
      have h := hiff (1 + L) (by omega)
      have hdec : decide (syracuseValList rs.length (2 * (1 + L)) = rs) =
          decide ((1 + L) % 2 ^ syracuseListBits rs = R) := by
        by_cases hp : syracuseValList rs.length (2 * (1 + L)) = rs
        · have hp' := h.mp hp; simp [hp, hp']
        · have hp' : (1 + L) % 2 ^ syracuseListBits rs ≠ R := fun heq => hp (h.mpr heq)
          simp [hp, hp']
      simp only [hdec]
  rw [hcongr]
  have hpow : 2 ^ k = 2 ^ (k - syracuseListBits rs) * 2 ^ syracuseListBits rs := by
    have hEq : k = (k - syracuseListBits rs) + syracuseListBits rs := by omega
    conv => lhs; rw [hEq]
    exact Nat.pow_add 2 (k - syracuseListBits rs) (syracuseListBits rs)
  rw [hpow]
  exact hmod_count (2 ^ syracuseListBits rs) R hR_lt 1 (2 ^ (k - syracuseListBits rs))


end Antihydra.Obstructions
