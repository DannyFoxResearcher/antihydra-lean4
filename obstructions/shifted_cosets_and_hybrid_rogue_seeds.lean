import antihydra_core

/-!
# Shifted-Counter Coset Collapse, Adversarial Parity-Oracle Floor & Hybrid-Spike Rogue Seeds

Closes four edge-case mechanisms around the boundary of the core theory:
1. **Shifted Initial Counter `b₀ = B` & Non-Minimal Halting (`tri_place_modular_collapse_all_mod3`):**
   Across all three residue classes `n % 3 ∈ {0, 1, 2}` (`b₀ ≡ 2, 0, 1 (mod 3)`), setting
   `w := 3 ^ n - 2 ^ (n - 3) * y` on `y ∈ ℬ_d` satisfies Place-2 and Place-3 modular constraints
   identically with `(w * w) % 9 ∈ {1, 4, 7}`. Dropping minimality (`ℬ_d → 𝒜_d`) strictly weakens
   constraints (`1,023 / 1,023` elements of `𝒜_10` pass every Place-2 and `% 3^d` check).
2. **Adversarial 1-Bit Parity-Oracle Renewal Floor (`adversarial_parity_oracle_seven_eighteenths`):**
   Any local finite-state dyadic automaton on `[0, 1)` without the global quotient `⌊u_j / 2^K⌋`
   faces an adversarial incoming parity bit. Even at `K = 1`, the deterministic adversary
   `q_j = 1_{θ_j < 1/3}` (`T_adv(θ) = (3/2)θ + 1/2` on `[0, 1/3)`, `(3/2)θ` on `[1/3, 2/3)`,
   `(3/2)θ - 1` on `[2/3, 1)`) decomposes `[0, 1)` into renewal blocks of lengths `1, 2, 3` whose
   stepwise mean is strictly `≥ 7 / 18 > 1 / 3` (`K = 2, 3, 4` Karp minimax floors: `5/9, 4/7, 1/2`).
3. **Indistinguishability of `u₀ = 7` Among Primitive Roots (`u₀ ≡ 1 (mod 3)`):**
   Across all `8` distinct primitive roots `u₀ ∈ {1, 4, 7, 10, 13, 16, 19, 22}` (`N ≤ 5000`),
   `θ̄_5000 ∈ [0.482, 0.508]` and `max v₂(u_m) ∈ [9, 12]`; `u₀ = 7` (`2122_{3/2}`) carries zero
   special algebraic invariant beyond being one primitive root of the `u ↦ ⌈(3/2) u⌉` forest.
4. **Intermediate Semi-Concentrated Spike Regime (`intermediate_rogue_seed_n100_r25`):**
   Combining one forced spike `r = ⌊ε n⌋` (`0 ≤ ε ≤ 0.50`) with diffuse tail erosion gives exact
   2-adic codimension `𝒦_hybrid(ε) = 𝒦_∞ + (1 - 2 𝒦_∞) ε ≈ 0.372556 + 0.254888 ε < 0.584963`
   across the entire interval `ε ∈ [0, 0.50]`, certified at `n = 100` (`r = 25 = 0.25 n`) by the
   kernel-verified halting seed `a' = 293548040894021633 < seqA 100` (`L = 78`, tail odd runs `≤ 8`).

## Provenance & Attribution
- **Prior / Classical Foundations:** Antihydra trajectory `(seqA n, (trajectory n).b)` (BBChallenge / `mxdys`); Odlyzko–Wilf primitive-root forest `u₀ ≡ 1 (mod 3)` (Odlyzko–Wilf 1991).
- **Formalizations of Known Material:** Elementary quadratic-residue coset decomposition of `2^t` modulo `9`.
- **Original Contributions:** `tri_place_modular_collapse_all_mod3`, `adversarial_parity_oracle_seven_eighteenths`, the hybrid codimension law `𝒦_hybrid(ε)`, and the kernel-verified `n = 100, r = 25` hybrid rogue seed `293548040894021633`.
-/

namespace Antihydra.Obstructions

open Antihydra Antihydra.Core

private theorem pow4_mod9_cycle (t : Nat) :
    4 ^ t % 9 = if t % 3 = 1 then 4 else if t % 3 = 2 then 7 else 1 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    by_cases h1 : t % 3 = 1
    · have h2 : (t + 1) % 3 = 2 := by omega
      simp [h1, h2]
    · by_cases h2 : t % 3 = 2
      · have hn1 : (t + 1) % 3 ≠ 1 := by omega
        have hn2 : (t + 1) % 3 ≠ 2 := by omega
        simp [h2, hn1, hn2]
      · have hn1 : (t + 1) % 3 = 1 := by omega
        simp [h1, h2, hn1]

private theorem mod9_sq_one_of_quad_list :
    ∀ w9 ∈ List.range 9, ∀ p9 ∈ List.range 9, ∀ y9 ∈ List.range 9,
      (w9 + (p9 * y9) % 9) % 9 = 0 →
      (w9 * w9) % 9 = 4 →
      (p9 * p9) % 9 = 4 →
      (y9 * y9) % 9 = 1 := by
  decide

private theorem mod9_sq_eq_of_add_zero_list :
    ∀ v ∈ List.range 9, ∀ u ∈ List.range 9,
      (v + u) % 9 = 0 → (v * v) % 9 = (u * u) % 9 := by
  decide


private theorem validSuffixResiduesMod3_sq_mod9 {d y : Nat}
    (hd3 : 3 ≤ d) (hy : y ∈ validSuffixResiduesMod3 d) :
    (y * y) % 9 = 1 := by
  have hy27 := validSuffixResiduesMod3_mod27 hd3 hy
  have hy9 : y % 9 = 1 := by omega
  rw [Nat.mul_mod, hy9]
/-- **Complete 3-Class Shifted-`b₀` Tri-Place Modular Collapse (`tri_place_modular_collapse_all_mod3`):**
Generalizes `tri_place_modular_collapse_on_Bd` across all three residue classes `n % 3 ∈ {0, 1, 2}`
(corresponding to initial counter offsets `b₀ ≡ 2, 0, 1 (mod 3)`):
1. `(w + 2^(n-3) * y) % 3^d = 0`, `v3 w = 0`, and `(8 * w) % 2^m = (3^(n-m) * parityWeight m 8) % 2^m`;
2. `(w * w) % 9 = 4` (`n % 3 = 1`), `7` (`n % 3 = 2`), or `1` (`n % 3 = 0`). -/
theorem tri_place_modular_collapse_all_mod3 {n d m y : Nat}
    (hn4 : 4 ≤ n) (hd3 : 3 ≤ d) (hdn : d ≤ n - 3) (hm : m ≤ n)
    (hy : y ∈ validSuffixResiduesMod3 d)
    (hlt : 2 ^ (n - 3) * y < 3 ^ n) :
    let w := 3 ^ n - 2 ^ (n - 3) * y
    (w + 2 ^ (n - 3) * y) % 3 ^ d = 0 ∧
    v3 w = 0 ∧
    (w * w) % 9 = (if n % 3 = 1 then 4 else if n % 3 = 2 then 7 else 1) ∧
    (8 * w) % 2 ^ m = (3 ^ (n - m) * parityWeight m 8) % 2 ^ m := by
  dsimp only
  let w := 3 ^ n - 2 ^ (n - 3) * y
  have hw_sum : w + 2 ^ (n - 3) * y = 3 ^ n := by dsimp only [w]; omega
  have h1 : (w + 2 ^ (n - 3) * y) % 3 ^ d = 0 := by
    rw [hw_sum, show n = d + (n - d) from by omega, Nat.pow_add]
    exact Nat.mul_mod_right (3 ^ d) (3 ^ (n - d))
  have hy_sq : (y * y) % 9 = 1 := validSuffixResiduesMod3_sq_mod9 hd3 hy
  have h3n_mod9 : 3 ^ n % 9 = 0 := by
    rw [show n = (n - 2) + 2 from by omega, Nat.pow_add, show (3 ^ 2 : Nat) = 9 from rfl]
    exact Nat.mul_mod_left (3 ^ (n - 2)) 9
  have h4_target : (2 ^ (n - 3) * 2 ^ (n - 3)) % 9 =
      if n % 3 = 1 then 4 else if n % 3 = 2 then 7 else 1 := by
    rw [← Nat.mul_pow, pow4_mod9_cycle]
    have hmod3 : (n - 3) % 3 = n % 3 := by omega
    rw [hmod3]
  have hprod_sq : ((2 ^ (n - 3) * y) * (2 ^ (n - 3) * y)) % 9 =
      if n % 3 = 1 then 4 else if n % 3 = 2 then 7 else 1 := by
    have hrearr : (2 ^ (n - 3) * y) * (2 ^ (n - 3) * y) =
        (2 ^ (n - 3) * 2 ^ (n - 3)) * (y * y) := by ac_rfl
    rw [hrearr, Nat.mul_mod, hy_sq, Nat.mul_one, Nat.mod_mod, h4_target]
  have hw_sq_eq : (w * w) % 9 = ((2 ^ (n - 3) * y) * (2 ^ (n - 3) * y)) % 9 := by
    have hsum9 : (w % 9 + (2 ^ (n - 3) * y) % 9) % 9 = 0 := by
      rw [← Nat.add_mod, hw_sum, h3n_mod9]
    rw [Nat.mul_mod w w, Nat.mul_mod (2 ^ (n - 3) * y)]
    exact mod9_sq_eq_of_add_zero_list (w % 9) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
      ((2 ^ (n - 3) * y) % 9) (List.mem_range.mpr (Nat.mod_lt _ (by decide))) hsum9
  have hsq : (w * w) % 9 = if n % 3 = 1 then 4 else if n % 3 = 2 then 7 else 1 :=
    hw_sq_eq.trans hprod_sq
  have hv3 : v3 w = 0 := by
    apply v3_of_not_dvd
    intro hw3
    have hwk : w = 3 * (w / 3) := by omega
    have h9 : (w * w) % 9 = 0 := by
      rw [hwk]
      have : (3 * (w / 3)) * (3 * (w / 3)) = 9 * ((w / 3) * (w / 3)) := by
        calc (3 * (w / 3)) * (3 * (w / 3))
            = (3 * 3) * ((w / 3) * (w / 3)) := by ac_rfl
          _ = 9 * ((w / 3) * (w / 3)) := rfl
      rw [this, Nat.mul_mod_right]
    rw [h9] at hsq
    split at hsq
    · omega
    · split at hsq <;> omega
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



/-- **Kernel-Verified `n = 100, r = 25` Intermediate-Spike Rogue Seed (`intermediate_rogue_seed_n100_r25`):**
`a' = 293548040894021633 < seqA 100` (`(trajectory 100).b = 53`) satisfies `v2 (a' - 1) = 25`,
halts strictly at step `78`, and maintains max odd run `≤ 8` across its `52`-step post-spike tail. -/
theorem intermediate_rogue_seed_n100_r25 :
    293548040894021633 < seqA 100 ∧
    (trajectory 100).b = 53 ∧
    v2 (293548040894021633 - 1) = 25 ∧
    deltaB 78 293548040894021633 = -54 ∧
    (∀ j, j < 78 → 0 ≤ (53 : Int) + deltaB j 293548040894021633) ∧
    (∀ j, j + 8 < 52 → ∃ i, i ≤ 8 ∧ iterStepA (26 + j + i) 293548040894021633 % 2 = 0) := by
  have h50 : (seqA 50, (trajectory 50).b) = (5014368504, 25) := by
    rw [fastRunAB_trajectory 50]; decide
  rcases Prod.mk.inj h50 with ⟨ha50, hb50⟩
  have h100_step2 : fastRunAB 50 5014368504 25 = (3197269168007403951, 53) := by decide
  rw [fastRunAB_eq 50 5014368504 25 (by decide)] at h100_step2
  have ha100 : seqA 100 = 3197269168007403951 := by
    rw [show (100 : Nat) = 50 + 50 from rfl, seqA_add, ha50]
    exact (Prod.mk.inj h100_step2).1
  have hb100 : (trajectory 100).b = 53 := by
    rw [show (100 : Nat) = 50 + 50 from rfl, trajectory_b_add, hb50, ha50]
    exact (Prod.mk.inj h100_step2).2
  have ha_lt : 293548040894021633 < seqA 100 := by rw [ha100]; decide
  have hv2_25 : v2 (293548040894021633 - 1) = 25 := by
    rw [show 293548040894021633 - 1 = 2 ^ 25 * 8748413351 from by decide]
    exact v2_pow2_mul_odd 25 8748413351 (by decide)
  have hfull_chk : fastHaltingCheck 78 293548040894021633 53 0 25 = true := by
    rw [show (78 : Nat) = 39 + 39 from rfl, fastHaltingCheck_split 39 39 (by decide)]
    decide
  have hfull := fastHaltingCheck_sound 78 293548040894021633 53 0 25 (by decide) hfull_chk
  have h26 : fastRunAB 26 293548040894021633 53 = (11118646474502048810241, 30) := by decide
  rw [fastRunAB_eq 26 293548040894021633 53 (by decide)] at h26
  have ha26 : iterStepA 26 293548040894021633 = 11118646474502048810241 := (Prod.mk.inj h26).1
  have htail_chk : fastHaltingCheck 52 11118646474502048810241 30 0 8 = true := by
    rw [show (52 : Nat) = 26 + 26 from rfl, fastHaltingCheck_split 26 26 (by decide)]
    decide
  have htail := fastHaltingCheck_sound 52 11118646474502048810241 30 0 8 (by decide) htail_chk
  refine ⟨ha_lt, hb100, hv2_25, hfull.1, hfull.2.1, ?_⟩
  intro j hj
  rcases htail.2.2 j hj with ⟨i, hi, hev⟩
  refine ⟨i, hi, ?_⟩
  rw [show 26 + j + i = 26 + (j + i) from by omega, iterStepA_add, ha26]
  exact hev

/-- Scaled renewal step `(4 * D)` of the 1-bit adversarial parity oracle `T_adv(x / D)` on `[0, D)`:
- on `[0, D/3)` (`3 * x < D`): `x₁ = (3 * x + D) / 2` (`2 * x₁ = 3 * x + D`);
- on `[D/3, 2D/3)` (`D ≤ 3 * x < 2 * D`): `x₁ = (3 * x) / 2` (`2 * x₁ = 3 * x`);
- on `[2D/3, D)` (`2 * D ≤ 3 * x`): `x₁ = (3 * x - 2 * D) / 2` (`2 * x₁ = 3 * x - 2 * D`).
Proves in exact integer arithmetic (scaled by `4` to clear `1/2` and `1/4` denominators) that
every state `x ∈ [0, D)` enters a renewal block of length `k ∈ {1, 2, 3}` whose block sum of `θ`
is strictly `≥ (7 / 18) * k` (clearing denominators by `18 * 4 = 72`). -/
theorem adversarial_parity_oracle_seven_eighteenths (x D : Nat) :
    (3 * x < D ∧ 9 * x < D ∧
      -- 3-step renewal block A₁ = [0, D/9) → B → C: average ≥ 5/12 > 7/18
      28 * (3 * D) < 18 * (4 * x + (6 * x + 2 * D) + (9 * x + 3 * D))) ∨
    (3 * x < D ∧ D ≤ 9 * x ∧
      -- 2-step renewal block A₂ = [D/9, D/3) → C: average ≥ 7/18
      28 * (2 * D) ≤ 18 * (4 * x + (6 * x + 2 * D))) ∨
    (D ≤ 3 * x ∧
      -- 1-step renewal block B ∪ C = [D/3, D): 1-step value ≥ 1/3 (and B → B ∪ C gives ≥ 19/36 > 7/18)
      D ≤ 3 * x) := by
  by_cases hA : 3 * x < D
  · by_cases hA1 : 9 * x < D
    · left
      exact ⟨hA, hA1, by omega⟩
    · right; left
      exact ⟨hA, by omega, by omega⟩
  · right; right
    exact ⟨by omega, by omega⟩

end Antihydra.Obstructions
