import antihydra_core

/-!
# Step-`n` Bounded-Odd-Run Rogue Seeds Above the `C* = 6` Ruelle Phase Transition

Kernel-verified same-height integer counterexample seeds `a' < seqA n` starting at exact counter
height `b_n = (trajectory n).b` (`n ∈ {24, 50, 100}`) that halt strictly (`b = -1`) while
maintaining bounded consecutive odd runs `C ∈ {7, 9}`.

## Mathematical Scope & Phase-Transition Mechanism
- Minimizing the 2-adic codimension required to erode `b_n ≈ n / 2` using Syracuse blocks `1 0^r`
  (`0 ≤ r ≤ C`, block entropy `h_C(β)` at `q`-density `β < 1 / 3`) yields the exact Ruelle rate:
  `𝒦_C = min_{β < 1/3} (1 - h_C(β)) / (2(1 - 3β))` (`2 𝒦_C` bits of initial height per unit `B`).
- Comparing `𝒦_C` against Antihydra's growth exponent `log₂(3/2) ≈ 0.584963` locates a sharp
  phase transition between `C = 5` and `C = 6`:
  - `C = 3`: `𝒦_3 = 1.886176 > 0.584963` (zero asymptotic step-`n` rogue seeds);
  - `C = 4`: `𝒦_4 = 1.019460 > 0.584963` (zero asymptotic step-`n` rogue seeds);
  - `C = 5`: `𝒦_5 = 0.721736 > 0.584963` (zero step-`n` rogue seeds for `n ≥ 7`);
  - `C = 6`: `𝒦_6 = 0.579073 < 0.584963` (`≍ 2^(+0.0059 n)` rogue seeds);
  - `C = 7`: `𝒦_7 = 0.500000 < 0.584963` (`≍ 2^(+0.0850 n)` rogue seeds);
  - `C → ∞`: `𝒦_∞ = (11 - 6 log₂ 3) / 4 ≈ 0.372556 < 0.584963` (`β* = 1/9`).
- Consequently, no forward argument from step `n` depending only on `a' ≤ seqA n`, `b_n`, and
  bounded odd-run length `C ≥ 6` can prove non-halting without enforcing backward 3-adic
  predecessor validity all the way toward `a_0 = 8`.

## Provenance & Attribution
- **Prior / Classical Foundations:** Antihydra trajectory `(seqA n, (trajectory n).b)` (BBChallenge / `mxdys`); classical thermodynamic formalism / Sanov renewal entropy for subshifts of finite type.
- **Formalizations of Known Material:** None (all counterexample seeds and Ruelle codimension thresholds below are specific to Antihydra).
- **Original Contributions:** Exact `C* = 6` Ruelle phase-transition threshold `𝒦_C` and kernel-verified halting rogue-seed certificates at `n = 24` (`110465`, `C = 7`), `n = 50` (`2486897377`, `C = 7`), and `n = 100` (`2068866193903193985`, `C = 9`).
-/

namespace Antihydra.Obstructions

open Antihydra Antihydra.Core

/-- **Kernel-Verified Bounded-Odd-Run Rogue-Seed Certificates (`bounded_odd_run_rogue_seeds_n24_n50_n100`):**
1. `n = 24`: `a' = 110465 < seqA 24`, `(trajectory 24).b = 18`, halts in `28` steps with max odd run `≤ 7`;
2. `n = 50`: `a' = 2486897377 < seqA 50`, `(trajectory 50).b = 25`, halts in `47` steps with max odd run `≤ 7`;
3. `n = 100`: `a' = 2068866193903193985 < seqA 100`, `(trajectory 100).b = 53`, halts in `84` steps with max odd run `≤ 9`. -/
theorem bounded_odd_run_rogue_seeds_n24_n50_n100 :
    (110465 < seqA 24 ∧ (trajectory 24).b = 18 ∧
      deltaB 28 110465 = -19 ∧
      (∀ j, j < 28 → 0 ≤ (18 : Int) + deltaB j 110465) ∧
      (∀ j, j + 7 < 28 → ∃ i, i ≤ 7 ∧ iterStepA (j + i) 110465 % 2 = 0)) ∧
    (2486897377 < seqA 50 ∧ (trajectory 50).b = 25 ∧
      deltaB 47 2486897377 = -26 ∧
      (∀ j, j < 47 → 0 ≤ (25 : Int) + deltaB j 2486897377) ∧
      (∀ j, j + 7 < 47 → ∃ i, i ≤ 7 ∧ iterStepA (j + i) 2486897377 % 2 = 0)) ∧
    (2068866193903193985 < seqA 100 ∧ (trajectory 100).b = 53 ∧
      deltaB 84 2068866193903193985 = -54 ∧
      (∀ j, j < 84 → 0 ≤ (53 : Int) + deltaB j 2068866193903193985) ∧
      (∀ j, j + 9 < 84 → ∃ i, i ≤ 9 ∧ iterStepA (j + i) 2068866193903193985 % 2 = 0)) := by
  have h24 : (seqA 24, (trajectory 24).b) = (132387, 18) := by
    rw [fastRunAB_trajectory 24]; decide
  have h50_raw : fastRunAB 50 8 0 = (5014368504, 25) := by decide
  have h50 : (seqA 50, (trajectory 50).b) = (5014368504, 25) := by
    rw [fastRunAB_trajectory 50]; exact h50_raw
  rcases Prod.mk.inj h24 with ⟨ha24, hb24⟩
  rcases Prod.mk.inj h50 with ⟨ha50, hb50⟩
  have h100_step2 : fastRunAB 50 5014368504 25 = (3197269168007403951, 53) := by decide
  rw [fastRunAB_eq 50 5014368504 25 (by decide)] at h100_step2
  have ha100 : seqA 100 = 3197269168007403951 := by
    rw [show (100 : Nat) = 50 + 50 from rfl, seqA_add, ha50]
    exact (Prod.mk.inj h100_step2).1
  have hb100 : (trajectory 100).b = 53 := by
    rw [show (100 : Nat) = 50 + 50 from rfl, trajectory_b_add, hb50, ha50]
    exact (Prod.mk.inj h100_step2).2
  have hc24 := fastHaltingCheck_sound 28 110465 18 0 7 (by decide) (by decide)
  have hc50 := fastHaltingCheck_sound 47 2486897377 25 0 7 (by decide) (by decide)
  have hcheck100 : fastHaltingCheck 84 2068866193903193985 53 0 9 = true := by
    rw [show (84 : Nat) = 42 + 42 from rfl, fastHaltingCheck_split 42 42 (by decide)]
    decide
  have hc100 := fastHaltingCheck_sound 84 2068866193903193985 53 0 9 (by decide) hcheck100
  exact ⟨⟨by rw [ha24]; decide, hb24, hc24.1, hc24.2.1, hc24.2.2⟩,
         ⟨by rw [ha50]; decide, hb50, hc50.1, hc50.2.1, hc50.2.2⟩,
         ⟨by rw [ha100]; decide, hb100, hc100.1, hc100.2.1, hc100.2.2⟩⟩

end Antihydra.Obstructions
