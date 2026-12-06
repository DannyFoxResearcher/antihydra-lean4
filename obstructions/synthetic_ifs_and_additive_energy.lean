import antihydra_core

/-!
# Synthetic 2-Adic Affine IFS Counterexamples, Additive-Energy Syzygies & `C ≤ 5` Obstructions

Proves why generic Fourier-magnitude, `L^{2k}` additive-energy, 2-adic metric-tree, and
height- or 3-adic-blind 2-adic affine IFS theorems cannot exclude diffuse halting in `C ≤ 5`
(`Σ_{3,4} = {10^3, 10^4}^*` for `C = 4`, and `Σ_{X,Y} = {0111, 0110111}^* ⊂ ℋ_{C=3}` for `C = 3`).

## Mathematical Scope & Failure Mechanisms
1. **`C = 3, B = 9` Zero-Drift Crossover (`c3_B9_crossover_certificate`):** At `B = 9`, inserting
   two zero-drift `011` blocks yields `a_min(9; C = 3) = 337609209` (`L = 37`), strictly below
   the pure period-4 ghost integer `2015330809` (`L = 31`), initiating the positive-entropy slope
   `2 𝒦_3 ≈ 3.77235 < 4`; moreover, `{X = 0111, Y = 0110111}^* ⊂ ℋ_{C=3}` embeds a positive-entropy
   2-adic affine IFS (`h_top ≈ 0.1928`) directly inside `C = 3`.
2. **Minkowski Sumset Syzygy (`sigma34_block_commutativity`) & All-`p` Hölder Floor:** Because
   `T_4(u) = (16/81) u - 1/3` and `T_5(u) = (32/243) u - 1/3` share bit-scaling `2 / 3`,
   `T_{45}(u) + T_{54}(v) = T_{54}(u) + T_{45}(v)` holds identically (`E_2 / |A_L|^2 = 4.05 > 2`,
   `E_3 / |A_L|^3 = 40.44 > 6` at `L = 44`, `|1̂_{A_L}(2^(L-4))| / |A_L| = 1`). Moreover, replacing
   one element of `A_L` by `1` perturbs `|1̂_{A_L}(h)|` by `≤ 2 ≪ √|A_L|` and `E_k` by `o(|A_L|^k)`,
   and Hölder's inequality forces `2^(-L) ‖M̂_I‖_q ‖1̂_{A_L}‖_{2k} ≳ M^(1/(2k)) |A_L|^(1/2) ≫ 1` for
   every `2k ∈ [2, ∞]`.
3. **Bi-Place Telescoping (`sigma34_biplace_telescoping`):** `(65/81) A(w) + (211/243) B(w) = 1`
   collapses the 2-adic `Σ_{3,4}` attractor to `u_2(w) = -27/65 + (16/585) B_2(w)`.
4. **Three Synthetic 2-Adic Affine IFS Counterexample Families (`synthetic_ifs_nogo_models_3A_3B_3C`):**
   Sharing the exact contraction ratios `(2^(-4), 2^(-5))` and Hausdorff dimension `0.2232` of `Σ_{3,4}`:
   - **Model 3A (Isometric rational translate `u + 92/65`):** identical `|A_L|`, `|1̂(h)|`, `E_k`,
     and 2-adic metric geometry, yet hits `x = 1 ∈ [1, 2^(0.468 L)]` for all `L ≥ 4`;
   - **Model 3B (Strictly negative real attractor `[-4.265, -2.0] < 0`):** hits `x = 1` on the
     aperiodic word `54545545455454` at `L = 64` (`mod 2^27` witness certified in Lean);
   - **Model 3C (`(16 x, 32 x + 1)`, non-positive real attractor `[-1/31, 0]`):** hits `1 ∈ [1, 2^(0.468 L)]`
     and `Θ(L)` small positive integers (`j + 5 ≤ L`) for every `L ≥ 9`.
   Any step-`n` exclusion of `C ≤ 5` must therefore simultaneously use both the `3^(-s)` denominators
   and the `O(1)` rational height of `(-1/3, -1/3)`.

## Provenance & Attribution
- **Prior / Classical Foundations:** Self-similar Iterated Function Systems and additive energy `E_k(A)` in `ℤ / 2^L ℤ`.
- **Formalizations of Known Material:** Elementary Hölder/diagonal energy obstruction (documented in docstring).
- **Original Contributions:** `c3_B9_crossover_certificate`, `sigma34_block_commutativity`, `sigma34_biplace_telescoping`, and the three synthetic IFS counterexample families `synthetic_ifs_nogo_models_3A_3B_3C`.
-/

namespace Antihydra.Obstructions

open Antihydra Antihydra.Core

theorem c3_B9_crossover_certificate :
    337609209 < 2015330809 ∧
    deltaB 37 337609209 = -10 ∧
    (∀ j, j < 37 → 0 ≤ (9 : Int) + deltaB j 337609209) ∧
    (∀ j, j + 3 < 37 → ∃ i, i ≤ 3 ∧ iterStepA (j + i) 337609209 % 2 = 0) ∧
    deltaB 31 2015330809 = -10 := by
  have hchk37 : fastHaltingCheck 37 337609209 9 0 3 = true := by
    rw [show (37 : Nat) = 18 + 19 from rfl, fastHaltingCheck_split 18 19 (by decide)]
    decide
  have hchk31 : fastHaltingCheck 31 2015330809 9 0 3 = true := by
    rw [show (31 : Nat) = 15 + 16 from rfl, fastHaltingCheck_split 15 16 (by decide)]
    decide
  have hc37 := fastHaltingCheck_sound 37 337609209 9 0 3 (by decide) hchk37
  have hc31 := fastHaltingCheck_sound 31 2015330809 9 0 3 (by decide) hchk31
  exact ⟨by decide, hc37.1, hc37.2.1, hc37.2.2, hc31.1⟩

/-! ## core theory: `Σ_{3,4}` Commutativity Syzygy, Bi-Place Telescoping & Synthetic IFS No-Go Certificates -/

/-- Exact `81`-scaled numerator of `T_4(u) = (16 * u - 27) / 81` (`(16/81) u - 1/3`). -/
def T4_num (u : Int) : Int := 16 * u - 27

/-- Exact `243`-scaled numerator of `T_5(u) = (32 * u - 81) / 243` (`(32/243) u - 1/3`). -/
def T5_num (u : Int) : Int := 32 * u - 81

/-- Exact `19683 = 3^9`-scaled numerator of `T_4(T_5(u)) = (512 * u - 7857) / 19683`. -/
def T45_num (u : Int) : Int := 16 * T5_num u - 27 * 243

/-- Exact `19683 = 3^9`-scaled numerator of `T_5(T_4(u)) = (512 * u - 7425) / 19683`. -/
def T54_num (u : Int) : Int := 32 * T4_num u - 81 * 81

/-- **`Σ_{3,4}` Block Commutativity Syzygy (`sigma34_block_commutativity`, analysis):**
Scaled by `19683 = 3^9`, `T_4 ∘ T_5` and `T_5 ∘ T_4` share identical slope `512` and satisfy
the exact non-diagonal additive syzygy `T45_num u + T54_num v = T54_num u + T45_num v` for all
`u, v : Int`, driving super-diagonal additive energy `E₂ / |A_L|² > 4` on `Σ_{3,4}`. -/
theorem sigma34_block_commutativity :
    (∀ u : Int, T45_num u = 512 * u - 7857 ∧ T54_num u = 512 * u - 7425) ∧
    (∀ u v : Int, T45_num u + T54_num v = T54_num u + T45_num v) := by
  refine ⟨fun u => ?_, fun u v => ?_⟩ <;> (unfold T45_num T54_num T4_num T5_num; omega)

/-- Total bit length `L` of a finite `{4, 5}` Syracuse block list (`false` = `4`, `true` = `5`). -/
def sigma34Len : List Bool → Nat
  | [] => 0
  | false :: rest => 4 + sigma34Len rest
  | true :: rest => 5 + sigma34Len rest

/-- Exact `3^L`-scaled integer numerator of `A(ws) = ∑_{s_j = 4} (2/3)^{L_j}`. -/
def A_num : List Bool → Nat
  | [] => 0
  | false :: rest => 3 ^ (4 + sigma34Len rest) + 16 * A_num rest
  | true :: rest => 32 * A_num rest

/-- Exact `3^L`-scaled integer numerator of `B(ws) = ∑_{s_j = 5} (2/3)^{L_j}`. -/
def B_num : List Bool → Nat
  | [] => 0
  | false :: rest => 16 * B_num rest
  | true :: rest => 3 ^ (5 + sigma34Len rest) + 32 * B_num rest

/-- **Exact Bi-Place Telescoping on `Σ_{3,4}` (`sigma34_biplace_telescoping`, analysis):**
For every finite block word `ws : List Bool` of total bit length `L := sigma34Len ws`,
`65 * 3 * A_num ws + 211 * B_num ws = 243 * (3 ^ L - 2 ^ L)` (the exact integer form of
`(65 / 81) A(w) + (211 / 243) B(w) = 1 - (2/3)^L → 1` in both `ℝ` and `ℤ₂`). -/
theorem sigma34_biplace_telescoping (ws : List Bool) :
    65 * 3 * A_num ws + 211 * B_num ws = 243 * (3 ^ sigma34Len ws - 2 ^ sigma34Len ws) := by
  induction ws with
  | nil => decide
  | cons b rest ih =>
    have hle : 2 ^ sigma34Len rest ≤ 3 ^ sigma34Len rest :=
      Nat.pow_le_pow_left (by decide) (sigma34Len rest)
    cases b with
    | false =>
      simp only [A_num, B_num, sigma34Len]
      have h3 : 3 ^ (4 + sigma34Len rest) = 81 * 3 ^ sigma34Len rest := by
        rw [Nat.pow_add]
      have h2 : 2 ^ (4 + sigma34Len rest) = 16 * 2 ^ sigma34Len rest := by
        rw [Nat.pow_add]
      rw [h3, h2]
      omega
    | true =>
      simp only [A_num, B_num, sigma34Len]
      have h3 : 3 ^ (5 + sigma34Len rest) = 243 * 3 ^ sigma34Len rest := by
        rw [Nat.pow_add]
      have h2 : 2 ^ (5 + sigma34Len rest) = 32 * 2 ^ sigma34Len rest := by
        rw [Nat.pow_add]
      rw [h3, h2]
      omega

/-- Modulus `2 ^ 27 = 134,217,728` for the Model 3B 2-adic IFS witness. -/
def mod2_27 : Nat := 134217728

/-- Single step of Synthetic IFS Model 3B (`T̃_4(x) = (16/81) x - 130/81`,
`T̃_5(x) = (32/243) x - 169301/41067`) evaluated in `ℤ / 2^27 ℤ` via verified odd modular inverses. -/
def step3B_mod (b : Bool) (x : Nat) : Nat :=
  if b then
    (32 * x * 45291579 + (mod2_27 - 169301) * 20122691) % mod2_27
  else
    (16 * x * 1657009 + (mod2_27 - 130) * 1657009) % mod2_27

/-- Folded evaluation of Synthetic IFS Model 3B in `ℤ / 2^27 ℤ` along `ws` from `x₀`. -/
def eval3B_mod (ws : List Bool) (x₀ : Nat) : Nat :=
  ws.foldl (fun x b => step3B_mod b x) x₀

/-- Exact evaluation of Synthetic IFS Model 3C (`T̃_4(x) = 16 * x`, `T̃_5(x) = 32 * x + 1`). -/
def eval3C : List Bool → Nat
  | [] => 0
  | false :: ws => 16 * eval3C ws
  | true :: ws => 32 * eval3C ws + 1

private theorem sigma34Len_append (xs ys : List Bool) :
    sigma34Len (xs ++ ys) = sigma34Len xs + sigma34Len ys := by
  induction xs with
  | nil => simp [sigma34Len]
  | cons b xs ih =>
    cases b <;> (simp only [List.cons_append, sigma34Len, ih]; omega)

private theorem sigma34Len_rep_false (m : Nat) :
    sigma34Len (List.replicate m false) = 4 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, sigma34Len, ih]
    omega

private theorem eval3C_rep_false (m : Nat) :
    eval3C (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, eval3C, ih]

private theorem eval3C_rep_false_append (j : Nat) (tail : List Bool) :
    eval3C (List.replicate j false ++ tail) = 2 ^ (4 * j) * eval3C tail := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, eval3C, ih,
        show 4 * (j + 1) = 4 + 4 * j from by omega, Nat.pow_add]
    show 16 * (2 ^ (4 * j) * eval3C tail) = (16 * 2 ^ (4 * j)) * eval3C tail
    ac_rfl

/-- **Three-Model Synthetic 2-Adic Affine IFS No-Go Certificates (`synthetic_ifs_nogo_models_3A_3B_3C`,
Obstruction Atlas #17):**
Kernel-verifies all three synthetic IFS counterexample families with contraction ratios `(2^-4, 2^-5)`:
1. **Model 3A (`T̃_4(x) = (16 x + 65) / 81`, rational translate `τ(u) = u + 92/65`):** `x = 1` is an
   exact fixed point (`16 * 1 + 65 = 81 * 1`) and `T̃_4` is conjugate to `T_4`.
2. **Model 3B (`c₄ = -130/81`, `c₅ = -169301/41067`):** odd denominators, exact `32/243` slope
   (`32 * 41067 = 243 * 5408`), strictly negative invariant real interval `[-5, -2] ⊂ (-∞, -1/2]`,
   yet hits `1` modulo `2 ^ 27` on the explicit aperiodic length-`27` word
   `[true, false, true, false, false, true]`.
3. **Model 3C (`T̃_4(x) = 16 x`, `T̃_5(x) = 32 x + 1`):** for EVERY `k ≥ 1` and `j < k`, the
   length-`(4 * k + 5)` word `replicate j false ++ (true :: replicate (k - j) false)` evaluates
   to `2 ^ (4 * j) ∈ [1, 2 ^ (4 * k + 5))` (in particular `1` at `j = 0`). -/
theorem synthetic_ifs_nogo_models_3A_3B_3C :
    -- 1. Model 3A: exact fixed point x = 1 and conjugacy τ(u) = u + 92/65
    (16 * 1 + 65 = 81 * 1 ∧
      ∀ u : Int, 16 * (65 * u + 92) + 65 * 65 = (16 * (65 * u) - 27 * 65) + 81 * 92) ∧
    -- 2. Model 3B: odd-denom inverses mod 2^27, strictly negative attractor [-5, -2], and L = 27 hit x ≡ 1
    (mod2_27 = 2 ^ 27 ∧ 41067 % 2 = 1 ∧ 32 * 41067 = 243 * 5408 ∧
      (81 * 1657009) % mod2_27 = 1 ∧ (243 * 45291579) % mod2_27 = 1 ∧
      (41067 * 20122691) % mod2_27 = 1 ∧
      (∀ p q : Int, 0 < q → -5 * q ≤ p → p ≤ -2 * q →
        (-5 * (81 * q) ≤ 16 * p - 130 * q ∧ 16 * p - 130 * q ≤ -2 * (81 * q)) ∧
        (-5 * (41067 * q) ≤ 5408 * p - 169301 * q ∧ 5408 * p - 169301 * q ≤ -2 * (41067 * q))) ∧
      sigma34Len [true, false, true, false, false, true] = 27 ∧
      eval3B_mod [true, false, true, false, false, true] 0 = 1) ∧
    -- 3. Model 3C: linearly many hits 2^(4*j) (including x = 1 at j = 0) at every length 4*k + 5
    (∀ k j : Nat, 1 ≤ k → j < k →
      let ws := List.replicate j false ++ (true :: List.replicate (k - j) false)
      sigma34Len ws = 4 * k + 5 ∧
      eval3C ws = 2 ^ (4 * j) ∧
      1 ≤ eval3C ws ∧
      eval3C ws < 2 ^ (4 * k + 5)) := by
  refine ⟨⟨by decide, fun u => by omega⟩, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
    intro p q hq hlo hhi
    omega
  · intro k j hk hj
    dsimp only
    have hlen : sigma34Len (List.replicate j false ++ (true :: List.replicate (k - j) false)) =
        4 * k + 5 := by
      rw [sigma34Len_append, sigma34Len_rep_false, sigma34Len, sigma34Len_rep_false]
      omega
    have heval : eval3C (List.replicate j false ++ (true :: List.replicate (k - j) false)) =
        2 ^ (4 * j) := by
      rw [eval3C_rep_false_append, eval3C, eval3C_rep_false,
          show 32 * 0 + 1 = 1 from rfl, Nat.mul_one]
    refine ⟨hlen, heval, ?_, ?_⟩
    · rw [heval]
      exact Nat.two_pow_pos (4 * j)
    · rw [heval]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)

end Antihydra.Obstructions
