# antihydra-lean4
AI-assisted zero-Mathlib Lean 4 formalization of the BB(6) Antihydra Turing machine, its abstracted arithmetic theory, and verified no-go obstructions.

This repository is not claiming a proof of the Antihydra conjecture. The problem remains open.

## Directory structure:
```
/
'- antihydra_problem.lean
'- antihydra_tm.lean
|
'- antihydra_core.lean
|
'- obstructions/
   '- ancestor_low_trit_decoupling.md
   '- approximate_and_multiterm_collisions.md
   '- base32_prefix_parity_feedback.lean
   '- ...
```

This project documents 19 no-go obstructions in `obstructions/`:

- **Already known (formalized or witnessed here):**
  - `local_mod_pow2_congruences.lean` (classical Collatz parity-vector folklore; Lean 4 formalization)
  - `periodic_lyapunov_potentials.lean` (classical finite-modulus potential folklore; Lean 4 formalization)
  - `local_valuation_lyapunov_potentials.md` (classical Collatz valuation barrier; Antihydra Farkas dual witness)
  - `height_blind_transfer_operators.lean` (elementary seed-blindness baseline; Lean 4 formalization)
  - `lebesgue_weyl_equidistribution.lean` (Erdős Bernoulli convolution $\nu_{2/3}$, Odlyzko–Wilf 1991, Flatto–Lagarias–Pollington 1995; Lean 4 moment formalization)
  - `flp_spread_and_cesaro_separation.lean` (Flatto–Lagarias–Pollington 1995; Lean 4 formalization)

- **Classical analytic barriers & empirical negative audits (quantified for Antihydra):**
  - `logarithmic_forms_and_subspace_spikes.md` (Baker–Matveev, Yu, Evertse–Schlickewei, $abc$; exact Antihydra exponent shortfalls)
  - `biplace_pade_polya_bertrandias.md` (Pólya–Carlson, Bertrandias, Padé approximation; Antihydra rationality obstruction)
  - `fourier_majorant_parseval_floor.md` (classical Parseval / Hölder $L^2$ barrier; Antihydra loss floor)
  - `approximate_and_multiterm_collisions.md` (Antihydra-specific analytic/empirical negative audit)
  - `small_hamming_self_collisions.md` (Antihydra-specific analytic/empirical negative audit)
  - `ancestor_low_trit_decoupling.md` (Antihydra-specific analytic/empirical negative audit)

- **New / original to this repository (Antihydra-specific obstructions & counterexamples):**
  - `bounded_odd_run_rogue_seeds.lean` (original; kernel-verified diffuse halting rogue-seed certificates)
  - `shifted_cosets_and_hybrid_rogue_seeds.lean` (original; kernel-verified hybrid spike-plus-tail rogue-seed certificates)
  - `synthetic_ifs_and_additive_energy.lean` (original; additive syzygy, synthetic 2-adic IFS models, and $B = 9$ crossover)
  - `delta_k_renormalization_spectrum.lean` (builds on Odlyzko–Wilf 1991 & Fatou's Lemma; original sharp $K(1)$ bi-Lipschitz pinch and $T^m$ operator spectrum)
  - `base32_prefix_parity_feedback.lean` (builds on Akiyama–Frougny–Sakarovitch 2008; original `Evenness ⇔ Feedback` equivalence, dual `'0'`-free law, feedback-flip denominator, and single-step $v_2$ collapse)
  - `crossover_suffix_tree_modular_collapse.lean` (builds on classical ballot / Fuss–Catalan combinatorics; original tri-place modular collapse on $\mathcal{B}_d$)
  - `unpruned_tree_jacobsthal_and_zariski.lean` (builds on classical Jacobsthal / Zariski closure methods; original unpruned backward-tree uniformity and closure analysis)

## Compilation and verification:
```bash
lake clean && lake build
```
The .lean obstruction files should compile with zero sorry and only standard axioms. There are also 7 .md which are more informal notes, or things that would be too difficult and useless to formalize into zero-Mathlib Lean.

## Licence and use:
- This repository is licenced under the MIT licence.
- You can do basically anything with the code, as long as you credit me (DannyFox). No worries overall. The code is here to help the community, not to act as bait for arguments about credit. If you have any issue with who I credited where or how, feel free to let me know and I will fix it. Apologies in advance. I try my best, but no one is perfect.

## Credit:
- mxdys for discovery of Antihydra
- Racheline for high-level arithmetic reduction

## Notes:
- I do not understand many of the things in this repository. Practically all of it is research by AI. I am trying to understand it, but I have limited time with my busy school life, and so I haven't gotten around to analysing it much, but I am trying my best. Fortunately, you only have to trust Lean to trust this project, not me haha :3 

You can also check out my brute-force simulation attempt in my other repository: [antihydra-stepper](https://github.com/DannyFoxResearcher/antihydra-stepper).

---

# Let's slay this beast.
