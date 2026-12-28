# Lean proof of the exact rate in the insider's game

Every numbered theorem, lemma, proposition and corollary of [the paper](paper/insider.pdf) and all three of its tables are proved in Lean 4 with Mathlib. No theorem is assumed.

- `theorem1_full`: for every m ≥ 3 the error W − V_n lies between two positive multiples of r_m^n φ, where Lφ = r_m φ and r_m < cos(π/m).
- `repeated_game_value`: V_n is the value of the actual n-round game with strategies.
- `Four.rate_four_root`, `Four.P24_irreducible`: r_4 is a root of an explicit irreducible polynomial of degree 24.

**Lean excerpt**

```lean
theorem theorem1_full (hm : 3 ≤ m) :
    0 < rate m ∧ rate m < 1 ∧ rate m < Real.cos (Real.pi / m) ∧
    ∃ φ : ℝ → ℝ, (∃ Λ : ℝ, 0 ≤ Λ ∧ LipOn m Λ φ) ∧ φ 0 = 0 ∧ φ m = 0 ∧
      (∀ k < m, ConvexOn ℝ (Set.Icc (k : ℝ) (k + 1)) φ) ∧ (∀ x : ℝ, 0 < x → x < m → 0 < φ x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) m, L m φ x = rate m * φ x) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) m,
        c * rate m ^ n * φ x ≤ W m x - V m n x ∧ W m x - V m n x ≤ C * rate m ^ n * φ x

theorem repeated_game_value (hm : 0 < m) (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (∃ σhigh σlow : Strategy m, ∀ τ, V m n (m * p) ≤ profit p n σhigh σlow τ) ∧
    (∃ τ : Strategy m, ∀ σhigh σlow, profit p n σhigh σlow τ ≤ V m n (m * p))
```

The first is in [`Full.lean`](lean/Insider/Full.lean) and the second in [`Repeated.lean`](lean/Insider/Repeated.lean). The proofs are left out here.

## Conditions the proofs meet

1. No `sorry`, `admit`, `native_decide` or new axiom anywhere in the sources.
2. Every proof file is imported by [`lean/Insider.lean`](lean/Insider.lean).
3. The only axioms used, directly or through Mathlib, are `propext`, `Classical.choice` and `Quot.sound`. This is checked for **every** declaration by [`ProofAudit.lean`](lean/ProofAudit.lean), and shown for each headline theorem by [`AxiomCheck.lean`](lean/AxiomCheck.lean).
4. Lean's kernel accepts every file a second time when it is replayed with `leanchecker`.
5. Lean 4.37.1 and Mathlib v4.37.1 are pinned, so the result can be repeated.

## Check

Install [`elan`](https://github.com/leanprover/elan), which fetches the right version of Lean. Then, from the main folder:

```bash
(cd lean && lake exe cache get)
bash scripts/verify_lean.sh
```

The first line downloads the compiled Mathlib files. Do not skip it, because compiling Mathlib yourself takes hours. The script then checks all five conditions. Add `--no-replay` to leave out the kernel replay, which is the slow part.

**On Windows,** use Git Bash, and copy the repository to a short path such as `C:\insider` first, because long folder names make the Mathlib download fail. The script checks one file at a time, and most files need 1 to 1.5 GB of memory.

## Scope

Lean checks that each statement *as written in Lean* is proved. It cannot check that the Lean statement says the same as the paper, or that a result is new. A reader still has to compare the definitions, which are short and are listed below. The proofs do not need to be read.

Not covered:

- **The exact chains for m = 5, 6 and 7.** The paper's beliefs there are algebraic numbers. Lean checks nearby chains whose beliefs are fractions, less than 10⁻³⁰ away. All 15 printed decimals of the top eigenvalues are the same. The exact chains are certified by `scripts/chains.py`.
- **Infinitely many beliefs per bid.** The paper remarks that plans may be general probability measures. Lean covers finitely many beliefs per bid, which is all that chains need.
- **Kreps's formula** for m = 3 beyond 10 rounds, and everything else that the paper quotes from other papers.
- Informal remarks and the open questions.
- The numbers that describe how our Python programs worked, such as the 355 inequalities behind Theorem 17. Lean uses its own list of inequalities.

## Statement by statement

The numbers are those in the paper dated December 2026. Files are in [`lean/Insider/`](lean/Insider/).

| Paper | Lean theorem | File | Notes |
|---|---|---|---|
| Set-up: the maximum in (3) exists | `T_attained`, `V_attained` | `Concave.lean` | for continuous f, and so for every V_n |
| Set-up: T is monotone, V_n is concave | `T_mono`, `V_concave` | `OneRound.lean`, `Concave.lean` | |
| Set-up: V_n is the value of the n-round game | `repeated_game_value` | `Repeated.lean` | see "The game" below |
| **Theorem 1** | `theorem1_full` | `Full.lean` | exactly as printed, with r_m written `rate m`; the proof is in `Main.lean` |
| The earlier bound cos(π/m)^n, equation (2) | `cos_bound` | `Full.lean` | |
| r_m is well defined | `rate_unique` | `Main.lean` | |
| Limit of (W − V_n)(x)^(1/n), after Theorem 1 | `root_limit` | `Table.lean` | |
| V_n → W, after Theorem 1 | `V_tendsto_W` | `Table.lean` | uniformly on [0,m] |
| **Table 1**, the proved ranges for m = 3 to 7 | `table3` to `table7` | `Table.lean` | the same 13-digit numbers as in the paper |
| Table 1, the last two columns | `table1_cos`, `table1_last` | `Values/Small.lean` | |
| Introduction: V_n increases, and one round is enough for m = 2 | `V_mono_succ`, `two_bids` | `Values/Small.lean` | |
| Introduction: 13/10 if losing bids are hidden | `Hidden.hidden_value` | `Values/Hidden.lean` | for the actual game with strategies |
| Lemma 2 | `lemma2` | `Game.lean` | a converse is in `lemma2_converse` |
| Lemma 3 | `lemma3a_mid`, `lemma3a_up`, `lemma3a_down`, `lemma3a_eq`, `lemma3b`, `lemma3c` | `OneRound.lean` | |
| V_n ≤ W, after Lemma 3 | `V_le_W` | `OneRound.lean` | |
| Section 3: the errors W − V_n belong to 𝒦 | `error_inK` | `Values/Small.lean` | |
| Definition 4: the minimum exists | `LAt_attained` | `Concave.lean` | |
| After Definition 4: another plan that loses nothing | `other_plan` | `Values/Small.lean` | an example with m = 4 that bids k − 2 |
| After Definition 4: several beliefs per bid change nothing | `several_beliefs` | `Chains/Several.lean` | for finitely many beliefs |
| Lemma 5 | `lemma5` | `Lossless.lean` | |
| Lemma 6 | `lemma6_inK`, `lemma6`, `LAt_glue`, `lemma6_split` | `Lemma6.lean`, `Operator.lean` | all parts |
| Lemma 7 | `Mult.le_LAt` (weak half), `lemma7` | `Multipliers.lean`, `Lemma7.lean` | for Lipschitz φ, with all the bounds; see below |
| **Theorem 8** | `theorem8` | `Theorem8.lean` | with the paper's constant 1/(4M + 3Λ) |
| Corollary 9 | `corollary9a`, `corollary9b` | `Rates.lean`, `Start.lean` | |
| Lemma 10 | `lemma10` | `Start.lean` | with an explicit constant; the last sentence is proved inside `two_sided` |
| Lemma 11, second half | `L_sig_le` | `Supersolution.lean` | |
| Lemma 11, first half | `lemma11_first` | `Values/Small.lean` | the paper's function e is `tent`; `trap_super` is a sharper version for another function ([notes](lean/PROOF_NOTES.md), 3d) |
| Lemma 12 | `LAt_left`, `LAt_right` | `Theorem8.lean` | in terms of chords; −2M instead of −3M |
| **Theorem 13** | `theorem13` | `Eigen.lean` | by a different proof, without Schauder's theorem; r ≥ 1/4 in `rate_bounds` |
| Proposition 14 | `proposition14` | `Main.lean` | |
| **Theorem 15** (belief chains) | `theorem15` | `Chains/Infimum.lean` | r_m is the infimum over all chains |
| φ is linear on the first and last interval | `straight_ends` | `Chains/Ends.lean` | |
| Question 1: attained for m = 3 and m = 4 | `attained_three`, `Four.chain4` | `Chains/Three.lean`, `Four/ChainLink.lean` | |
| The chains with 8, 23 and 42 beliefs | `chain5`, `chain6`, `chain7` | `Chains/Chain5.lean` to `Chain7.lean` | for rational beliefs close to the paper's; see below |
| Question 2: (1 − cos(π/m))m² → π²/2 | `cos_limit` | `Values/Small.lean` | |
| Proposition 16 | `proposition16`, `rate_three` | `ThreeBidsLower.lean`, `Table.lean` | both bounds, for all n ≥ 1 and all beliefs, and r₃ = (√3 − 1)/2 |
| Kreps's formula, after Proposition 16 | `kreps_formula` | `Values/Table3.lean` | only for 2 ≤ n ≤ 10 |
| **Theorem 17**: the rate for four bids | `Four.rate_four_root`, `Four.rate_four_unique`, `Four.rate_four_decimals`, `Four.P24_irreducible`, `Four.rate_four_degree` | `Four/Degree.lean` | a root of the appendix polynomial, all 30 decimals, degree 24 |
| Theorem 17: the bounds 0.605 and 2.06 | `Four.theorem17_bounds` | `Four/Lower.lean` | with φ = `Four.phi4`, described by `Four.phi4_seg` and `Four.phi4_values` |
| Theorem 17: Lφ = r₄φ, and the largest value of W/φ | `Four.phi4_eigen`, `Four.ratio_max` | `Four/Lower.lean`, `Four/MaxRatio.lean` | |
| **Table 2** and the numbers in that section | `Four.table2`, `Four.beliefs`, `Four.belief_decimals`, `Four.chance_decimals`, `Four.phi_table`, `Four.moves_top` | `Four/Chain.lean` | |
| Proposition 18 | `proposition18` | `Main.lean` | for any Lipschitz ψ in 𝒦 that is at least a positive multiple of min(x, m−x) |
| Certified rates, the certificates | `RateCert.rate` | `Certificate.lean` | any certificate that passes the check gives a two-sided bound |
| **Table 3** | `values_three`, `values_four`, `values_five` | `Values/Table3.lean` | every entry; also the values quoted in [DETAILS.md](DETAILS.md) (`values_readme`) |
| The exact solutions at every belief | `exact3_1` to `exact3_10`, `exact4_1` to `exact4_8`, `exact5_1` to `exact5_5` | `Values/M3N1.lean` to `Values/M5N5.lean` | V_n is the lowest of a list of explicit lines |

**A correction that came from this check.** An earlier draft stated Lemma 7 for every φ in 𝒦. That is false: φ must be Lipschitz, which is all the paper ever uses. Lean has a counterexample (`lemma7_needs_lipschitz`), and the paper now states the condition. Several proofs here are simpler than those in the paper. They are described in words in [`PROOF_NOTES.md`](lean/PROOF_NOTES.md).

## Definitions to compare with the paper

| Paper | Lean | File |
|---|---|---|
| W, equation (1) | `W`, with `W_int` (values at whole numbers) and `W_eq_wline` (linear in between) | `Game.lean` |
| a plan at belief x | `Plan` | `Game.lean` |
| g_j, just before equation (3) | `Plan.g` | `Game.lean` |
| T, equation (3) | `T` | `Game.lean` |
| V_n | `V` | `Game.lean` |
| h_i^y | `h` | `Game.lean` |
| the set 𝒦 | `InK` | `Lossless.lean` |
| lossless plan, (P1), (P2) | `LPlan` | `Lossless.lean` |
| Lφ(k+z) | `LAt m k φ z`, and `L m φ x` as a function of x | `Lossless.lean`, `Operator.lean` |
| (D−), (D0), (D+) | `Mult` | `Multipliers.lean` |
| r_m | `rate`, with `rate_unique` | `Main.lean` |
| the exact solutions | `IsLowest`, `lin` | `Values/Checker.lean` |
| a plan where a bid may lead to several beliefs | `SPlan` | `Chains/Defs.lean` |
| a chain, its matrix P, the top eigenvalue | `Chain`, `Chain.P`, `topEig` | `Chains/Defs.lean` |
| the appendix polynomial | `Four.P24` | `Four/Degree.lean` |
| the n-round game | `Mix`, `Strategy`, `total`, `profit` | `Repeated.lean` |

**The game.** In `Repeated.lean` a strategy chooses a mixed bid from 0, ..., m−1 for every history, where the history is the list of both bids in all earlier rounds. The insider has one strategy for each worth of the share (0 or m). The opponent has one strategy, because they do not know the worth. `repeated_game_value` says: for every n and every probability p, the insider has strategies that earn at least V_n(mp) against every opponent, and the opponent has a strategy that holds every insider to at most V_n(mp).

## The certificates

`lean/tools/make_certificates.py` turns `certificates/rates/m3.json` to `m7.json` of the main repository into `Insider/Cert3.lean` to `Insider/Cert7.lean`. `lean/tools/make_values.py` turns `certificates/games/m3.json` to `m5.json` into the 23 files `Insider/Values/M3N1.lean` to `M5N5.lean`. Neither script has to be trusted. Lean checks the finished data itself in exact arithmetic, with checkers that are proved to be sound (`RateCert.sound` and `level_sound`). To run them again, from the folder `lean/`:

```
python tools/make_certificates.py ../certificates/rates Insider
python tools/make_values.py ../certificates/games Insider/Values
```

## Credit

The Lean files were written by Claude, an AI system made by Anthropic, in Ryan Longhurst's project. They use [Mathlib](https://github.com/leanprover-community/mathlib4) and no other Lean source. No mathematician has read them yet.
