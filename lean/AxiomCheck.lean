/-
Prints the axioms used by every main theorem. Run with `lake env lean AxiomCheck.lean` after
`lake build`. The only names that should appear are `propext`, `Classical.choice` and `Quot.sound`,
the three standard axioms of Lean. A gap in a proof would show up here as `sorryAx`.
-/
import Insider

open Insider

#print axioms repeated_game_value
#print axioms V_attained
#print axioms LAt_attained
#print axioms theorem1
#print axioms rate_unique
#print axioms V_tendsto_W
#print axioms root_limit
#print axioms lemma2
#print axioms lemma2_converse
#print axioms lemma3a_mid
#print axioms lemma3a_up
#print axioms lemma3a_down
#print axioms lemma3a_eq
#print axioms lemma3b
#print axioms lemma3c
#print axioms V_le_W
#print axioms lemma5
#print axioms LAt_glue
#print axioms lemma6_inK
#print axioms lemma6
#print axioms lemma6_split
#print axioms Mult.le_LAt
#print axioms strong_duality
#print axioms lemma7
#print axioms lemma7_needs_lipschitz
#print axioms Mult.T_le
#print axioms theorem8
#print axioms corollary9a
#print axioms corollary9b
#print axioms lemma10
#print axioms trap_super
#print axioms L_sig_le
#print axioms LAt_left
#print axioms LAt_right
#print axioms theorem13
#print axioms rate_bounds
#print axioms proposition14
#print axioms proposition16
#print axioms rate_three
#print axioms proposition18
#print axioms RateCert.rate
#print axioms table3
#print axioms table4
#print axioms table5
#print axioms table6
#print axioms table7
#print axioms T_mono
#print axioms V_concave
#print axioms T_attained
#print axioms W_int
#print axioms W_eq_wline
#print axioms two_sided
#print axioms RateCert.sound
#print axioms Mult.bounded
#print axioms L_cusp
