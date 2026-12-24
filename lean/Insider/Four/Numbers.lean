/-
The numbers of the section "Four bids": `√3`, the belief `A`, the rate `r`, and everything that is
computed from them, with rational bounds that Lean checks in exact arithmetic.
Written by a script, which does not have to be trusted.
-/
import Insider.Four.Interval
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

namespace Insider.Four

open Ex

/-- `√3`. -/
noncomputable def w : ℝ := √3

theorem hw : w * w = 3 := Real.mul_self_sqrt (by norm_num)

/-- Rational bounds for all the numbers, in units of `10^(-22)`. The order is that of `val`. -/
def tbl : List (ℤ × ℤ) := [
  (17320508075688772935274, 17320508075688772935275),
  (17408800441576887122270, 17408800441576887122471),
  (6598373727173745517782, 6598373727173745717783),
  (2897832839887874883359, 2897832839887874884299),
  (27320508075688772935273, 27320508075688772935276),
  (28941853107453132140106, 28941853107453132152731),
  (17615376275295362127994, 17615376275295362128184),
  (29011771603556056544123, 29011771603556056549115),
  (8705510486621234637095, 8705510486621234911627),
  (7939208579767781850098, 7939208579767782672534),
  (4083617910118849728766, 4083617910118849779768),
  (4470926553726566069926, 4470926553726566076493),
  (1445455536154584142587, 1445455536154584202460),
  (7928006848121707428232, 7928006848121708020829),
  (3911338768993892497363, 3911338768993892500187),
  (3497461672582994622022, 3497461672582994625169),
  (4396739542522066927274, 4396739542522066927391),
  (3218636732773295200596, 3218636732773295200917),
  (10168111477290645427539, 10168111477290646318662),
  (12522912790449297140930, 12522912790449298466983),
  (4144169103938385546818, 4144169103938385568935),
  (4505885801778028272011, 4505885801778028274608),
  (1349945094283586155962, 1349945094283586181666),
  (8010438827777704415287, 8010438827777705492467),
  (9489393378005268610984, 9489393378005269955147),
  (-69089129251442973182, -69089129251433895994),
  (1747232259239049335125, 1747232259239049720545),
  (-442424612202364666252, -442424612202364007582),
  (8138003088964923983288, 8138003088964968862636),
  (9874938711558441234104, 9874938711558450904638),
  (4591332024192371206344, 4591332024192371487224),
  (2689115884493451005337, 2689115884493464789373),
  (5438847706639926790926, 5438847706639967772972),
  (6958278227382184903350, 6958278227382185589702),
  (2189656871441413334998, 2189656871441414394506),
  (3689118325007070296663, 3689118325007071466947),
  (5180783783401540649940, 5180783783401543156760),
  (1792819848767648100030, 1792819848767651451136),
  (13833660245790202032392, 13833660245790266396681),
  (358702343703247265806, 358702343703366926425),
  (16136395106783089111355, 16136395106783100831344),
  (5744221167655708483270, 5744221167655708483341),
  (6261456395224648557204, 6261456395224649246753)]

def β (i : ℕ) : ℚ × ℚ :=
  (((tbl.getD i (0, 0)).1 : ℚ) / 10000000000000000000000, ((tbl.getD i (0, 0)).2 : ℚ) / 10000000000000000000000)

/-- Three variables. -/
def env {α : Type*} (x y z : α) : ℕ → α
  | 0 => x
  | 1 => y
  | _ => z

theorem enc_env {x y z : ℝ} {p q s : ℚ × ℚ} (hx : (p.1 : ℝ) ≤ x ∧ x ≤ (p.2 : ℝ))
    (hy : (q.1 : ℝ) ≤ y ∧ y ≤ (q.2 : ℝ)) (hz : (s.1 : ℝ) ≤ z ∧ z ≤ (s.2 : ℝ)) :
    Enc (env x y z) (env p q s) 3 := by
  intro i _
  match i with
  | 0 => exact hx
  | 1 => exact hy
  | _ + 2 => exact hz

theorem w_enc : ((β 0).1 : ℝ) ≤ w ∧ w ≤ ((β 0).2 : ℝ) := by
  have e1 : (β 0).1 = 17320508075688772935274 / 10000000000000000000000 := by decide +kernel
  have e2 : (β 0).2 = 17320508075688772935275 / 10000000000000000000000 := by decide +kernel
  rw [e1, e2]
  constructor
  · exact (Real.lt_sqrt_of_sq_lt (by norm_num)).le
  · refine ((Real.sqrt_lt' (by norm_num)).2 (by norm_num)).le

/-- The cubic equation for `A` over `ℚ(√3)`. It says that the plan at `D` has average belief `D`.
`sextic_A` in `Insider/Four/Poly.lean` turns it into the equation printed in the paper. -/
noncomputable def cubic (a : ℝ) : ℝ := (((2*w-4)*a+(7-3*w))*a+(8-2*w))*a+(2*w-14)

def cubE : Ex := (((c 2*v 0-c 4)*v 1+(c 7-c 3*v 0))*v 1+(c 8-c 2*v 0))*v 1+(c 2*v 0-c 14)

theorem cubE_eval (a : ℝ) : cubE.eval (env w a 0) = cubic a := by
  simp only [cubE, eval_c, eval_v, eval_add, eval_sub, eval_mul, Nat.cast_ofNat]
  rfl

theorem zero_enc : (((0, 0) : ℚ × ℚ).1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (((0, 0) : ℚ × ℚ).2 : ℝ) := by simp

theorem pt_enc (q : ℚ) : (((q, q) : ℚ × ℚ).1 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (((q, q) : ℚ × ℚ).2 : ℝ) :=
  ⟨le_rfl, le_rfl⟩

theorem exists_A : ∃ a : ℝ, (((β 1).1 : ℝ) ≤ a ∧ a ≤ ((β 1).2 : ℝ)) ∧ cubic a = 0 := by
  have h1 : cubic ((β 1).1 : ℝ) ≤ 0 := by
    have := Ex.nn_sound (e := c 0 - cubE) (enc_env w_enc (pt_enc (β 1).1) zero_enc) (by decide +kernel)
    rw [eval_sub, cubE_eval, eval_c, Nat.cast_zero] at this
    linarith
  have h2 : 0 ≤ cubic ((β 1).2 : ℝ) := by
    have := Ex.nn_sound (e := cubE) (enc_env w_enc (pt_enc (β 1).2) zero_enc) (by decide +kernel)
    rwa [cubE_eval] at this
  have h3 : ((β 1).1 : ℝ) ≤ ((β 1).2 : ℝ) := by
    exact_mod_cast (by decide +kernel : (β 1).1 ≤ (β 1).2)
  have hc : ContinuousOn cubic (Set.Icc ((β 1).1 : ℝ) ((β 1).2 : ℝ)) := by
    unfold cubic; fun_prop
  obtain ⟨a, ha, h4⟩ := intermediate_value_Icc h3 hc ⟨h1, h2⟩
  exact ⟨a, ⟨ha.1, ha.2⟩, h4⟩

/-- The belief `A = 1.7408800441...` -/
noncomputable def pA : ℝ := exists_A.choose

theorem A_enc : ((β 1).1 : ℝ) ≤ pA ∧ pA ≤ ((β 1).2 : ℝ) := exists_A.choose_spec.1

theorem hG : (((2*w-4)*pA+(7-3*w))*pA+(8-2*w))*pA+(2*w-14) = 0 := exists_A.choose_spec.2

/-- The quartic equation for the rate over `ℚ(√3, A)`: the characteristic equation of the chain
on `1, A, C, D`. -/
noncomputable def quartic (x : ℝ) : ℝ :=
  ((x*(pA-1)-(2-pA))*x*(2*(2-pA))-2*(pA*pA-3))*((2*x-w+1)*(x*pA))-(2*(pA*pA-pA-1)*(2-pA)-2*(pA*pA-3)-(2-pA)*(2-pA))*(2*(2-w))

def quaE : Ex := ((v 2*(v 1-c 1)-(c 2-v 1))*v 2*(c 2*(c 2-v 1))-c 2*(v 1*v 1-c 3))*((c 2*v 2-v 0+c 1)*(v 2*v 1))-(c 2*(v 1*v 1-v 1-c 1)*(c 2-v 1)-c 2*(v 1*v 1-c 3)-(c 2-v 1)*(c 2-v 1))*(c 2*(c 2-v 0))

theorem quaE_eval (x : ℝ) : quaE.eval (env w pA x) = quartic x := by
  simp only [quaE, eval_c, eval_v, eval_add, eval_sub, eval_mul, Nat.cast_ofNat, Nat.cast_one]
  rfl

theorem exists_r : ∃ a : ℝ, (((β 2).1 : ℝ) ≤ a ∧ a ≤ ((β 2).2 : ℝ)) ∧ quartic a = 0 := by
  have h1 : quartic ((β 2).1 : ℝ) ≤ 0 := by
    have := Ex.nn_sound (e := c 0 - quaE) (enc_env w_enc A_enc (pt_enc (β 2).1)) (by decide +kernel)
    rw [eval_sub, quaE_eval, eval_c, Nat.cast_zero] at this
    linarith
  have h2 : 0 ≤ quartic ((β 2).2 : ℝ) := by
    have := Ex.nn_sound (e := quaE) (enc_env w_enc A_enc (pt_enc (β 2).2)) (by decide +kernel)
    rwa [quaE_eval] at this
  have h3 : ((β 2).1 : ℝ) ≤ ((β 2).2 : ℝ) := by
    exact_mod_cast (by decide +kernel : (β 2).1 ≤ (β 2).2)
  have hc : ContinuousOn quartic (Set.Icc ((β 2).1 : ℝ) ((β 2).2 : ℝ)) := by
    unfold quartic; fun_prop
  obtain ⟨a, ha, h4⟩ := intermediate_value_Icc h3 hc ⟨h1, h2⟩
  exact ⟨a, ⟨ha.1, ha.2⟩, h4⟩

/-- The rate `0.6598373727...`. `rate_four` in `Insider/Four/Lower.lean` proves `rate 4 = r`. -/
noncomputable def r : ℝ := exists_r.choose

theorem r_enc : ((β 2).1 : ℝ) ≤ r ∧ r ≤ ((β 2).2 : ℝ) := exists_r.choose_spec.1

theorem hH : ((r*(pA-1)-(2-pA))*r*(2*(2-pA))-2*(pA*pA-3))*((2*r-w+1)*(r*pA))-(2*(pA*pA-pA-1)*(2-pA)-2*(pA*pA-3)-(2-pA)*(2-pA))*(2*(2-w)) = 0 :=
  exists_r.choose_spec.2

/-! ### Everything else, in terms of `√3`, `A` and `r` -/

/-- `A² - A - 1`, the denominator in the formula for `D` -/
noncomputable def pN : ℝ := pA*pA-pA-1

/-- the belief `C = 1 + √3` -/
noncomputable def pC : ℝ := 1+w

/-- the belief `D = A(2A-3)/(A²-A-1)` -/
noncomputable def pD : ℝ := (pA*(2*pA-3)) / (pN)

/-- the belief `B`: the plan `B → {0, A, C}` has average `B` -/
noncomputable def pB : ℝ := ((w-1)*pA+1+w) / ((w-1)*pA+1)

/-- the belief `E`: the plan `E → {B, C, 4}` has average `E` -/
noncomputable def pE : ℝ := (16-14*pB-(2-4*pB)*pC) / (pB*pC-4*pB+4)

/-- `φ(1)` -/
noncomputable def f1 : ℝ := (1) / (r*pA)

/-- `φ(C)` -/
noncomputable def fC : ℝ := (2*(2-w)*f1) / (2*r-w+1)

/-- chance of `D → A` -/
noncomputable def dA : ℝ := (3-pD) / (2-pA)

/-- chance of `D → 4` -/
noncomputable def d4 : ℝ := (pD-2) / (2)

/-- chance of `D → C` -/
noncomputable def dC : ℝ := 1-dA-d4

/-- `φ(D)` -/
noncomputable def fD : ℝ := (dA+dC*fC) / (r)

/-- chance of `A → D` -/
noncomputable def aD : ℝ := (pA-1) / (pD-1)

/-- chance of `A → A` -/
noncomputable def aA : ℝ := pA-1-aD

/-- chance of `B → C` -/
noncomputable def bC : ℝ := (pB-1) / (w)

/-- chance of `B → A` -/
noncomputable def bA : ℝ := pB-1-bC

/-- `φ(B)` -/
noncomputable def fB : ℝ := (bA+bC*fC) / (r)

/-- `φ(2)` -/
noncomputable def f2 : ℝ := ((w-1)*f1+fC) / (w*r)

/-- chance of `E → B` -/
noncomputable def eB : ℝ := (3-pE) / (2-pB)

/-- chance of `E → 4` -/
noncomputable def e4 : ℝ := (pE-2) / (2)

/-- chance of `E → C` -/
noncomputable def eC : ℝ := 1-eB-e4

/-- `φ(E)` -/
noncomputable def fE : ℝ := (eB*fB+eC*fC) / (r)

/-- `φ(3)` -/
noncomputable def f3 : ℝ := (f2) / (2*r)

/-- slope of the line through `(C, φ(C))` and `(D, φ(D))` -/
noncomputable def sg : ℝ := (fD-fC) / (pD-pC)

/-- slope of the line through `(1, φ(1))` and `(A, 1)` -/
noncomputable def ta : ℝ := (1-f1) / (pA-1)

/-- slope of the line through `(1, φ(1))` and `(C, φ(C))` -/
noncomputable def mu : ℝ := (fC-f1) / (w)

/-- slope of the line through `(A, 1)` and `(B, φ(B))` -/
noncomputable def tb : ℝ := (fB-1) / (pB-pA)

/-- slope of the line through `(B, φ(B))` and `(2, φ(2))` -/
noncomputable def rh : ℝ := (f2-fB) / (2-pB)

/-- Lemma 7's weight `a` on piece 1 -/
noncomputable def a1 : ℝ := (1-r) / (pA-1)

/-- Lemma 7's weight `a` on piece 2 -/
noncomputable def a2 : ℝ := (1-(fC+sg*(pA-pC))) / (pA-1)

/-- Lemma 7's weight `b` on piece 2 -/
noncomputable def b2 : ℝ := fC-sg*pC-a2

/-- Lemma 7's weight `b` on piece 3 -/
noncomputable def b3 : ℝ := f1-ta

/-- Lemma 7's weight `a` on piece 3 -/
noncomputable def a3 : ℝ := (f1+ta*(pC-1)-fC) / (w)

/-- Lemma 7's weight `a` on piece 4 -/
noncomputable def a4 : ℝ := (f1+3*mu) / (2)

/-- Lemma 7's weight `b` on piece 5 -/
noncomputable def b5 : ℝ := (f1+ta*(pC-1)-fC) / (w-1)

/-- Lemma 7's weight `a` on piece 5 -/
noncomputable def a5 : ℝ := ((f1+3*ta)-2*b5) / (2)

/-- Lemma 7's weight `b` on piece 6 -/
noncomputable def b6 : ℝ := (1+tb*(pC-pA)-fC) / (w-1)

/-- Lemma 7's weight `a` on piece 6 -/
noncomputable def a6 : ℝ := ((1+tb*(4-pA))-2*b6) / (2)

/-- Lemma 7's weight `b` on piece 7 -/
noncomputable def b7 : ℝ := (fB+rh*(4-pB)) / (2)

/-- `1/A` -/
noncomputable def ia : ℝ := (1) / (pA)

/-- `φ(2)/2` -/
noncomputable def h2 : ℝ := (f2) / (2)

/-- All the numbers in one list. -/
noncomputable def vals : List ℝ := [w, pA, r, pN, pC, pD, pB, pE, f1, fC, dA, d4, dC, fD, aD, aA, bC, bA, fB, f2, eB, e4, eC, fE, f3, sg, ta, mu, tb, rh, a1, a2, b2, b3, a3, a4, b5, a5, b6, a6, b7, ia, h2]

noncomputable def val (i : ℕ) : ℝ := vals.getD i 0

/-- The definitions above, as expressions for the interval calculator. -/
def prog : List (Ex × Ex) := [
  (v 1*v 1-v 1-c 1, c 1),
  (c 1+v 0, c 1),
  (v 1*(c 2*v 1-c 3), v 3),
  ((v 0-c 1)*v 1+c 1+v 0, (v 0-c 1)*v 1+c 1),
  (c 16-c 14*v 6-(c 2-c 4*v 6)*v 4, v 6*v 4-c 4*v 6+c 4),
  (c 1, v 2*v 1),
  (c 2*(c 2-v 0)*v 8, c 2*v 2-v 0+c 1),
  (c 3-v 5, c 2-v 1),
  (v 5-c 2, c 2),
  (c 1-v 10-v 11, c 1),
  (v 10+v 12*v 9, v 2),
  (v 1-c 1, v 5-c 1),
  (v 1-c 1-v 14, c 1),
  (v 6-c 1, v 0),
  (v 6-c 1-v 16, c 1),
  (v 17+v 16*v 9, v 2),
  ((v 0-c 1)*v 8+v 9, v 0*v 2),
  (c 3-v 7, c 2-v 6),
  (v 7-c 2, c 2),
  (c 1-v 20-v 21, c 1),
  (v 20*v 18+v 22*v 9, v 2),
  (v 19, c 2*v 2),
  (v 13-v 9, v 5-v 4),
  (c 1-v 8, v 1-c 1),
  (v 9-v 8, v 0),
  (v 18-c 1, v 6-v 1),
  (v 19-v 18, c 2-v 6),
  (c 1-v 2, v 1-c 1),
  (c 1-(v 9+v 25*(v 1-v 4)), v 1-c 1),
  (v 9-v 25*v 4-v 31, c 1),
  (v 8-v 26, c 1),
  (v 8+v 26*(v 4-c 1)-v 9, v 0),
  (v 8+c 3*v 27, c 2),
  (v 8+v 26*(v 4-c 1)-v 9, v 0-c 1),
  ((v 8+c 3*v 26)-c 2*v 36, c 2),
  (c 1+v 28*(v 4-v 1)-v 9, v 0-c 1),
  ((c 1+v 28*(c 4-v 1))-c 2*v 38, c 2),
  (v 18+v 29*(c 4-v 6), c 2),
  (c 1, v 1),
  (v 19, c 2)]

theorem rel : Rel val 3 prog := by
  simp only [prog, Rel, eval_c, eval_v, eval_add, eval_sub, eval_mul, Nat.cast_ofNat, Nat.cast_one,
    div_one, Nat.reduceAdd]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

theorem base : Enc val β 3 := by
  intro i hi
  match i, hi with
  | 0, _ => exact w_enc
  | 1, _ => exact A_enc
  | 2, _ => exact r_enc

theorem prog_ok : progOK β 3 prog = true := by decide +kernel

/-- The bounds hold for all the numbers. -/
theorem enc : Enc val β 43 := (prog_sound prog 3 base rel prog_ok).2

theorem relM : pN = pA*pA-pA-1 ∧
    pC = 1+w ∧
    pD*(pN) = pA*(2*pA-3) ∧
    pB*((w-1)*pA+1) = (w-1)*pA+1+w ∧
    pE*(pB*pC-4*pB+4) = 16-14*pB-(2-4*pB)*pC ∧
    f1*(r*pA) = 1 ∧
    fC*(2*r-w+1) = 2*(2-w)*f1 ∧
    dA*(2-pA) = 3-pD ∧
    d4*(2) = pD-2 ∧
    dC = 1-dA-d4 ∧
    fD*(r) = dA+dC*fC ∧
    aD*(pD-1) = pA-1 ∧
    aA = pA-1-aD ∧
    bC*(w) = pB-1 ∧
    bA = pB-1-bC ∧
    fB*(r) = bA+bC*fC ∧
    f2*(w*r) = (w-1)*f1+fC ∧
    eB*(2-pB) = 3-pE ∧
    e4*(2) = pE-2 ∧
    eC = 1-eB-e4 ∧
    fE*(r) = eB*fB+eC*fC ∧
    f3*(2*r) = f2 ∧
    sg*(pD-pC) = fD-fC ∧
    ta*(pA-1) = 1-f1 ∧
    mu*(w) = fC-f1 ∧
    tb*(pB-pA) = fB-1 ∧
    rh*(2-pB) = f2-fB ∧
    a1*(pA-1) = 1-r ∧
    a2*(pA-1) = 1-(fC+sg*(pA-pC)) ∧
    b2 = fC-sg*pC-a2 ∧
    b3 = f1-ta ∧
    a3*(w) = f1+ta*(pC-1)-fC ∧
    a4*(2) = f1+3*mu ∧
    b5*(w-1) = f1+ta*(pC-1)-fC ∧
    a5*(2) = (f1+3*ta)-2*b5 ∧
    b6*(w-1) = 1+tb*(pC-pA)-fC ∧
    a6*(2) = (1+tb*(4-pA))-2*b6 ∧
    b7*(2) = fB+rh*(4-pB) ∧
    ia*(pA) = 1 ∧
    h2*(2) = f2 ∧ True := by
  have h := (prog_sound prog 3 base rel prog_ok).1
  simp only [prog, RelM, eval_c, eval_v, eval_add, eval_sub, eval_mul, Nat.cast_ofNat, Nat.cast_one,
    mul_one, Nat.reduceAdd] at h
  exact h

theorem e_pN : pN = pA*pA-pA-1 := relM.1
theorem e_pC : pC = 1+w := relM.2.1
theorem e_pD : pD*(pN) = pA*(2*pA-3) := relM.2.2.1
theorem e_pB : pB*((w-1)*pA+1) = (w-1)*pA+1+w := relM.2.2.2.1
theorem e_pE : pE*(pB*pC-4*pB+4) = 16-14*pB-(2-4*pB)*pC := relM.2.2.2.2.1
theorem e_f1 : f1*(r*pA) = 1 := relM.2.2.2.2.2.1
theorem e_fC : fC*(2*r-w+1) = 2*(2-w)*f1 := relM.2.2.2.2.2.2.1
theorem e_dA : dA*(2-pA) = 3-pD := relM.2.2.2.2.2.2.2.1
theorem e_d4 : d4*(2) = pD-2 := relM.2.2.2.2.2.2.2.2.1
theorem e_dC : dC = 1-dA-d4 := relM.2.2.2.2.2.2.2.2.2.1
theorem e_fD : fD*(r) = dA+dC*fC := relM.2.2.2.2.2.2.2.2.2.2.1
theorem e_aD : aD*(pD-1) = pA-1 := relM.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_aA : aA = pA-1-aD := relM.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_bC : bC*(w) = pB-1 := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_bA : bA = pB-1-bC := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_fB : fB*(r) = bA+bC*fC := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_f2 : f2*(w*r) = (w-1)*f1+fC := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_eB : eB*(2-pB) = 3-pE := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_e4 : e4*(2) = pE-2 := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_eC : eC = 1-eB-e4 := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_fE : fE*(r) = eB*fB+eC*fC := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_f3 : f3*(2*r) = f2 := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_sg : sg*(pD-pC) = fD-fC := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_ta : ta*(pA-1) = 1-f1 := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_mu : mu*(w) = fC-f1 := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_tb : tb*(pB-pA) = fB-1 := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_rh : rh*(2-pB) = f2-fB := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_a1 : a1*(pA-1) = 1-r := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_a2 : a2*(pA-1) = 1-(fC+sg*(pA-pC)) := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_b2 : b2 = fC-sg*pC-a2 := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_b3 : b3 = f1-ta := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_a3 : a3*(w) = f1+ta*(pC-1)-fC := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_a4 : a4*(2) = f1+3*mu := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_b5 : b5*(w-1) = f1+ta*(pC-1)-fC := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_a5 : a5*(2) = (f1+3*ta)-2*b5 := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_b6 : b6*(w-1) = 1+tb*(pC-pA)-fC := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_a6 : a6*(2) = (1+tb*(4-pA))-2*b6 := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_b7 : b7*(2) = fB+rh*(4-pB) := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_ia : ia*(pA) = 1 := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem e_h2 : h2*(2) = f2 := relM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Read off simpler bounds from the table. -/
theorem bd (n : ℕ) (lo hi : ℚ)
    (h : (decide (n < 43) && decide (lo < (β n).1) && decide ((β n).2 < hi)) = true) :
    (lo : ℝ) < val n ∧ val n < (hi : ℝ) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have := enc n h.1.1
  exact ⟨lt_of_lt_of_le (by exact_mod_cast h.1.2) this.1, lt_of_le_of_lt this.2 (by exact_mod_cast h.2)⟩

theorem w_bd : (1.7320508075 : ℝ) < w ∧ w < 1.7320508076 := by
  have h := bd 0 (17320508075 / 10000000000) (17320508076 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem pA_bd : (1.7408800441 : ℝ) < pA ∧ pA < 1.7408800442 := by
  have h := bd 1 (17408800441 / 10000000000) (17408800442 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem r_bd : (0.6598373727 : ℝ) < r ∧ r < 0.6598373728 := by
  have h := bd 2 (6598373727 / 10000000000) (6598373728 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem pN_bd : (0.2897832839 : ℝ) < pN ∧ pN < 0.2897832840 := by
  have h := bd 3 (2897832839 / 10000000000) (2897832840 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem pC_bd : (2.7320508075 : ℝ) < pC ∧ pC < 2.7320508076 := by
  have h := bd 4 (27320508075 / 10000000000) (27320508076 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem pD_bd : (2.8941853107 : ℝ) < pD ∧ pD < 2.8941853108 := by
  have h := bd 5 (28941853107 / 10000000000) (28941853108 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem pB_bd : (1.7615376275 : ℝ) < pB ∧ pB < 1.7615376276 := by
  have h := bd 6 (17615376275 / 10000000000) (17615376276 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem pE_bd : (2.9011771603 : ℝ) < pE ∧ pE < 2.9011771604 := by
  have h := bd 7 (29011771603 / 10000000000) (29011771604 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem f1_bd : (0.8705510486 : ℝ) < f1 ∧ f1 < 0.8705510487 := by
  have h := bd 8 (8705510486 / 10000000000) (8705510487 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem fC_bd : (0.7939208579 : ℝ) < fC ∧ fC < 0.7939208580 := by
  have h := bd 9 (7939208579 / 10000000000) (7939208580 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem dA_bd : (0.4083617910 : ℝ) < dA ∧ dA < 0.4083617911 := by
  have h := bd 10 (4083617910 / 10000000000) (4083617911 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem d4_bd : (0.4470926553 : ℝ) < d4 ∧ d4 < 0.4470926554 := by
  have h := bd 11 (4470926553 / 10000000000) (4470926554 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem dC_bd : (0.1445455536 : ℝ) < dC ∧ dC < 0.1445455537 := by
  have h := bd 12 (1445455536 / 10000000000) (1445455537 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem fD_bd : (0.7928006848 : ℝ) < fD ∧ fD < 0.7928006849 := by
  have h := bd 13 (7928006848 / 10000000000) (7928006849 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem aD_bd : (0.3911338768 : ℝ) < aD ∧ aD < 0.3911338769 := by
  have h := bd 14 (3911338768 / 10000000000) (3911338769 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem aA_bd : (0.3497461672 : ℝ) < aA ∧ aA < 0.3497461673 := by
  have h := bd 15 (3497461672 / 10000000000) (3497461673 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem bC_bd : (0.4396739542 : ℝ) < bC ∧ bC < 0.4396739543 := by
  have h := bd 16 (4396739542 / 10000000000) (4396739543 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem bA_bd : (0.3218636732 : ℝ) < bA ∧ bA < 0.3218636733 := by
  have h := bd 17 (3218636732 / 10000000000) (3218636733 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem fB_bd : (1.0168111477 : ℝ) < fB ∧ fB < 1.0168111478 := by
  have h := bd 18 (10168111477 / 10000000000) (10168111478 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem f2_bd : (1.2522912790 : ℝ) < f2 ∧ f2 < 1.2522912791 := by
  have h := bd 19 (12522912790 / 10000000000) (12522912791 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem eB_bd : (0.4144169103 : ℝ) < eB ∧ eB < 0.4144169104 := by
  have h := bd 20 (4144169103 / 10000000000) (4144169104 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem e4_bd : (0.4505885801 : ℝ) < e4 ∧ e4 < 0.4505885802 := by
  have h := bd 21 (4505885801 / 10000000000) (4505885802 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem eC_bd : (0.1349945094 : ℝ) < eC ∧ eC < 0.1349945095 := by
  have h := bd 22 (1349945094 / 10000000000) (1349945095 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem fE_bd : (0.8010438827 : ℝ) < fE ∧ fE < 0.8010438828 := by
  have h := bd 23 (8010438827 / 10000000000) (8010438828 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem f3_bd : (0.9489393378 : ℝ) < f3 ∧ f3 < 0.9489393379 := by
  have h := bd 24 (9489393378 / 10000000000) (9489393379 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem ta_bd : (0.1747232259 : ℝ) < ta ∧ ta < 0.1747232260 := by
  have h := bd 26 (1747232259 / 10000000000) (1747232260 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem tb_bd : (0.8138003088 : ℝ) < tb ∧ tb < 0.8138003089 := by
  have h := bd 28 (8138003088 / 10000000000) (8138003089 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem rh_bd : (0.9874938711 : ℝ) < rh ∧ rh < 0.9874938712 := by
  have h := bd 29 (9874938711 / 10000000000) (9874938712 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem a1_bd : (0.4591332024 : ℝ) < a1 ∧ a1 < 0.4591332025 := by
  have h := bd 30 (4591332024 / 10000000000) (4591332025 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem a2_bd : (0.2689115884 : ℝ) < a2 ∧ a2 < 0.2689115885 := by
  have h := bd 31 (2689115884 / 10000000000) (2689115885 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem b2_bd : (0.5438847706 : ℝ) < b2 ∧ b2 < 0.5438847707 := by
  have h := bd 32 (5438847706 / 10000000000) (5438847707 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem b3_bd : (0.6958278227 : ℝ) < b3 ∧ b3 < 0.6958278228 := by
  have h := bd 33 (6958278227 / 10000000000) (6958278228 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem a3_bd : (0.2189656871 : ℝ) < a3 ∧ a3 < 0.2189656872 := by
  have h := bd 34 (2189656871 / 10000000000) (2189656872 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem a4_bd : (0.3689118325 : ℝ) < a4 ∧ a4 < 0.3689118326 := by
  have h := bd 35 (3689118325 / 10000000000) (3689118326 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem b5_bd : (0.5180783783 : ℝ) < b5 ∧ b5 < 0.5180783784 := by
  have h := bd 36 (5180783783 / 10000000000) (5180783784 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem a5_bd : (0.1792819848 : ℝ) < a5 ∧ a5 < 0.1792819849 := by
  have h := bd 37 (1792819848 / 10000000000) (1792819849 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem b6_bd : (1.3833660245 : ℝ) < b6 ∧ b6 < 1.3833660246 := by
  have h := bd 38 (13833660245 / 10000000000) (13833660246 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem a6_bd : (0.0358702343 : ℝ) < a6 ∧ a6 < 0.0358702344 := by
  have h := bd 39 (358702343 / 10000000000) (358702344 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem b7_bd : (1.6136395106 : ℝ) < b7 ∧ b7 < 1.6136395107 := by
  have h := bd 40 (16136395106 / 10000000000) (16136395107 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem ia_bd : (0.5744221167 : ℝ) < ia ∧ ia < 0.5744221168 := by
  have h := bd 41 (5744221167 / 10000000000) (5744221168 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩
theorem h2_bd : (0.6261456395 : ℝ) < h2 ∧ h2 < 0.6261456396 := by
  have h := bd 42 (6261456395 / 10000000000) (6261456396 / 10000000000) (by decide +kernel)
  exact ⟨lt_of_eq_of_lt (by norm_num) h.1, lt_of_lt_of_eq h.2 (by norm_num)⟩

end Insider.Four
