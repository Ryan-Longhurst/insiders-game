/-
A small verified interval calculator, used for the many strict inequalities of the section
"Four bids". An expression is evaluated twice: once in the real numbers, and once with rational
lower and upper bounds. `Ex.iv_sound` says that the second answer encloses the first.
`prog_sound` does the same for a list of definitions `x_n = p_n / q_n`, each of which may use the
earlier ones.
-/
import Insider.Game

namespace Insider.Four

/-- Expressions built from whole numbers and variables. -/
inductive Ex where
  | c (k : ℕ) : Ex
  | v (i : ℕ) : Ex
  | add (a b : Ex) : Ex
  | sub (a b : Ex) : Ex
  | mul (a b : Ex) : Ex

instance : Add Ex := ⟨Ex.add⟩
instance : Sub Ex := ⟨Ex.sub⟩
instance : Mul Ex := ⟨Ex.mul⟩

/-- The real value of an expression. -/
noncomputable def Ex.eval (ρ : ℕ → ℝ) : Ex → ℝ
  | .c k => (k : ℝ)
  | .v i => ρ i
  | .add a b => a.eval ρ + b.eval ρ
  | .sub a b => a.eval ρ - b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

section
variable (ρ : ℕ → ℝ) (a b : Ex)
theorem eval_c (k : ℕ) : (Ex.c k).eval ρ = (k : ℝ) := rfl
theorem eval_v (i : ℕ) : (Ex.v i).eval ρ = ρ i := rfl
theorem eval_add : (a + b).eval ρ = a.eval ρ + b.eval ρ := rfl
theorem eval_sub : (a - b).eval ρ = a.eval ρ - b.eval ρ := rfl
theorem eval_mul : (a * b).eval ρ = a.eval ρ * b.eval ρ := rfl
end

/-- The product of two rational intervals. -/
def mulI (x y : ℚ × ℚ) : ℚ × ℚ :=
  (min (min (x.1 * y.1) (x.1 * y.2)) (min (x.2 * y.1) (x.2 * y.2)),
   max (max (x.1 * y.1) (x.1 * y.2)) (max (x.2 * y.1) (x.2 * y.2)))

/-- Rational bounds for an expression, from bounds `β` for the variables. -/
def Ex.iv (β : ℕ → ℚ × ℚ) : Ex → ℚ × ℚ
  | .c k => ((k : ℚ), (k : ℚ))
  | .v i => β i
  | .add a b => ((a.iv β).1 + (b.iv β).1, (a.iv β).2 + (b.iv β).2)
  | .sub a b => ((a.iv β).1 - (b.iv β).2, (a.iv β).2 - (b.iv β).1)
  | .mul a b => mulI (a.iv β) (b.iv β)

/-- All variables have an index below `m`. -/
def Ex.fits (m : ℕ) : Ex → Bool
  | .c _ => true
  | .v i => decide (i < m)
  | .add a b => a.fits m && b.fits m
  | .sub a b => a.fits m && b.fits m
  | .mul a b => a.fits m && b.fits m

/-- `β` encloses the first `m` variables. -/
def Enc (ρ : ℕ → ℝ) (β : ℕ → ℚ × ℚ) (m : ℕ) : Prop :=
  ∀ i < m, ((β i).1 : ℝ) ≤ ρ i ∧ ρ i ≤ ((β i).2 : ℝ)

theorem mul_between {a b x : ℝ} (t : ℝ) (h1 : a ≤ x) (h2 : x ≤ b) :
    min (a * t) (b * t) ≤ x * t ∧ x * t ≤ max (a * t) (b * t) := by
  rcases le_total 0 t with h | h
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 h),
      (mul_le_mul_of_nonneg_right h2 h).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 h),
      (mul_le_mul_of_nonpos_right h1 h).trans (le_max_left _ _)⟩

theorem mul_between' {a b x : ℝ} (t : ℝ) (h1 : a ≤ x) (h2 : x ≤ b) :
    min (t * a) (t * b) ≤ t * x ∧ t * x ≤ max (t * a) (t * b) := by
  have := mul_between t h1 h2
  rwa [mul_comm a, mul_comm b, mul_comm x] at this

theorem mulI_sound {x y : ℚ × ℚ} {s t : ℝ} (hs : (x.1 : ℝ) ≤ s ∧ s ≤ (x.2 : ℝ))
    (ht : (y.1 : ℝ) ≤ t ∧ t ≤ (y.2 : ℝ)) :
    ((mulI x y).1 : ℝ) ≤ s * t ∧ s * t ≤ ((mulI x y).2 : ℝ) := by
  obtain ⟨l1, u1⟩ := mul_between t hs.1 hs.2
  obtain ⟨l2, u2⟩ := mul_between' (x.1 : ℝ) ht.1 ht.2
  obtain ⟨l3, u3⟩ := mul_between' (x.2 : ℝ) ht.1 ht.2
  simp only [mulI, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  exact ⟨(min_le_min l2 l3).trans l1, u1.trans (max_le_max u2 u3)⟩

theorem Ex.iv_sound {ρ : ℕ → ℝ} {β : ℕ → ℚ × ℚ} {m : ℕ} (h : Enc ρ β m) (e : Ex)
    (hb : e.fits m = true) : ((e.iv β).1 : ℝ) ≤ e.eval ρ ∧ e.eval ρ ≤ ((e.iv β).2 : ℝ) := by
  induction e with
  | c k => simp [Ex.iv, Ex.eval]
  | v i => exact h i (of_decide_eq_true hb)
  | add a b iha ihb =>
    simp only [Ex.fits, Bool.and_eq_true] at hb
    have h1 := iha hb.1
    have h2 := ihb hb.2
    simp only [Ex.iv, Ex.eval, Rat.cast_add]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  | sub a b iha ihb =>
    simp only [Ex.fits, Bool.and_eq_true] at hb
    have h1 := iha hb.1
    have h2 := ihb hb.2
    simp only [Ex.iv, Ex.eval, Rat.cast_sub]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  | mul a b iha ihb =>
    simp only [Ex.fits, Bool.and_eq_true] at hb
    exact mulI_sound (iha hb.1) (ihb hb.2)

/-- The test "`e` is at least `0`". -/
def Ex.nn (β : ℕ → ℚ × ℚ) (m : ℕ) (e : Ex) : Bool := e.fits m && decide (0 ≤ (e.iv β).1)

theorem Ex.nn_sound {ρ : ℕ → ℝ} {β : ℕ → ℚ × ℚ} {m : ℕ} (h : Enc ρ β m) {e : Ex}
    (hb : e.nn β m = true) : 0 ≤ e.eval ρ := by
  simp only [Ex.nn, Bool.and_eq_true, decide_eq_true_eq] at hb
  refine le_trans ?_ (e.iv_sound h hb.1).1
  exact_mod_cast hb.2

/-! ### Lists of definitions -/

/-- The bounds `β m` are right for `p / q`, where `s = (p, q)`. -/
def stepOK (β : ℕ → ℚ × ℚ) (m : ℕ) (s : Ex × Ex) : Bool :=
  s.1.fits m && s.2.fits m && decide (0 < (s.2.iv β).1) &&
  decide ((β m).1 * (s.2.iv β).1 ≤ (s.1.iv β).1) && decide ((β m).1 * (s.2.iv β).2 ≤ (s.1.iv β).1) &&
  decide ((s.1.iv β).2 ≤ (β m).2 * (s.2.iv β).1) && decide ((s.1.iv β).2 ≤ (β m).2 * (s.2.iv β).2)

def progOK (β : ℕ → ℚ × ℚ) : ℕ → List (Ex × Ex) → Bool
  | _, [] => true
  | m, s :: l => stepOK β m s && progOK β (m + 1) l

/-- `x_m = p / q` for the entries of the list, in order. -/
def Rel (ρ : ℕ → ℝ) : ℕ → List (Ex × Ex) → Prop
  | _, [] => True
  | m, s :: l => ρ m = s.1.eval ρ / s.2.eval ρ ∧ Rel ρ (m + 1) l

/-- The same without division. -/
def RelM (ρ : ℕ → ℝ) : ℕ → List (Ex × Ex) → Prop
  | _, [] => True
  | m, s :: l => ρ m * s.2.eval ρ = s.1.eval ρ ∧ RelM ρ (m + 1) l

theorem step_sound {ρ : ℕ → ℝ} {β : ℕ → ℚ × ℚ} {m : ℕ} (h : Enc ρ β m) {s : Ex × Ex}
    (hs : stepOK β m s = true) (hr : ρ m = s.1.eval ρ / s.2.eval ρ) :
    ρ m * s.2.eval ρ = s.1.eval ρ ∧ Enc ρ β (m + 1) := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨b1, b2⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩ := hs
  obtain ⟨p1, p2⟩ := s.1.iv_sound h b1
  obtain ⟨q1, q2⟩ := s.2.iv_sound h b2
  have h0' : (0 : ℝ) < ((s.2.iv β).1 : ℝ) := by exact_mod_cast h0
  have h1' : ((β m).1 : ℝ) * ((s.2.iv β).1 : ℝ) ≤ ((s.1.iv β).1 : ℝ) := by exact_mod_cast h1
  have h2' : ((β m).1 : ℝ) * ((s.2.iv β).2 : ℝ) ≤ ((s.1.iv β).1 : ℝ) := by exact_mod_cast h2
  have h3' : ((s.1.iv β).2 : ℝ) ≤ ((β m).2 : ℝ) * ((s.2.iv β).1 : ℝ) := by exact_mod_cast h3
  have h4' : ((s.1.iv β).2 : ℝ) ≤ ((β m).2 : ℝ) * ((s.2.iv β).2 : ℝ) := by exact_mod_cast h4
  have hd : 0 < s.2.eval ρ := h0'.trans_le q1
  refine ⟨by rw [hr]; exact div_mul_cancel₀ _ hd.ne', fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h5 | h5
  · exact h i h5
  · subst h5
    rw [hr]
    constructor
    · rw [le_div_iff₀ hd]
      exact ((mul_between' ((β i).1 : ℝ) q1 q2).2.trans (max_le h1' h2')).trans p1
    · rw [div_le_iff₀ hd]
      exact p2.trans ((le_min h3' h4').trans (mul_between' ((β i).2 : ℝ) q1 q2).1)

theorem prog_sound {ρ : ℕ → ℝ} {β : ℕ → ℚ × ℚ} : ∀ (l : List (Ex × Ex)) (m : ℕ), Enc ρ β m →
    Rel ρ m l → progOK β m l = true → RelM ρ m l ∧ Enc ρ β (m + l.length)
  | [], _, h, _, _ => ⟨trivial, h⟩
  | s :: l, m, h, hr, hp => by
    simp only [progOK, Bool.and_eq_true] at hp
    obtain ⟨h1, h2⟩ := step_sound h hp.1 hr.1
    obtain ⟨h3, h4⟩ := prog_sound l (m + 1) h2 hr.2 hp.2
    refine ⟨⟨h1, h3⟩, ?_⟩
    rw [List.length_cons, show m + (l.length + 1) = m + 1 + l.length by omega]
    exact h4

end Insider.Four
