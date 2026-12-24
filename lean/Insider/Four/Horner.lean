/-
Polynomials given by their list of coefficients, lowest first: values, differences, and bounds
over an interval. Used to show that a polynomial has only one root in an interval.
-/
import Insider.Four.Interval

namespace Insider.Four

/-- The value at `x` of the polynomial with coefficients `l`, lowest first. -/
def hor {K : Type*} [Ring K] (x : K) : List ℤ → K
  | [] => 0
  | c :: l => (c : K) + x * hor x l

theorem hor_cast (q : ℚ) : ∀ l, ((hor q l : ℚ) : ℝ) = hor (q : ℝ) l
  | [] => by simp [hor]
  | c :: l => by simp [hor, hor_cast q l]

/-- The divided difference. -/
noncomputable def dd (x y : ℝ) : List ℤ → ℝ
  | [] => 0
  | _ :: l => hor x l + y * dd x y l

theorem hor_sub (x y : ℝ) : ∀ l, hor x l - hor y l = (x - y) * dd x y l
  | [] => by simp [hor, dd]
  | c :: l => by
    have := hor_sub x y l
    simp only [hor, dd]
    linear_combination y * this

def hd (l : List (ℚ × ℚ)) : ℚ × ℚ := l.headD (0, 0)

/-- `bs` encloses the values of `l` and of all its tails, for `x` in the given interval. -/
def horOK (x : ℚ × ℚ) : List ℤ → List (ℚ × ℚ) → Bool
  | [], [] => true
  | c :: l, b :: bs => horOK x l bs && decide (b.1 ≤ (c : ℚ) + (mulI x (hd bs)).1) &&
      decide ((c : ℚ) + (mulI x (hd bs)).2 ≤ b.2)
  | _, _ => false

theorem hor_enc {x : ℚ × ℚ} {s : ℝ} (hs : (x.1 : ℝ) ≤ s ∧ s ≤ (x.2 : ℝ)) :
    ∀ (l : List ℤ) (bs : List (ℚ × ℚ)), horOK x l bs = true →
      ((hd bs).1 : ℝ) ≤ hor s l ∧ hor s l ≤ ((hd bs).2 : ℝ)
  | [], [], _ => by simp [hor, hd]
  | [], _ :: _, h => by simp [horOK] at h
  | _ :: _, [], h => by simp [horOK] at h
  | c :: l, b :: bs, h => by
    simp only [horOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h4 := mulI_sound hs (hor_enc hs l bs h1)
    have h2' : (b.1 : ℝ) ≤ (c : ℝ) + ((mulI x (hd bs)).1 : ℝ) := by exact_mod_cast h2
    have h3' : (c : ℝ) + ((mulI x (hd bs)).2 : ℝ) ≤ (b.2 : ℝ) := by exact_mod_cast h3
    have e : hd (b :: bs) = b := rfl
    rw [e]
    simp only [hor]
    constructor <;> linarith [h4.1, h4.2]

/-- `ds` encloses the divided differences of `l` and of all its tails. -/
def ddOK (y : ℚ × ℚ) : List ℤ → List (ℚ × ℚ) → List (ℚ × ℚ) → Bool
  | [], [], [] => true
  | _ :: l, _ :: bs, d :: ds => ddOK y l bs ds && decide (d.1 ≤ (hd bs).1 + (mulI y (hd ds)).1) &&
      decide ((hd bs).2 + (mulI y (hd ds)).2 ≤ d.2)
  | _, _, _ => false

theorem dd_enc {x y : ℚ × ℚ} {s t : ℝ} (hs : (x.1 : ℝ) ≤ s ∧ s ≤ (x.2 : ℝ))
    (ht : (y.1 : ℝ) ≤ t ∧ t ≤ (y.2 : ℝ)) :
    ∀ (l : List ℤ) (bs ds : List (ℚ × ℚ)), horOK x l bs = true → ddOK y l bs ds = true →
      ((hd ds).1 : ℝ) ≤ dd s t l ∧ dd s t l ≤ ((hd ds).2 : ℝ)
  | [], [], [], _, _ => by simp [dd, hd]
  | [], [], _ :: _, _, h => by simp [ddOK] at h
  | [], _ :: _, _, h, _ => by simp [horOK] at h
  | _ :: _, [], _, h, _ => by simp [horOK] at h
  | _ :: _, _ :: _, [], _, h => by simp [ddOK] at h
  | c :: l, b :: bs, d :: ds, h, h' => by
    simp only [horOK, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [ddOK, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h'
    have h4 := mulI_sound ht (dd_enc hs ht l bs ds h.1.1 h1)
    have h5 := hor_enc hs l bs h.1.1
    have h2' : (d.1 : ℝ) ≤ ((hd bs).1 : ℝ) + ((mulI y (hd ds)).1 : ℝ) := by exact_mod_cast h2
    have h3' : ((hd bs).2 : ℝ) + ((mulI y (hd ds)).2 : ℝ) ≤ (d.2 : ℝ) := by exact_mod_cast h3
    have e : hd (d :: ds) = d := rfl
    rw [e]
    simp only [dd]
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-- If the divided difference is never `0`, two roots are equal. -/
theorem root_unique {x y : ℚ × ℚ} {s t : ℝ} (hs : (x.1 : ℝ) ≤ s ∧ s ≤ (x.2 : ℝ))
    (ht : (y.1 : ℝ) ≤ t ∧ t ≤ (y.2 : ℝ)) (l : List ℤ) (bs ds : List (ℚ × ℚ))
    (h1 : horOK x l bs = true) (h2 : ddOK y l bs ds = true)
    (h3 : (decide (0 < (hd ds).1) || decide ((hd ds).2 < 0)) = true) (r1 : hor s l = 0)
    (r2 : hor t l = 0) : s = t := by
  obtain ⟨d1, d2⟩ := dd_enc hs ht l bs ds h1 h2
  have h4 := hor_sub s t l
  rw [r1, r2, sub_zero] at h4
  rcases mul_eq_zero.1 h4.symm with h | h
  · linarith
  · exfalso
    rw [h] at d1 d2
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h3
    rcases h3 with h3 | h3
    · have : (0 : ℝ) < ((hd ds).1 : ℝ) := by exact_mod_cast h3
      linarith
    · have : ((hd ds).2 : ℝ) < 0 := by exact_mod_cast h3
      linarith

end Insider.Four
