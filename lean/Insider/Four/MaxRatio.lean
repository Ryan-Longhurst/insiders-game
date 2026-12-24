/-
A line in the proof of Theorem 17: the largest value of `W/φ` is `2.0581...`, reached at `C`. Both
functions are linear between neighbouring corners, so it is enough to compare the corners.
-/
import Insider.Four.Upper

namespace Insider.Four

open Ex in
/-- `2 (W(C) φ(X) - W(X) φ(C))` at the corner `j`, seen from the piece `p`. -/
def ratioE (p j : ℕ) : Ex := wlE 2 (xE 5) * gE j - wlE (un p) (xE j) * gE 5

theorem check4' : ∀ p < 9, ((decide (p = 5) || (ratioE p p).nn β 43) &&
    (decide (p = 4) || (ratioE p (p + 1)).nn β 43)) = true := by
  decide +kernel

theorem check4 (p : ℕ) (hp : p < 9) : (p = 5 ∨ (ratioE p p).nn β 43 = true) ∧
    (p = 4 ∨ (ratioE p (p + 1)).nn β 43 = true) := by
  have h := check4' p hp
  simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using h

theorem ratio_node {p j : ℕ} (h : (un p = 2 ∧ j = 5) ∨ (ratioE p j).nn β 43 = true) :
    0 ≤ wline 4 2 pC * nF j - wline 4 (un p : ℤ) (nX j) * fC := by
  rcases h with ⟨h1, rfl⟩ | h
  · rw [h1]; exact le_of_eq (sub_self (wline 4 2 pC * fC)).symm
  · have a := Ex.nn_sound enc h
    simp only [ratioE, eval_sub, eval_mul, wlE_eval (un_lt _),
      wlE_eval (show 2 < 4 by norm_num), xE_eval, gE_eval] at a
    have e1 : nX 5 = pC := rfl
    have e2 : nF 5 = fC := rfl
    have e3 : ((2 : ℕ) : ℤ) = 2 := rfl
    rw [e1, e2, e3] at a
    linarith

theorem W_C : W 4 pC = wline 4 2 pC ∧ wline 4 2 pC = 2 - (pC - 2) / 2 := by
  have h := pC_bd
  constructor
  · have e : ⌊pC⌋ = 2 := Int.floor_eq_iff.2 ⟨by push_cast; linarith [h.1], by push_cast; linarith [h.2]⟩
    unfold W; rw [e]
  · unfold wline; push_cast; ring

theorem W_mul_le {X : ℝ} (h0 : 0 ≤ X) (h4 : X ≤ 4) : W 4 X * fC ≤ W 4 pC * phi4 X := by
  obtain ⟨p, -, p2, p3, p4⟩ := exists_piece (X := nX) (a := 0) (b := 9) h0 (by norm_num) h4
  obtain ⟨t, t0, t1, ex, e⟩ := seg_mix (nF p) (nF (p + 1)) (step_nX p (by omega)) p3 p4
  obtain ⟨c1, c2⟩ := check4 p p2
  have a1 := ratio_node (p := p) (j := p) (c1.imp (fun h => by subst h; exact ⟨rfl, rfl⟩) id)
  have a2 := ratio_node (p := p) (j := p + 1) (c2.imp (fun h => by subst h; exact ⟨rfl, rfl⟩) id)
  have hC : 0 ≤ fC := by have := fC_bd; linarith [this.1]
  refine (mul_le_mul_of_nonneg_right (W_le_wline 4 (un p : ℤ) X) hC).trans ?_
  rw [phi4_seg p2 p3 p4, e, W_C.1]
  have m1 := mul_nonneg t1 a1
  have m2 := mul_nonneg t0 a2
  have e2 : wline 4 (un p : ℤ) X = (1 - t) * wline 4 (un p : ℤ) (nX p)
      + t * wline 4 (un p : ℤ) (nX (p + 1)) := by
    rw [ex]; unfold wline; ring
  rw [e2]
  linarith

/-- **The largest value of `W/φ` is `2.0581...`, reached at `C`.** -/
theorem ratio_max : (∀ x ∈ Set.Ioo (0 : ℝ) 4, W 4 x / phi4 x ≤ W 4 pC / phi4 pC) ∧
    pC ∈ Set.Ioo (0 : ℝ) 4 ∧ 2.0581 < W 4 pC / phi4 pC ∧ W 4 pC / phi4 pC < 2.0582 := by
  obtain ⟨v0, v1, vA, vB, v2, vC, -⟩ := phi4_values
  have h1 := pC_bd; have h2 := fC_bd
  have hC : 0 < fC := by linarith [h2.1]
  rw [vC]
  refine ⟨fun x hx => ?_, ⟨by linarith [h1.1], by linarith [h1.2]⟩, ?_, ?_⟩
  · rw [div_le_div_iff₀ (phi4_pos hx.1 hx.2) hC]
    exact W_mul_le hx.1.le hx.2.le
  · rw [lt_div_iff₀ hC, W_C.1, W_C.2]; linarith [h1.2, h2.2]
  · rw [div_lt_iff₀ hC, W_C.1, W_C.2]; linarith [h1.1, h2.1]

end Insider.Four
