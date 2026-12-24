/-
Theorem 17, the opponent's side: `T(W - ε φ) ≤ W - ε r φ` for `0 ≤ ε ≤ 2/5`, so
`0.605 r^n φ ≤ W - V_n`. Together with the insider's side this gives `rate 4 = r` and `L φ = r φ`.
-/
import Insider.Four.Upper
import Insider.Main

namespace Insider.Four

/-- The inequality at the corners, for `ε = 2/5` (multiplied by 10). -/
theorem node_ok {p i j : ℕ} (hp : p < 9) (hi : i < 4) (hj : j < 10) :
    0 ≤ 5 * (2 * wline 4 (un p) (nX j) - 2 * W 4 (nX j) - 2 * pay i (un p) (nX j))
      + 4 * slk p i (nX j) (nF j) := by
  have hW : W 4 (nX j) = wline 4 (un j) (nX j) :=
    W_eq_wline 4 (un j) (by simpa using (un_mem j hj).1) (by simpa using (un_mem j hj).2)
  rcases (Bool.or_eq_true _ _).mp (check1 p hp i hi j hj) with h | h
  · rw [tie_ok p i j (List.mem_of_elem_eq_true h)]
    linarith [pay_add_W_le 4 i (un p) (nX j)]
  · have := Ex.nn_sound enc h
    rwa [SE_eval, ← hW] at this

theorem pay_mix (i j : ℕ) (t x y : ℝ) :
    pay i j ((1 - t) * x + t * y) = (1 - t) * pay i j x + t * pay i j y := by
  unfold pay; split_ifs <;> ring

theorem wline_mix (k : ℤ) (t x y : ℝ) :
    wline 4 k ((1 - t) * x + t * y) = (1 - t) * wline 4 k x + t * wline 4 k y := by
  unfold wline; ring

/-- The same at every belief: both sides are linear between corners. -/
theorem master {p i : ℕ} (hp : p < 9) (hi : i < 4) {X : ℝ} (h0 : 0 ≤ X) (h4 : X ≤ 4) :
    0 ≤ 5 * (2 * wline 4 (un p) X - 2 * W 4 X - 2 * pay i (un p) X) + 4 * slk p i X (phi4 X) := by
  obtain ⟨j, -, j2, j3, j4⟩ := exists_piece (X := nX) (a := 0) (b := 9) h0 (by norm_num) h4
  obtain ⟨t, t0, t1, ex, e⟩ := seg_mix (nF j) (nF (j + 1)) (step_nX j (by omega)) j3 j4
  have u0 := un_mem j (by omega)
  have u1 := un_mem' j j2
  have hW : W 4 X = wline 4 (un j) X :=
    W_eq_wline 4 (un j) (by push_cast; linarith [u0.1]) (by push_cast; linarith [u1.2])
  have hW0 : W 4 (nX j) = wline 4 (un j) (nX j) :=
    W_eq_wline 4 (un j) (by simpa using u0.1) (by simpa using u0.2)
  have hW1 : W 4 (nX (j + 1)) = wline 4 (un j) (nX (j + 1)) :=
    W_eq_wline 4 (un j) (by simpa using u1.1) (by simpa using u1.2)
  have n0 := mul_nonneg t1 (node_ok (j := j) hp hi (by omega))
  have n1 := mul_nonneg t0 (node_ok (j := j + 1) hp hi (by omega))
  rw [hW0] at n0
  rw [hW1] at n1
  refine (add_nonneg n0 n1).trans (le_of_eq ?_)
  rw [hW, phi4_seg j2 j3 j4, e, ex]
  unfold slk
  simp only [pay_mix, wline_mix]
  ring

theorem weights {p : ℕ} (hp : p < 9) : 0 ≤ pa p ∧ 0 ≤ pb p ∧ 2 * (pa p + pb p) ≤ 5 := by
  have hc := check3 p hp
  simp only [Bool.and_eq_true] at hc
  have a1 := Ex.nn_sound enc hc.1.1.2
  have a2 := Ex.nn_sound enc hc.1.2
  have a3 := Ex.nn_sound enc hc.2
  simp only [eval_sub, eval_add, eval_mul, eval_c, aE_eval, bE_eval, Nat.cast_ofNat] at a1 a2 a3
  exact ⟨a1, a2, by linarith⟩

theorem low_high {p : ℕ} (hp : p < 9) : (un p = 0 → pa p = 0) ∧ (un p + 1 = 4 → pb p = 0) := by
  interval_cases p <;> simp [un, pa, pb]

/-- One round of the four-bid game shrinks an error `ε φ` by a factor `r` at most, for all
`ε ≤ 2/5`. -/
theorem T_phi4_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 2 / 5) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (4 : ℕ)) :
    T 4 (fun X => W 4 X - ε * phi4 X) x ≤ W 4 x - ε * (r * phi4 x) := by
  have hx4 : x ≤ 4 := by simpa using hx.2
  obtain ⟨p, -, p2, p3, p4⟩ := exists_piece (X := nX) (a := 0) (b := 9) hx.1 (by norm_num) hx4
  have u0 := un_mem p (by omega)
  have u1 := un_mem' p p2
  have hW : W 4 x = wline 4 (un p) x :=
    W_eq_wline 4 (un p) (by push_cast; linarith [u0.1]) (by push_cast; linarith [u1.2])
  obtain ⟨wa, wb, wab⟩ := weights p2
  obtain ⟨lo, hi⟩ := low_high p2
  have hk := un_lt p
  have y1 : 0 ≤ 1 - ε * (pa p + pb p) := by
    have := mul_le_mul_of_nonneg_right hε1 (add_nonneg wa wb)
    linarith
  have main := lemma2 (m := 4) (by norm_num) (f := fun X => W 4 X - ε * phi4 X)
    (y := fun j => three (un p) (ε * pa p) (1 - ε * (pa p + pb p)) (ε * pb p) j)
    (c₀ := (un p : ℝ) * (4 - un p) / 2 - un p * ((4 - 2 * un p - 1) / 2) - ε * pc0 p)
    (c₁ := (4 - 2 * (un p : ℝ) - 1) / 2 - ε * pc1 p) (x := x) ?_ ?_ ?_ hx
  · refine main.trans (le_of_eq ?_)
    rw [hW, ← line_eq p2 p3 p4]
    unfold wline; push_cast; ring
  · intro j
    simp only [three]
    split_ifs
    exacts [mul_nonneg hε wa, y1, mul_nonneg hε wb, le_rfl]
  · have := sum_three hk (A := ε * pa p) (B := 1 - ε * (pa p + pb p)) (C := ε * pb p)
      (fun h => by rw [lo h, mul_zero]) (fun h => by rw [hi h, mul_zero]) (fun _ => 1)
    simp only [mul_one] at this
    rw [this]; ring
  · intro i X hX
    have hX4 : X ≤ 4 := by simpa using hX.2
    rw [h_three hk lo hi]
    have g := pay_add_W_le 4 i (un p) X
    have M := mul_nonneg hε (master p2 i.2 hX.1 hX4)
    have G := mul_nonneg (by linarith : 0 ≤ 2 - 5 * ε) (sub_nonneg.2 g)
    unfold slk at M
    unfold wline at M G
    push_cast at M G
    linarith

/-- The start of the induction: `V_1 ≤ W - 0.605 r φ`. -/
theorem V1_four_le : ∀ x ∈ Set.Icc (0 : ℝ) (4 : ℕ), V 4 1 x ≤ W 4 x - 0.605 * r * phi4 x := by
  intro x hx
  have hx4 : x ≤ 4 := by simpa using hx.2
  obtain ⟨p, -, p2, p3, p4⟩ := exists_piece (X := nX) (a := 0) (b := 9) hx.1 (by norm_num) hx4
  obtain ⟨t, t0, t1, ex, e⟩ := seg_mix (nF p) (nF (p + 1)) (step_nX p (by omega)) p3 p4
  have u0 := un_mem p (by omega)
  have u1 := un_mem' p p2
  have hW : W 4 x = wline 4 (un p) x :=
    W_eq_wline 4 (un p) (by push_cast; linarith [u0.1]) (by push_cast; linarith [u1.2])
  have hc := check3 p p2
  simp only [Bool.and_eq_true] at hc
  have a1 := Ex.nn_sound enc hc.1.1.1.1.2
  have a2 := Ex.nn_sound enc hc.1.1.1.2
  simp only [startE, eval_sub, eval_mul, eval_c, eval_v, wlE_eval (un_lt _), xE_eval, gE_eval,
    val_2, Nat.cast_ofNat] at a1 a2
  have m1 := mul_nonneg t1 a1
  have m2 := mul_nonneg t0 a2
  have e2 : wline 4 (un p) x = (1 - t) * wline 4 (un p) (nX p) + t * wline 4 (un p) (nX (p + 1)) := by
    rw [ex, wline_mix]
  have low := V1_le_low (m := 4) (by norm_num) hx
  have high := V1_le_high (m := 4) (by norm_num) hx
  push_cast at low high
  rw [hW, phi4_seg p2 p3 p4, e, e2]
  by_cases h : p < 4
  · simp only [h, ite_true, xE_eval] at m1 m2
    rw [ex] at low ⊢
    linarith
  · simp only [h, ite_false, eval_sub, eval_c, xE_eval, Nat.cast_ofNat] at m1 m2
    rw [ex] at high ⊢
    linarith

/-- **Theorem 17, left-hand inequality.** -/
theorem lower {n : ℕ} (hn : 1 ≤ n) :
    ∀ x ∈ Set.Icc (0 : ℝ) 4, 0.605 * r ^ n * phi4 x ≤ W 4 x - V 4 n x := by
  intro x hx
  exact corollary9b_of_T (m := 4) (ρ := r) (c := 0.605) (ε₀ := 2 / 5) (by norm_num)
    phi4_inK.nonneg r_pos.le r_lt_one.le (by norm_num)
    (fun ε e0 e1 x hx => T_phi4_le e0 e1 hx) V1_four_le (by linarith [r_bd.2]) n hn x
    (by simpa using hx)

/-- The rate for four bids is the number `r` defined in `Insider/Four/Numbers.lean`. -/
theorem rate_four : rate 4 = r := by
  refine (rate_unique (m := 4) (by norm_num) r_pos ⟨phi4, fun x h0 h4 => phi4_pos h0
    (by simpa using h4), 0.605, 2.06, by norm_num, by norm_num, fun n hn x hx => ?_⟩).symm
  have hx' : x ∈ Set.Icc (0 : ℝ) 4 := by simpa using hx
  exact ⟨lower hn x hx', upper n x hx'⟩

/-- **Theorem 17, the two-sided bound.** For all `n ≥ 1` and all beliefs `x` in `[0,4]`,
`0.605 r₄^n φ(x) ≤ W(x) - V_n(x) ≤ 2.06 r₄^n φ(x)`. -/
theorem theorem17_bounds {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 4) :
    0.605 * rate 4 ^ n * phi4 x ≤ W 4 x - V 4 n x ∧
      W 4 x - V 4 n x ≤ 2.06 * rate 4 ^ n * phi4 x := by
  rw [rate_four]; exact ⟨lower hn x hx, upper n x hx⟩

/-! ### `φ` is an eigenfunction -/

/-- The multipliers of Lemma 7 on piece `p`. -/
theorem mult {p : ℕ} (hp : p < 9) :
    Mult 4 (un p) phi4 (pc0 p + pc1 p * un p) (pc1 p) (pa p) (pb p) := by
  obtain ⟨wa, wb, -⟩ := weights hp
  obtain ⟨lo, hi⟩ := low_high hp
  have hk := un_lt p
  have hk' : ((un p : ℕ) : ℝ) + 1 ≤ 4 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ (un p : ℕ) := Nat.cast_nonneg _
  have key : ∀ i, i < 4 → un p ≤ i + 1 → i ≤ un p + 1 → ∀ X : ℝ, (i : ℝ) ≤ X → X ≤ i + 1 →
      0 ≤ slk p i X (phi4 X) := by
    intro i h1 h2 h3 X h4 h5
    have hi4 : (i : ℝ) + 1 ≤ 4 := by exact_mod_cast h1
    have := master hp h1 (le_trans (Nat.cast_nonneg i) h4) (h5.trans hi4)
    have e := lemma3a_eq 4 (un p) i h2 h3 h4 h5
    unfold D at e
    linarith
  refine ⟨wa, wb, lo, hi, fun h0 t ht => ?_, fun t ht => ?_, fun h1 t ht => ?_⟩
  · obtain ⟨i, hi'⟩ : ∃ i, un p = i + 1 := ⟨un p - 1, by omega⟩
    have hc : ((un p : ℕ) : ℝ) = i + 1 := by rw [hi']; push_cast; ring
    have := key i (by omega) (by omega) (by omega) (un p + t) (by linarith [ht.1]) (by linarith [ht.2])
    unfold slk at this
    rw [hi'] at this ⊢
    simp only [Nat.add_sub_cancel, pay, lt_irrefl, ite_false, show ¬ i + 1 < i by omega,
      show i < i + 1 by omega, show ¬ i + 1 + 1 < i by omega, show i < i + 1 + 1 by omega,
      ite_true] at this
    push_cast at this ⊢
    linarith
  · have := key (un p) hk (by omega) (by omega) (un p + t) (by linarith [ht.1]) (by linarith [ht.2])
    unfold slk at this
    have e2 : pay (un p) (un p) (un p + t) = 0 := by simp [pay]
    have e3 : pay (un p) (un p + 1) (un p + t) = 1 - t := by simp [pay]
    have e1 : pa p * pay (un p) (un p - 1) (un p + t) = pa p * t := by
      rcases Nat.eq_zero_or_pos (un p) with h | h
      · rw [lo h]; ring
      · rw [show pay (un p) (un p - 1) (un p + t) = t by
          simp [pay, show un p - 1 < un p by omega]]
    rw [e2, e3, sub_zero, sub_zero, e1] at this
    linarith
  · have := key (un p + 1) h1 (by omega) (by omega) (un p + t) (by push_cast; linarith [ht.1])
      (by push_cast; linarith [ht.2])
    unfold slk at this
    have e2 : pay (un p + 1) (un p) (un p + t) = t - 1 := by simp [pay]
    have e3 : pay (un p + 1) (un p + 1) (un p + t) = 0 := by simp [pay]
    have e1 : pay (un p + 1) (un p - 1) (un p + t) = t - 1 := by
      simp [pay, show un p - 1 < un p + 1 by omega]
    rw [e1, e2, e3] at this
    linarith

/-- `L φ = r₄ φ` on `[0,4]`: `φ` is an eigenfunction of the operator `L` of Definition 4. -/
theorem phi4_eigen : ∀ x ∈ Set.Icc (0 : ℝ) 4, L 4 phi4 x = rate 4 * phi4 x := by
  intro x hx
  obtain ⟨k, hk, h0, h1⟩ := exists_unit (m := 4) (by norm_num) (x := x) (by simpa using hx)
  obtain ⟨p, -, -, p3, p4, p5, p6⟩ := piece_of hk h0 h1
  have hz : x - k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have e := L_eq phi4_inK hk hz
  have up := L_phi4_le k hk _ hz
  rw [add_sub_cancel] at e up
  rw [e, rate_four]
  refine le_antisymm up ?_
  rw [← line_eq p3 p5 p6]
  subst p4
  refine le_trans (le_of_eq ?_) ((mult p3).le_LAt hk hz)
  ring

end Insider.Four
