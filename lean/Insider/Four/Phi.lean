/-
The function `φ` of Theorem 17: straight lines between ten corners.
-/
import Insider.Four.Check
import Insider.Lossless
import Insider.PiecewiseLinear

namespace Insider.Four

/-! ### Functions made of straight pieces -/

/-- The line through `(x₀, y₀)` and `(x₁, y₁)`. -/
noncomputable def seg (x₀ y₀ x₁ y₁ x : ℝ) : ℝ := y₀ + (y₁ - y₀) / (x₁ - x₀) * (x - x₀)

theorem seg_left (x₀ y₀ x₁ y₁ : ℝ) : seg x₀ y₀ x₁ y₁ x₀ = y₀ := by unfold seg; ring

theorem seg_right {x₀ x₁ : ℝ} (y₀ y₁ : ℝ) (h : x₀ < x₁) : seg x₀ y₀ x₁ y₁ x₁ = y₁ := by
  unfold seg
  rw [div_mul_cancel₀ _ (sub_ne_zero.2 h.ne')]; ring

/-- Every point between two corners is a mixture of them, and so is the height. -/
theorem seg_mix {x₀ x₁ x : ℝ} (y₀ y₁ : ℝ) (h : x₀ < x₁) (h0 : x₀ ≤ x) (h1 : x ≤ x₁) :
    ∃ t : ℝ, 0 ≤ t ∧ 0 ≤ 1 - t ∧ x = (1 - t) * x₀ + t * x₁ ∧
      seg x₀ y₀ x₁ y₁ x = (1 - t) * y₀ + t * y₁ := by
  have hd : 0 < x₁ - x₀ := sub_pos.2 h
  have e : (x - x₀) / (x₁ - x₀) * (x₁ - x₀) = x - x₀ := div_mul_cancel₀ _ hd.ne'
  refine ⟨(x - x₀) / (x₁ - x₀), div_nonneg (sub_nonneg.2 h0) hd.le, ?_, ?_, ?_⟩
  · rw [sub_nonneg, div_le_one hd]; linarith
  · linear_combination -e
  · unfold seg; ring

/-- The function with corners `(X 0, F 0), ..., (X (n+1), F (n+1))`, linear in between. -/
noncomputable def plf (X F : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => seg (X 0) (F 0) (X 1) (F 1) x
  | n + 1, x => if x ≤ X (n + 1) then plf X F n x
      else seg (X (n + 1)) (F (n + 1)) (X (n + 2)) (F (n + 2)) x

theorem mono_of_step {X : ℕ → ℝ} {n : ℕ} (hX : ∀ j ≤ n, X j < X (j + 1)) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ n + 1) : X a ≤ X b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (hX b (by omega)).le

theorem plf_eq {X F : ℕ → ℝ} : ∀ {n : ℕ}, (∀ j ≤ n, X j < X (j + 1)) → ∀ j ≤ n, ∀ x, X j ≤ x →
    x ≤ X (j + 1) → plf X F n x = seg (X j) (F j) (X (j + 1)) (F (j + 1)) x
  | 0, _, j, hj, x, _, _ => by
    obtain rfl : j = 0 := by omega
    rfl
  | n + 1, hX, j, hj, x, h0, h1 => by
    have hX' : ∀ j ≤ n, X j < X (j + 1) := fun j hj => hX j (by omega)
    rcases Nat.lt_or_ge n j with h | h
    · obtain rfl : j = n + 1 := by omega
      rcases h0.eq_or_lt with h2 | h2
      · subst h2
        rw [plf, if_pos le_rfl, plf_eq hX' n le_rfl _ (hX' n le_rfl).le le_rfl,
          seg_right _ _ (hX' n le_rfl), seg_left]
      · rw [plf, if_neg h2.not_ge]
    · have h2 : x ≤ X (n + 1) := h1.trans (mono_of_step hX (by omega) (by omega))
      rw [plf, if_pos h2]
      exact plf_eq hX' j h x h0 h1

theorem seg_continuous (x₀ y₀ x₁ y₁ : ℝ) : Continuous (seg x₀ y₀ x₁ y₁) := by
  unfold seg; fun_prop

theorem plf_continuous {X F : ℕ → ℝ} : ∀ {n : ℕ}, (∀ j ≤ n, X j < X (j + 1)) →
    Continuous (plf X F n)
  | 0, _ => seg_continuous _ _ _ _
  | n + 1, hX => by
    have hX' : ∀ j ≤ n, X j < X (j + 1) := fun j hj => hX j (by omega)
    have e : plf X F (n + 1) = fun x => if x ≤ X (n + 1) then plf X F n x
        else seg (X (n + 1)) (F (n + 1)) (X (n + 2)) (F (n + 2)) x := rfl
    rw [e]
    refine Continuous.if_le (plf_continuous hX') (seg_continuous _ _ _ _) continuous_id
      continuous_const ?_
    intro x hx
    have hx' : x = X (n + 1) := hx
    rw [hx', plf_eq hX' n le_rfl _ (hX' n le_rfl).le le_rfl, seg_right _ _ (hX' n le_rfl), seg_left]

/-- Find the piece that contains a point. -/
theorem exists_piece {X : ℕ → ℝ} {x : ℝ} {a : ℕ} (h0 : X a ≤ x) : ∀ {b : ℕ}, a < b → x ≤ X b →
    ∃ j, a ≤ j ∧ j < b ∧ X j ≤ x ∧ x ≤ X (j + 1)
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | b + 1, h, h1 => by
    rcases Nat.lt_or_ge a b with h2 | h2
    · rcases le_total x (X b) with h3 | h3
      · obtain ⟨j, j1, j2, j3, j4⟩ := exists_piece h0 h2 h3
        exact ⟨j, j1, by omega, j3, j4⟩
      · exact ⟨b, h2.le, by omega, h3, h1⟩
    · obtain rfl : a = b := by omega
      exact ⟨a, le_rfl, by omega, h0, h1⟩

/-! ### The function `φ` -/

theorem step_nX : ∀ j ≤ 8, nX j < nX (j + 1) := by
  intro j hj
  have hA := pA_bd; have hB := pB_bd; have hC := pC_bd; have hD := pD_bd; have hE := pE_bd
  interval_cases j <;> simp only [nX, Nat.reduceAdd] <;> linarith [hA.1, hA.2, hB.1, hB.2, hC.1,
    hC.2, hD.1, hD.2, hE.1, hE.2]

/-- The function `φ` of Theorem 17: linear between the corners `0, 1, A, B, 2, C, D, E, 3, 4`,
with the values `nF` there. See `phi4_values`. -/
noncomputable def phi4 : ℝ → ℝ := plf nX nF 8

/-- `φ` is linear between neighbouring corners. -/
theorem phi4_seg {j : ℕ} (hj : j < 9) {x : ℝ} (h0 : nX j ≤ x) (h1 : x ≤ nX (j + 1)) :
    phi4 x = seg (nX j) (nF j) (nX (j + 1)) (nF (j + 1)) x :=
  plf_eq step_nX j (by omega) x h0 h1

theorem phi4_nX {j : ℕ} (hj : j < 10) : phi4 (nX j) = nF j := by
  rcases Nat.lt_or_ge j 9 with h | h
  · rw [phi4_seg h le_rfl (step_nX j (by omega)).le, seg_left]
  · obtain rfl : j = 9 := by omega
    rw [phi4_seg (j := 8) (by norm_num) (step_nX 8 le_rfl).le le_rfl,
      seg_right _ _ (step_nX 8 le_rfl)]

/-- The table of values in the proof of Theorem 17. -/
theorem phi4_values : phi4 0 = 0 ∧ phi4 1 = f1 ∧ phi4 pA = 1 ∧ phi4 pB = fB ∧ phi4 2 = f2 ∧
    phi4 pC = fC ∧ phi4 pD = fD ∧ phi4 pE = fE ∧ phi4 3 = f3 ∧ phi4 4 = 0 :=
  ⟨phi4_nX (j := 0) (by norm_num), phi4_nX (j := 1) (by norm_num), phi4_nX (j := 2) (by norm_num),
    phi4_nX (j := 3) (by norm_num), phi4_nX (j := 4) (by norm_num), phi4_nX (j := 5) (by norm_num),
    phi4_nX (j := 6) (by norm_num), phi4_nX (j := 7) (by norm_num), phi4_nX (j := 8) (by norm_num),
    phi4_nX (j := 9) (by norm_num)⟩

theorem phi4_continuous : Continuous phi4 := plf_continuous step_nX

theorem nF_nonneg : ∀ j, 0 ≤ nF j
  | 0 => le_rfl
  | 1 => by have := f1_bd; exact le_of_lt (by linarith [this.1] : 0 < f1)
  | 2 => zero_le_one
  | 3 => by have := fB_bd; exact le_of_lt (by linarith [this.1] : 0 < fB)
  | 4 => by have := f2_bd; exact le_of_lt (by linarith [this.1] : 0 < f2)
  | 5 => by have := fC_bd; exact le_of_lt (by linarith [this.1] : 0 < fC)
  | 6 => by have := fD_bd; exact le_of_lt (by linarith [this.1] : 0 < fD)
  | 7 => by have := fE_bd; exact le_of_lt (by linarith [this.1] : 0 < fE)
  | 8 => by have := f3_bd; exact le_of_lt (by linarith [this.1] : 0 < f3)
  | 9 => le_rfl
  | _ + 10 => le_rfl

theorem nF_pos {j : ℕ} (h0 : 0 < j) (h9 : j < 9) : 0 < nF j := by
  have b1 := f1_bd.1; have bB := fB_bd.1; have b2 := f2_bd.1; have bC := fC_bd.1
  have bD := fD_bd.1; have bE := fE_bd.1; have b3 := f3_bd.1
  interval_cases j <;> simp only [nF] <;> linarith

/-- The corners `st k, ..., st (k+1)` are those in `[k, k+1]`. -/
theorem nX_st : ∀ k ≤ 4, nX (st k) = (k : ℝ) := by
  intro k hk
  interval_cases k <;> simp [nX, st]

theorem st_un {k j : ℕ} (hk : k < 4) (h1 : st k ≤ j) (h2 : j < st (k + 1)) : j < 9 ∧ un j = k := by
  interval_cases k <;> simp only [st, Nat.reduceAdd] at h1 h2 <;> interval_cases j <;>
    exact ⟨by norm_num, rfl⟩

/-- The piece of a belief `x` in `[k, k+1]`. -/
theorem piece_of {k : ℕ} (hk : k < 4) {x : ℝ} (h0 : (k : ℝ) ≤ x) (h1 : x ≤ k + 1) :
    ∃ j, st k ≤ j ∧ j < st (k + 1) ∧ j < 9 ∧ un j = k ∧ nX j ≤ x ∧ x ≤ nX (j + 1) := by
  have hlt : st k < st (k + 1) := by interval_cases k <;> decide
  obtain ⟨j, j1, j2, j3, j4⟩ := exists_piece (X := nX) (x := x) (a := st k)
    (by rwa [nX_st k (by omega)]) hlt (by rw [nX_st (k + 1) (by omega)]; push_cast; exact h1)
  obtain ⟨j5, j6⟩ := st_un hk j1 j2
  exact ⟨j, j1, j2, j5, j6, j3, j4⟩

theorem un_mem : ∀ j < 10, ((un j : ℕ) : ℝ) ≤ nX j ∧ nX j ≤ (un j : ℕ) + 1 := by
  intro j hj
  have hA := pA_bd; have hB := pB_bd; have hC := pC_bd; have hD := pD_bd; have hE := pE_bd
  interval_cases j <;> simp only [nX, un, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;>
    constructor <;> linarith [hA.1, hA.2, hB.1, hB.2, hC.1, hC.2, hD.1, hD.2, hE.1, hE.2]

theorem un_mem' : ∀ j < 9, ((un j : ℕ) : ℝ) ≤ nX (j + 1) ∧ nX (j + 1) ≤ (un j : ℕ) + 1 := by
  intro j hj
  have hA := pA_bd; have hB := pB_bd; have hC := pC_bd; have hD := pD_bd; have hE := pE_bd
  interval_cases j <;> simp only [nX, un, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] <;>
    constructor <;> linarith [hA.1, hA.2, hB.1, hB.2, hC.1, hC.2, hD.1, hD.2, hE.1, hE.2]

theorem phi4_nonneg {x : ℝ} (h0 : 0 ≤ x) (h4 : x ≤ 4) : 0 ≤ phi4 x := by
  obtain ⟨j, -, j2, j3, j4⟩ := exists_piece (X := nX) (a := 0) (b := 9) h0 (by norm_num) h4
  obtain ⟨t, t0, t1, -, e⟩ := seg_mix (nF j) (nF (j + 1)) (step_nX j (by omega)) j3 j4
  rw [phi4_seg j2 j3 j4, e]
  exact add_nonneg (mul_nonneg t1 (nF_nonneg _)) (mul_nonneg t0 (nF_nonneg _))

/-- `φ` is positive strictly between `0` and `4`. -/
theorem phi4_pos {x : ℝ} (h0 : 0 < x) (h4 : x < 4) : 0 < phi4 x := by
  obtain ⟨j, -, j2, j3, j4⟩ := exists_piece (X := nX) (a := 0) (b := 9) h0.le (by norm_num) h4.le
  obtain ⟨t, t0, t1, ex, e⟩ := seg_mix (nF j) (nF (j + 1)) (step_nX j (by omega)) j3 j4
  rw [phi4_seg j2 j3 j4, e]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have h1 : 0 < t := by
      rcases t0.eq_or_lt with h | h
      · rw [← h] at ex; simp [nX] at ex; linarith
      · exact h
    exact add_pos_of_nonneg_of_pos (mul_nonneg t1 (nF_nonneg _)) (mul_pos h1 (nF_pos (by omega) (by omega)))
  · rcases Nat.lt_or_ge j 8 with h8 | h8
    · rcases t0.eq_or_lt with h | h
      · rw [← h]; simpa using nF_pos hj (by omega)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg t1 (nF_nonneg _))
          (mul_pos h (nF_pos (by omega) (by omega)))
    · obtain rfl : j = 8 := by omega
      have h1 : 0 < 1 - t := by
        rcases t1.eq_or_lt with h | h
        · have ht : t = 1 := by linarith
          rw [ht] at ex; simp [nX] at ex; linarith
        · exact h
      exact add_pos_of_pos_of_nonneg (mul_pos h1 (nF_pos (by omega) (by omega)))
        (mul_nonneg t0 (nF_nonneg _))

/-- Each piece, continued as a line, stays below `φ` on its unit interval. -/
theorem support {k : ℕ} (hk : k < 4) {j : ℕ} (h1 : st k ≤ j) (h2 : j < st (k + 1)) {y : ℝ}
    (y0 : (k : ℝ) ≤ y) (y1 : y ≤ k + 1) :
    seg (nX j) (nF j) (nX (j + 1)) (nF (j + 1)) y ≤ phi4 y := by
  have hj9 := (st_un hk h1 h2).1
  have hd := sub_pos.2 (step_nX j (by omega))
  have node : ∀ i, st k ≤ i → i ≤ st (k + 1) → i < 10 →
      seg (nX j) (nF j) (nX (j + 1)) (nF (j + 1)) (nX i) ≤ nF i := by
    intro i i1 i2 i3
    rcases check2 k hk j hj9 i i3 h1 h2 i1 i2 with h | h | h
    · subst h; rw [seg_left]
    · subst h; rw [seg_right _ _ (step_nX j (by omega))]
    · have h3 := Ex.nn_sound enc h
      simp only [cvE, eval_add, eval_sub, eval_mul, xE_eval, gE_eval] at h3
      have h4 : seg (nX j) (nF j) (nX (j + 1)) (nF (j + 1)) (nX i) * (nX (j + 1) - nX j)
          = nF j * (nX (j + 1) - nX j) + (nF (j + 1) - nF j) * (nX i - nX j) := by
        unfold seg; field_simp
      refine le_of_mul_le_mul_right ?_ hd
      linarith
  obtain ⟨i, i1, i2, i3, -, i5, i6⟩ := piece_of hk y0 y1
  obtain ⟨t, t0, t1, ey, e⟩ := seg_mix (nF i) (nF (i + 1)) (step_nX i (by omega)) i5 i6
  rw [phi4_seg i3 i5 i6, e]
  have n1 := mul_le_mul_of_nonneg_left (node i i1 i2.le (by omega)) t1
  have n2 := mul_le_mul_of_nonneg_left (node (i + 1) (by omega) (by omega) (by omega)) t0
  have e2 : seg (nX j) (nF j) (nX (j + 1)) (nF (j + 1)) y
      = (1 - t) * seg (nX j) (nF j) (nX (j + 1)) (nF (j + 1)) (nX i)
        + t * seg (nX j) (nF j) (nX (j + 1)) (nF (j + 1)) (nX (i + 1)) := by
    rw [ey]; unfold seg; ring
  rw [e2]
  exact add_le_add n1 n2

/-- `φ` is in the class `𝒦`: continuous, at least `0`, zero at both ends, and convex between
whole numbers. -/
theorem phi4_inK : InK 4 phi4 where
  cont := phi4_continuous.continuousOn
  nonneg x hx := phi4_nonneg hx.1 (by simpa using hx.2)
  zero := phi4_values.1
  top := by simpa using phi4_values.2.2.2.2.2.2.2.2.2
  convex k hk := by
    refine convexOn_of_support fun t ht => ?_
    obtain ⟨j, j1, j2, j3, -, j5, j6⟩ := piece_of hk ht.1 ht.2
    refine ⟨(nF (j + 1) - nF j) / (nX (j + 1) - nX j), fun y hy => ?_⟩
    refine le_trans (le_of_eq ?_) (support hk j1 j2 hy.1 hy.2)
    rw [phi4_seg j3 j5 j6]; unfold seg; ring

end Insider.Four
