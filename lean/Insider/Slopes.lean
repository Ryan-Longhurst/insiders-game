/-
Uniform bounds for the slopes of solutions of `s χ = L φ + η e` (the use of Lemma 12 in the proof
of Theorem 13).
-/
import Insider.Operator
import Insider.Theorem8
import Mathlib.Analysis.Convex.Slope

open Finset

namespace Insider

variable {m k : ℕ} {φ χ : ℝ → ℝ} {M R c s η : ℝ}

/-- The slope of `φ` at the right end of `I_k` is at most `R` (in terms of chords). -/
def RightSlope (φ : ℝ → ℝ) (k : ℕ) (R : ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0 : ℝ) 1, φ (k + 1) - φ (k + 1 - u) ≤ R * u

/-- The slope of `φ` at the left end of `I_k` is at least `-R` (in terms of chords). -/
def LeftSlope (φ : ℝ → ℝ) (k : ℕ) (R : ℝ) : Prop :=
  ∀ z ∈ Set.Icc (0 : ℝ) 1, φ k - φ (k + z) ≤ R * z

/-- `s χ = L φ + η e` on `[0,m]`. -/
def Step (m : ℕ) (s η : ℝ) (φ χ : ℝ → ℝ) : Prop :=
  ∀ k < m, ∀ z ∈ Set.Icc (0 : ℝ) 1, s * χ (k + z) = LAt m k φ z + η * trap m (k + z)

theorem le_div_of_mul_le {Δ K : ℝ} (hc : 0 < c) (hcs : c ≤ s) (hK : 0 ≤ K) (h : s * Δ ≤ K) :
    Δ ≤ K / c := by
  rw [le_div_iff₀ hc]
  rcases le_total Δ 0 with h0 | h0
  · exact (mul_nonpos_of_nonpos_of_nonneg h0 hc.le).trans hK
  · have := mul_le_mul_of_nonneg_right hcs h0
    linarith

theorem InK.bound_nonneg (hφ : InK m φ) (hM : ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ M) : 0 ≤ M := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) m := ⟨le_rfl, Nat.cast_nonneg m⟩
  exact (hφ.nonneg 0 h0).trans (hM 0 h0)

theorem Step.left (h : Step m s η φ χ) (hφ : InK m φ) (hM : ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ M)
    (hc : 0 < c) (hcs : c ≤ s) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hk : k < m) :
    LeftSlope χ k ((2 * M + 1) / c) := by
  intro z hz
  have hM0 := hφ.bound_nonneg hM
  have h0 := h k hk 0 ⟨le_rfl, zero_le_one⟩
  have h1 := h k hk z hz
  rw [add_zero] at h0
  have h2 := LAt_left hφ hk hM hz
  have h3 := trap_lip (m := m) k (k + z)
  rw [show (k : ℝ) - (k + z) = -z by ring, abs_neg, abs_of_nonneg hz.1] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hη
  have h5 := mul_le_mul_of_nonneg_right hη1 hz.1
  have := le_div_of_mul_le (Δ := χ k - χ (k + z)) (K := (2 * M + 1) * z) hc hcs
    (mul_nonneg (by linarith) hz.1) (by linarith)
  rwa [mul_div_right_comm] at this

theorem Step.right (h : Step m s η φ χ) (hφ : InK m φ) (hM : ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ M)
    (hc : 0 < c) (hcs : c ≤ s) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hk : k < m) (hR0 : 0 ≤ R)
    (hR : 0 < k → RightSlope φ (k - 1) R) : RightSlope χ k ((M + R + 1) / c) := by
  intro u hu
  have hM0 := hφ.bound_nonneg hM
  have hu' : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have h0 := h k hk 1 ⟨zero_le_one, le_rfl⟩
  have h1 := h k hk (1 - u) hu'
  rw [show (k : ℝ) + (1 - u) = k + 1 - u by ring] at h1
  have h2 := LAt_right hφ hk hM hR0 (fun h0 u hu => by
    have := hR h0 u hu
    rwa [Nat.cast_sub h0, Nat.cast_one, sub_add_cancel] at this) hu'
  rw [sub_sub_cancel] at h2
  have h3 := trap_lip (m := m) (k + 1) (k + 1 - u)
  rw [show (k : ℝ) + 1 - (k + 1 - u) = u by ring, abs_of_nonneg hu.1] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hη
  have h5 := mul_le_mul_of_nonneg_right hη1 hu.1
  have := le_div_of_mul_le (Δ := χ (k + 1) - χ (k + 1 - u)) (K := (M + R + 1) * u) hc hcs
    (mul_nonneg (by linarith) hu.1) (by linarith)
  rwa [mul_div_right_comm] at this

/-- A convex function on `I_k` with bounded end slopes is Lipschitz there. -/
theorem lip_of_slopes {S a b : ℝ} (hc : ConvexOn ℝ (Set.Icc (k : ℝ) (k + 1)) φ)
    (hl : LeftSlope φ k a) (hr : RightSlope φ k b) (ha : a ≤ S) (hb : b ≤ S) :
    ∀ x ∈ Set.Icc (k : ℝ) (k + 1), ∀ y ∈ Set.Icc (k : ℝ) (k + 1),
      |φ x - φ y| ≤ S * |x - y| := by
  have main : ∀ x ∈ Set.Icc (k : ℝ) (k + 1), ∀ y ∈ Set.Icc (k : ℝ) (k + 1), x < y →
      |φ x - φ y| ≤ S * (y - x) := by
    intro x hx y hy hxy
    have hk0 : (k : ℝ) ∈ Set.Icc (k : ℝ) (k + 1) := ⟨le_rfl, by linarith⟩
    have hk1 : (k : ℝ) + 1 ∈ Set.Icc (k : ℝ) (k + 1) := ⟨by linarith, le_rfl⟩
    have hd := sub_pos.2 hxy
    have h1 : φ x - φ y ≤ a * (y - x) := by
      rcases hx.1.eq_or_lt with h | h
      · have := hl (y - k) ⟨by linarith [hy.1], by linarith [hy.2]⟩
        rw [add_sub_cancel] at this
        rw [← h]; exact this
      · have h2 := hc.slope_mono_adjacent hk0 hy h hxy
        have h3 := hl (x - k) ⟨by linarith, by linarith [hx.2]⟩
        rw [add_sub_cancel] at h3
        have h4 : -a ≤ (φ x - φ k) / (x - k) := by
          rw [le_div_iff₀ (sub_pos.2 h)]; linarith
        have h5 := h4.trans h2
        rw [le_div_iff₀ hd] at h5
        linarith
    have h1' : φ y - φ x ≤ b * (y - x) := by
      rcases hy.2.eq_or_lt with h | h
      · have := hr (k + 1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        rw [sub_sub_cancel] at this
        rw [h]; exact this
      · have h2 := hc.slope_mono_adjacent hx hk1 hxy h
        have h3 := hr (k + 1 - y) ⟨by linarith, by linarith [hy.1]⟩
        rw [sub_sub_cancel] at h3
        have h4 : (φ (k + 1) - φ y) / (k + 1 - y) ≤ b := by
          rw [div_le_iff₀ (sub_pos.2 h)]; exact h3
        have h5 := h2.trans h4
        rwa [div_le_iff₀ hd] at h5
    have h6 := mul_le_mul_of_nonneg_right ha hd.le
    have h7 := mul_le_mul_of_nonneg_right hb hd.le
    exact abs_le.2 ⟨by linarith, by linarith⟩
  intro x hx y hy
  rcases lt_trichotomy x y with h | h | h
  · rw [abs_sub_comm x y, abs_of_pos (sub_pos.2 h)]; exact main x hx y hy h
  · subst h; simp
  · rw [abs_sub_comm, abs_of_pos (sub_pos.2 h)]; exact main y hy x hx h

/-- The bounds for the slopes at the right ends, one interval after another. -/
noncomputable def Rseq (M c : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (M + Rseq M c k + 1) / c

theorem Rseq_nonneg (hM : 0 ≤ M) (hc : 0 < c) : ∀ k, 0 ≤ Rseq M c k
  | 0 => le_rfl
  | k + 1 => div_nonneg (by linarith [Rseq_nonneg hM hc k]) hc.le

/-- A Lipschitz constant that depends only on `m`, `M` and `c`. -/
noncomputable def Lam (m : ℕ) (M c : ℝ) : ℝ :=
  (2 * M + 1) / c + ∑ k ∈ range m, Rseq M c (k + 1)

theorem Lam_nonneg (hM : 0 ≤ M) (hc : 0 < c) : 0 ≤ Lam m M c :=
  add_nonneg (div_nonneg (by linarith) hc.le) (sum_nonneg fun k _ => Rseq_nonneg hM hc _)

/-- Members of `𝒦` with maximum at most `M` and the slope bounds. -/
structure Tame (m : ℕ) (M c : ℝ) (φ : ℝ → ℝ) : Prop where
  inK : InK m φ
  le : ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ M
  left : ∀ k < m, LeftSlope φ k ((2 * M + 1) / c)
  right : ∀ k < m, RightSlope φ k (Rseq M c (k + 1))

theorem lip_of_all (hM : 0 ≤ M) (hc : 0 < c)
    (hconv : ∀ k < m, ConvexOn ℝ (Set.Icc (k : ℝ) (k + 1)) φ)
    (left : ∀ k < m, LeftSlope φ k ((2 * M + 1) / c))
    (right : ∀ k < m, RightSlope φ k (Rseq M c (k + 1))) : LipOn m (Lam m M c) φ := by
  refine LipOn.of_units fun k hk => ?_
  refine lip_of_slopes (hconv k hk) (left k hk) (right k hk) ?_ ?_
  · exact le_add_of_nonneg_right (sum_nonneg fun k _ => Rseq_nonneg hM hc _)
  · have h1 := single_le_sum (f := fun k => Rseq M c (k + 1))
      (fun k _ => Rseq_nonneg hM hc (k + 1)) (mem_range.2 hk)
    have h2 : 0 ≤ (2 * M + 1) / c := div_nonneg (by linarith) hc.le
    unfold Lam; linarith

theorem Tame.lip (h : Tame m M c φ) (hc : 0 < c) : LipOn m (Lam m M c) φ :=
  lip_of_all (h.inK.bound_nonneg h.le) hc h.inK.convex h.left h.right

/-- One step of the iteration keeps all the bounds, as long as the maximum stays below `M`. -/
theorem Tame.step (hm : 2 ≤ m) (h : Tame m M c φ) (hs : Step m s η φ χ) (hc : 0 < c) (hcs : c ≤ s)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hχ : ∀ X ∈ Set.Icc (0 : ℝ) m, χ X ≤ M) : Tame m M c χ := by
  have hM0 := h.inK.bound_nonneg h.le
  have hs0 : 0 < s := hc.trans_le hcs
  have hm0 : 0 < m := by omega
  have left : ∀ k < m, LeftSlope χ k ((2 * M + 1) / c) := fun k hk =>
    hs.left h.inK h.le hc hcs hη hη1 hk
  have right : ∀ k < m, RightSlope χ k (Rseq M c (k + 1)) := fun k hk =>
    hs.right h.inK h.le hc hcs hη hη1 hk (Rseq_nonneg hM0 hc k) fun h0 => by
      have := h.right (k - 1) (by omega)
      rwa [Nat.sub_add_cancel h0] at this
  have val : ∀ k < m, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      χ (k + z) = 1 / s * (LAt m k φ z + η * trap m (k + z)) := fun k hk z hz => by
    rw [← hs k hk z hz]; field_simp
  have conv : ∀ k < m, ConvexOn ℝ (Set.Icc (k : ℝ) (k + 1)) χ := fun k hk =>
    convexOn_shift (((LAt_convex h.inK hk).add ((trap_convex hm hk).smul hη)).smul
      (one_div_nonneg.2 hs0.le)) fun t ht => val k hk t ht
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨(lip_of_all hM0 hc conv left right).continuousOn, fun x hx => ?_, ?_, ?_, conv⟩,
    hχ, left, right⟩
  · obtain ⟨k, hk, h1, h2⟩ := exists_unit hm0 hx
    have hz : x - k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have := val k hk (x - k) hz
    rw [add_sub_cancel] at this
    rw [this]
    exact mul_nonneg (one_div_nonneg.2 hs0.le)
      (add_nonneg (LAt_nonneg hk h.inK.nonneg hz) (mul_nonneg hη (trap_nonneg hx)))
  · have h1 := val 0 hm0 0 h01
    have h2 := LAt_le_self hm0 h.inK.nonneg h01
    have h3 := LAt_nonneg hm0 h.inK.nonneg h01
    have h4 : trap m 0 = 0 := le_antisymm (trap_le_left _) (trap_nonneg ⟨le_rfl, Nat.cast_nonneg m⟩)
    rw [Nat.cast_zero, add_zero] at h1 h2
    rw [h.inK.zero] at h2
    rw [h1, h4, le_antisymm h2 h3]; ring
  · have hk : m - 1 < m := by omega
    have h1 := val (m - 1) hk 1 h11
    have h2 := LAt_le_self hk h.inK.nonneg h11
    have h3 := LAt_nonneg hk h.inK.nonneg h11
    have h4 : trap m m = 0 :=
      le_antisymm (by simpa using trap_le_right (m := m) m) (trap_nonneg ⟨Nat.cast_nonneg m, le_rfl⟩)
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, sub_add_cancel] at h1 h2
    rw [h.inK.top] at h2
    rw [h1, h4, le_antisymm h2 h3]; ring

/-- A solution of `s φ = L φ + η e` satisfies the bounds. -/
theorem Tame.of_fixed (hφ : InK m φ) (hM : ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ M)
    (hs : Step m s η φ φ) (hc : 0 < c) (hcs : c ≤ s) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    Tame m M c φ := by
  have hM0 := hφ.bound_nonneg hM
  refine ⟨hφ, hM, fun k hk => hs.left hφ hM hc hcs hη hη1 hk, fun k => ?_⟩
  induction k with
  | zero => exact fun hk => hs.right hφ hM hc hcs hη hη1 hk le_rfl fun h => by omega
  | succ k ih =>
    intro hk
    have h1 := Rseq_nonneg hM0 hc (k + 1)
    exact hs.right hφ hM hc hcs hη hη1 hk h1 fun _ => ih (by omega)

theorem Tame.zero (hM : 0 ≤ M) (hc : 0 < c) : Tame m M c fun _ => 0 := by
  refine ⟨⟨continuousOn_const, fun _ _ => le_rfl, rfl, rfl,
    fun k _ => convexOn_const _ (convex_Icc _ _)⟩, fun _ _ => hM, fun k _ z hz => ?_,
    fun k _ u hu => ?_⟩
  · rw [sub_zero]; exact mul_nonneg (div_nonneg (by linarith) hc.le) hz.1
  · rw [sub_zero]; exact mul_nonneg (Rseq_nonneg hM hc _) hu.1

end Insider
