/-
Section 6 of the paper: the opponent's half of Proposition 16.

The paper checks 120 inequalities between numbers in `ℚ(√3)` by computer. Here they are the
`4 (intervals) × 3 (bids) × 5 (nodes) × 2 (ends of the range of ε)` cases below.
-/
import Insider.ThreeBids
import Mathlib.Data.Fin.VecNotation

open Finset

namespace Insider

/-- An affine function that is non-negative at both ends of an interval is non-negative on it. -/
theorem aff_nonneg {c d p q X : ℝ} (hp : 0 ≤ c + d * p) (hq : 0 ≤ c + d * q) (h1 : p ≤ X)
    (h2 : X ≤ q) : 0 ≤ c + d * X := by
  rcases le_total 0 d with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h1 h]
  · nlinarith [mul_le_mul_of_nonpos_left h2 h]

/-- Lemma 2 written out for `m = 3`. -/
theorem lemma2_three {f : ℝ → ℝ} {y₀ y₁ y₂ c₀ c₁ : ℝ} (h0 : 0 ≤ y₀) (h1 : 0 ≤ y₁) (h2 : 0 ≤ y₂)
    (hs : y₀ + y₁ + y₂ = 1)
    (b0 : ∀ X ∈ Set.Icc (0 : ℝ) 3, f X ≤ (c₀ - y₁ - 2 * y₂) + (c₁ + y₁ + y₂) * X)
    (b1 : ∀ X ∈ Set.Icc (0 : ℝ) 3, f X ≤ (c₀ + y₀ - 2 * y₂) + (c₁ - y₀ + y₂) * X)
    (b2 : ∀ X ∈ Set.Icc (0 : ℝ) 3, f X ≤ (c₀ + 2 * y₀ + 2 * y₁) + (c₁ - y₀ - y₁) * X)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 3) : T 3 f x ≤ c₀ + c₁ * x := by
  refine lemma2 (m := 3) (by norm_num) (y := ![y₀, y₁, y₂]) ?_ ?_ ?_ (by simpa using hx)
  · intro j; fin_cases j <;> simpa
  · simpa [Fin.sum_univ_three] using hs
  · intro i X hX
    have hX' : X ∈ Set.Icc (0 : ℝ) 3 := by simpa using hX
    rw [h_eq, Fin.sum_univ_three]
    fin_cases i
    · have := b0 X hX'
      simp [pay]; linarith
    · have := b1 X hX'
      simp [pay]; linarith
    · have := b2 X hX'
      simp [pay]; linarith

/-- `W - ε φ` lies below a line on `[0,3]` as soon as it does so at `0, 1, √3, 2, 3`. -/
theorem below_of_nodes {ε r₀ r₁ : ℝ} (n0 : 0 ≤ r₀) (n1 : 1 - ε * (1 + √3 / 3) ≤ r₀ + r₁)
    (ns : 1 - ε ≤ r₀ + r₁ * √3) (n2 : 1 - ε * (1 + 2 * √3 / 3) ≤ r₀ + r₁ * 2)
    (n3 : 0 ≤ r₀ + r₁ * 3) : ∀ X ∈ Set.Icc (0 : ℝ) 3, W 3 X - ε * phi3 X ≤ r₀ + r₁ * X := by
  intro X hX
  have hs := sq3
  have h3 := s3_lo
  have h4 := s3_hi
  have w0 := W_le_wline 3 0 X
  have w1 := W_le_wline 3 1 X
  have w2 := W_le_wline 3 2 X
  unfold wline at w0 w1 w2; norm_num at w0 w1 w2
  rcases le_total X 1 with h | h
  · rw [phi3_eq1 h]
    have := aff_nonneg (c := r₀) (d := r₁ - 1 + ε * (1 + √3 / 3)) (p := 0) (q := 1)
      (by linarith) (by linarith) hX.1 h
    linarith
  rcases le_total X √3 with h' | h'
  · rw [phi3_eq2 h h']
    have := aff_nonneg (c := r₀ - 1 + ε * (1 + (3 + √3) / 6 * √3)) (d := r₁ - ε * ((3 + √3) / 6))
      (p := 1) (q := √3)
      (by have : ε * (√3 * √3) = ε * 3 := by rw [hs]
          linarith) (by linarith) h h'
    linarith
  rcases le_total X 2 with h'' | h''
  · rw [phi3_eq3 h' h'']
    have := aff_nonneg (c := r₀ - 1 + ε * (1 - (2 + 4 * √3 / 3) * √3))
      (d := r₁ + ε * (2 + 4 * √3 / 3)) (p := √3) (q := 2) (by linarith)
      (by have : ε * (√3 * √3) = ε * 3 := by rw [hs]
          linarith) h' h''
    linarith
  · rw [phi3_eq4 h'']
    have := aff_nonneg (c := r₀ - 3 + ε * ((1 + 2 * √3 / 3) * 3))
      (d := r₁ + 1 - ε * (1 + 2 * √3 / 3)) (p := 2) (q := 3) (by linarith) (by linarith) h'' hX.2
    linarith

/-- The largest error allowed: `(1 - 1/√3) ρ`. -/
theorem eps3 : (1 - 1 / √3) * rho3 = (2 * √3 - 3) / 3 := by
  rw [inv_s3]; unfold rho3; linear_combination (-1 / 6 : ℝ) * sq3

/-- One round of the three-bid game shrinks an error `ε φ` by a factor `ρ` at most. -/
theorem T_phi3_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ (1 - 1 / √3) * rho3) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 3) :
    T 3 (fun X => W 3 X - ε * phi3 X) x ≤ W 3 x - ε * (rho3 * phi3 x) := by
  rw [eps3] at hε1
  have hs := sq3
  have h3 := s3_lo
  have h4 := s3_hi
  -- products of `ε` with powers of `√3`
  have es : ε * √3 * √3 = 3 * ε := by linear_combination ε * hs
  have p1 := mul_nonneg hε (sub_nonneg.2 h3.le)
  have p2 := mul_nonneg hε (sub_nonneg.2 h4.le)
  rcases le_total x 1 with h | h
  · -- `[0,1]`: bid `0`
    have hW : W 3 x = wline 3 (0 : ℤ) x := W_eq_wline 3 0 (by simpa using hx.1) (by simpa using h)
    have := lemma2_three (f := fun X => W 3 X - ε * phi3 X) (y₀ := 1) (y₁ := 0) (y₂ := 0)
      (c₀ := 0) (c₁ := 1 - ε * (√3 / 3)) zero_le_one le_rfl le_rfl (by norm_num)
      (below_of_nodes (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (below_of_nodes (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (below_of_nodes (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)) hx
    refine this.trans (le_of_eq ?_)
    rw [hW, phi3_eq1 h]; unfold rho3 wline; push_cast
    linear_combination (ε * x / 6) * hs
  rcases le_total x √3 with h' | h'
  · -- `[1,√3]`: bid `0` with chance `√3 ε / 2`, else `1`
    have hW : W 3 x = wline 3 (1 : ℤ) x :=
      W_eq_wline 3 1 (by simpa using h) (by push_cast; linarith)
    have := lemma2_three (f := fun X => W 3 X - ε * phi3 X) (y₀ := √3 / 2 * ε)
      (y₁ := 1 - √3 / 2 * ε) (y₂ := 0)
      (c₀ := 1 - ε * (√3 / 2)) (c₁ := ε * (√3 / 6)) (by positivity) (by linarith) le_rfl (by ring)
      (below_of_nodes (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (below_of_nodes (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (below_of_nodes (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)) hx
    refine this.trans (le_of_eq ?_)
    rw [hW, phi3_eq2 h h']; unfold rho3 wline; push_cast
    linear_combination (ε * (√3 + 2 - x) / 12) * hs
  rcases le_total x 2 with h'' | h''
  · -- `[√3,2]`: bid `2` with chance `(3+√3) ε / 2`, else `1`
    have hW : W 3 x = wline 3 (1 : ℤ) x :=
      W_eq_wline 3 1 (by simpa using h) (by push_cast; linarith)
    have := lemma2_three (f := fun X => W 3 X - ε * phi3 X) (y₀ := 0)
      (y₁ := 1 - (3 + √3) / 2 * ε) (y₂ := (3 + √3) / 2 * ε)
      (c₀ := 1 + ε * ((√3 + 3) / 2)) (c₁ := -(ε * (1 + √3 / 3))) le_rfl (by linarith)
      (by positivity) (by ring)
      (below_of_nodes (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (below_of_nodes (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (below_of_nodes (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)) hx
    refine this.trans (le_of_eq ?_)
    rw [hW, phi3_eq3 h' h'']; unfold rho3 wline; push_cast
    linear_combination (-ε * (2 / 3 * √3 - 2 / 3 * x) - ε / 3) * hs
  · -- `[2,3]`: bid `2`
    have hW : W 3 x = wline 3 (2 : ℤ) x :=
      W_eq_wline 3 2 (by simpa using h'') (by push_cast; linarith [hx.2])
    have := lemma2_three (f := fun X => W 3 X - ε * phi3 X) (y₀ := 0) (y₁ := 0) (y₂ := 1)
      (c₀ := 3 - ε * ((3 + √3) / 2)) (c₁ := -1 + ε * ((3 + √3) / 6)) le_rfl le_rfl zero_le_one
      (by norm_num)
      (below_of_nodes (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (below_of_nodes (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
      (below_of_nodes (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)) hx
    refine this.trans (le_of_eq ?_)
    rw [hW, phi3_eq4 h'']; unfold rho3 wline; push_cast
    linear_combination (ε * (3 - x) / 3) * hs

/-- The four bounds on `V_1` in the proof of Lemma 10. -/
theorem V1_three {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 3) :
    V 3 1 x ≤ 2 / 3 * x ∧ V 3 1 x ≤ 1 / 2 + 1 / 6 * x ∧ V 3 1 x ≤ 1 - 1 / 6 * x ∧
      V 3 1 x ≤ 2 / 3 * (3 - x) := by
  have h1 : V 3 1 x = T 3 (fun _ => 0) x := rfl
  rw [h1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := lemma2_three (f := fun _ => 0) (y₀ := 1) (y₁ := 0) (y₂ := 0) (c₀ := 0) (c₁ := 2 / 3)
      (by norm_num) le_rfl le_rfl (by norm_num) (fun X hX => by linarith [hX.1, hX.2])
      (fun X hX => by linarith [hX.1, hX.2]) (fun X hX => by linarith [hX.1, hX.2]) hx
    linarith
  · exact lemma2_three (f := fun _ => 0) (y₀ := 1 / 2) (y₁ := 1 / 2) (y₂ := 0)
      (by norm_num) (by norm_num) le_rfl (by norm_num) (fun X hX => by linarith [hX.1, hX.2])
      (fun X hX => by linarith [hX.1, hX.2]) (fun X hX => by linarith [hX.1, hX.2]) hx
  · have := lemma2_three (f := fun _ => 0) (y₀ := 1 / 2) (y₁ := 0) (y₂ := 1 / 2) (c₀ := 1)
      (c₁ := -(1 / 6))
      (by norm_num) le_rfl (by norm_num) (by norm_num) (fun X hX => by linarith [hX.1, hX.2])
      (fun X hX => by linarith [hX.1, hX.2]) (fun X hX => by linarith [hX.1, hX.2]) hx
    linarith
  · have := lemma2_three (f := fun _ => 0) (y₀ := 0) (y₁ := 0) (y₂ := 1) (c₀ := 2)
      (c₁ := -(2 / 3)) le_rfl le_rfl
      (by norm_num) (by norm_num) (fun X hX => by linarith [hX.1, hX.2])
      (fun X hX => by linarith [hX.1, hX.2]) (fun X hX => by linarith [hX.1, hX.2]) hx
    linarith

/-- The start of the induction: `V_1 ≤ W - (1 - 1/√3) ρ φ`. There is equality at `x = 2`. -/
theorem V1_three_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (3 : ℕ)) :
    V 3 1 x ≤ W 3 x - (1 - 1 / √3) * rho3 * phi3 x := by
  have hx' : x ∈ Set.Icc (0 : ℝ) 3 := by simpa using hx
  obtain ⟨b1, b2, b3, b4⟩ := V1_three hx'
  have hs := sq3
  have h3 := s3_lo
  have h4 := s3_hi
  rw [eps3]
  rcases le_total x 1 with h | h
  · have hW : W 3 x = wline 3 (0 : ℤ) x := W_eq_wline 3 0 (by simpa using hx'.1) (by simpa using h)
    rw [hW, phi3_eq1 h]; unfold wline; push_cast
    have := aff_nonneg (c := 0) (d := 1 / 3 - (√3 - 1) / 3) (p := 0) (q := 1) (by linarith)
      (by linarith) hx'.1 h
    linear_combination b1 + this + (2 * x / 9) * hs
  rcases le_total x √3 with h' | h'
  · have hW : W 3 x = wline 3 (1 : ℤ) x :=
      W_eq_wline 3 1 (by simpa using h) (by push_cast; linarith)
    rw [hW, phi3_eq2 h h']; unfold wline; push_cast
    have e : (2 * √3 - 3) / 3 * (1 + (3 + √3) / 6 * (√3 - x))
        = (√3 - 1) / 3 - (√3 - 1) / 6 * (x - 1) := by
      linear_combination ((2 * √3 + 3 - 2 * x) / 18) * hs
    rw [e]
    have := aff_nonneg (c := 1 / 2 - (√3 - 1) / 3 - (√3 - 1) / 6) (d := (√3 - 1) / 6 - 1 / 6)
      (p := 1) (q := 2) (by linarith) (by linarith) h (by linarith)
    linarith
  rcases le_total x 2 with h'' | h''
  · have hW : W 3 x = wline 3 (1 : ℤ) x :=
      W_eq_wline 3 1 (by simpa using h) (by push_cast; linarith)
    rw [hW, phi3_eq3 h' h'']; unfold wline; push_cast
    have e : (2 * √3 - 3) / 3 * (1 + (2 + 4 * √3 / 3) * (x - √3))
        = 1 / 3 - 2 / 3 * (2 - x) := by
      linear_combination ((8 * x - 8 * √3) / 9) * hs
    rw [e]; linarith
  · have hW : W 3 x = wline 3 (2 : ℤ) x :=
      W_eq_wline 3 2 (by simpa using h'') (by push_cast; linarith [hx'.2])
    rw [hW, phi3_eq4 h'']; unfold wline; push_cast
    have e : (2 * √3 - 3) / 3 * ((1 + 2 * √3 / 3) * (3 - x)) = 1 / 3 * (3 - x) := by
      linear_combination (4 * (3 - x) / 9) * hs
    rw [e]; linarith

/-- **Proposition 16, left-hand inequality.** -/
theorem proposition16_lower {n : ℕ} (hn : 1 ≤ n) :
    ∀ x ∈ Set.Icc (0 : ℝ) 3, (1 - 1 / √3) * rho3 ^ n * phi3 x ≤ W 3 x - V 3 n x := by
  have h3 := s3_lo
  have h4 := s3_hi
  have := corollary9b_of_T (m := 3) (ρ := rho3) (c := 1 - 1 / √3) (ε₀ := (1 - 1 / √3) * rho3)
    (by norm_num) phi3_inK.nonneg (by unfold rho3; linarith) (by unfold rho3; linarith)
    (by rw [inv_s3]; linarith)
    (fun ε e0 e1 x hx => T_phi3_le e0 e1 (by simpa using hx)) (fun x hx => V1_three_le hx)
    le_rfl n hn
  intro x hx
  exact this x (by simpa using hx)

/-- **Proposition 16.** For `m = 3`, with `ρ = (√3 - 1)/2`, for all `n ≥ 1` and all beliefs,
`(1 - 1/√3) ρ^n φ ≤ W - V_n ≤ ρ^n φ`. -/
theorem proposition16 {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 3) :
    (1 - 1 / √3) * ((√3 - 1) / 2) ^ n * phi3 x ≤ W 3 x - V 3 n x ∧
      W 3 x - V 3 n x ≤ ((√3 - 1) / 2) ^ n * phi3 x :=
  ⟨proposition16_lower hn x hx, proposition16_upper n x hx⟩

end Insider
