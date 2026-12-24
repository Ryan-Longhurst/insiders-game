/-
Lemma 10, Corollary 9(b), and the general statement "bounds on `L φ` give bounds on `W - V_n`".
-/
import Insider.Theorem8
import Insider.ThreeBidsLower

open Finset

namespace Insider

variable {m : ℕ} {φ : ℝ → ℝ}

/-- `V_1 ≤ (m-1) x / m`: the opponent bids `0`. -/
theorem V1_le_low (hm : 0 < m) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) m) :
    V m 1 x ≤ x - x / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : V m 1 x = T m (fun _ => 0) x := rfl
  rw [h1]
  have := lemma2 (x := x) (f := fun _ => 0) hm
    (y := fun j => if j = ⟨0, hm⟩ then 1 else 0) (c₀ := 0) (c₁ := 1 - 1 / m)
    (fun j => by split_ifs <;> norm_num) (by simp) (fun i X hX => ?_) hx
  · refine this.trans (le_of_eq ?_); ring
  · rw [h_pure]
    have hXm : X / m ≤ 1 := (div_le_one hm').2 hX.2
    have hX0 : 0 ≤ X - X / m := by
      have : X / m ≤ X / 1 := div_le_div_of_nonneg_left hX.1 one_pos (by exact_mod_cast hm)
      rw [div_one] at this; linarith
    have e : (0 : ℝ) + (1 - 1 / m) * X = X - X / m := by ring
    rw [e, add_zero]
    unfold pay
    split_ifs with h2 h3
    · have : (1 : ℝ) ≤ (i : ℕ) := by exact_mod_cast h2
      linarith
    · exact absurd h3 (Nat.not_lt_zero _)
    · exact hX0

/-- `V_1 ≤ (m-1) (m-x) / m`: the opponent bids `m-1`. -/
theorem V1_le_high (hm : 0 < m) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) m) :
    V m 1 x ≤ (m - x) - (m - x) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : V m 1 x = T m (fun _ => 0) x := rfl
  rw [h1]
  have := lemma2 (x := x) (f := fun _ => 0) hm
    (y := fun j => if j = ⟨m - 1, by omega⟩ then 1 else 0) (c₀ := m - 1) (c₁ := -(1 - 1 / m))
    (fun j => by split_ifs <;> norm_num) (by simp) (fun i X hX => ?_) hx
  · refine this.trans (le_of_eq ?_); field_simp; ring
  · rw [h_pure]
    have hX0 : 0 ≤ (m - X) - (m - X) / m := by
      have : (m - X) / m ≤ (m - X) / 1 :=
        div_le_div_of_nonneg_left (by linarith [hX.2]) one_pos (by exact_mod_cast hm)
      rw [div_one] at this; linarith
    have e : (m : ℝ) - 1 + -(1 - 1 / m) * X = (m - X) - (m - X) / m := by field_simp; ring
    have hXm : (m - X) / m ≤ 1 := (div_le_one hm').2 (by linarith [hX.1])
    rw [e, add_zero]
    have hi := i.2
    have hc : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm]; norm_num
    simp only [pay]
    split_ifs with h2 h3
    · omega
    · rw [hc]; linarith
    · exact hX0

/-- **Lemma 10**, with an explicit constant: `W - V_1 ≥ min(x, m-x) / (2m)`. -/
theorem lemma10 (hm : 3 ≤ m) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) m) :
    min x (m - x) / (2 * m) ≤ W m x - V m 1 x := by
  have hm0 : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmin0 : 0 ≤ min x (m - x) := le_min hx.1 (by linarith [hx.2])
  obtain ⟨k, hk, h1, h2⟩ := exists_unit hm0 hx
  have hW : W m x = wline m k x := W_eq_wline m k (by simpa using h1) (by simpa using h2)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  unfold wline at hW; push_cast at hW
  rcases hm.eq_or_lt with h3 | h3
  · -- `m = 3`
    subst h3
    have hx' : x ∈ Set.Icc (0 : ℝ) 3 := by simpa using hx
    obtain ⟨b1, b2, b3, b4⟩ := V1_three hx'
    have c1 := min_le_left x ((3 : ℕ) - x : ℝ)
    have c2 := min_le_right x ((3 : ℕ) - x : ℝ)
    push_cast at c1 c2 hW ⊢
    interval_cases k <;> norm_num at hW h1 h2 <;> linarith [hx'.1, hx'.2]
  · -- `m ≥ 4`
    have hhalf : min x (m - x) / (2 * m) ≤ min x (m - x) / m :=
      div_le_div_of_nonneg_left hmin0 hm' (by linarith)
    rcases Nat.lt_or_ge (k + 2) m with h4 | h4
    · have h5 : (k : ℝ) + 3 ≤ m := by exact_mod_cast h4
      have hWx : x ≤ W m x := by
        rw [hW]
        nlinarith [mul_nonneg hk0 (sub_nonneg.2 h2), mul_nonneg hx.1 (by linarith : (0:ℝ) ≤ m - k - 3)]
      have := V1_le_low hm0 hx
      have := div_le_div_of_nonneg_right (min_le_left x (m - x)) hm'.le
      linarith
    · have h5 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
      have hWx : m - x ≤ W m x := by
        rw [hW]
        nlinarith [mul_nonneg (sub_nonneg.2 hk1) (sub_nonneg.2 h1),
          mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 h5)]
      have := V1_le_high hm0 hx
      have := div_le_div_of_nonneg_right (min_le_right x (m - x)) hm'.le
      linarith

/-- Lipschitz functions are continuous. -/
theorem LipOn.continuousOn {Λ : ℝ} (hf : LipOn m Λ φ) : ContinuousOn φ (Set.Icc 0 (m : ℝ)) := by
  have hf' : LipschitzOnWith (Real.toNNReal |Λ|) φ (Set.Icc 0 (m : ℝ)) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg _)]
      exact (hf x hx y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
  exact hf'.continuousOn

/-- A function in `𝒦` with Lipschitz constant `Λ` is at most `Λ min(x, m-x)`. -/
theorem le_min_of_lip (hφ : InK m φ) {Λ : ℝ} (hL : LipOn m Λ φ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) m) : φ x ≤ Λ * min x (m - x) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 := (abs_le.1 (hL x hx 0 ⟨le_rfl, hm⟩)).2
  have h2 := (abs_le.1 (hL x hx m ⟨hm, le_rfl⟩)).2
  rw [hφ.zero, sub_zero, sub_zero, abs_of_nonneg hx.1] at h1
  rw [hφ.top, sub_zero, abs_of_nonpos (by linarith [hx.2]), neg_sub] at h2
  rcases min_cases x (m - x) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption

/-- One round of the game when `ρ φ ≤ L φ`. -/
theorem T_le_of_LAt (hm : 0 < m) (hφ : InK m φ) {M Λ ρ : ℝ}
    (hM : ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ M) (hΛ : 0 ≤ Λ) (hL : LipOn m Λ φ)
    (hlow : ∀ k < m, ∀ z ∈ Set.Icc (0 : ℝ) 1, ρ * φ (k + z) ≤ LAt m k φ z)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε * (4 * M + 3 * Λ) ≤ 1) :
    ∀ x ∈ Set.Icc (0 : ℝ) m, T m (fun X => W m X - ε * φ X) x ≤ W m x - ε * (ρ * φ x) := by
  intro x hx
  obtain ⟨k, hk, h1, h2⟩ := exists_unit hm hx
  obtain ⟨z, rfl⟩ : ∃ z, x = k + z := ⟨x - k, by ring⟩
  have hz : z ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have := theorem8_le hφ hk hM hΛ hL hε hε1 hz
  have := mul_le_mul_of_nonneg_left (hlow k hk z hz) hε
  linarith

/-- **Corollary 9(b).** If `φ ∈ 𝒦` is Lipschitz, `L φ ≥ ρ φ`, `V_1 ≤ W - c ρ φ` and
`c ρ (4M + 3Λ) ≤ 1`, then `W - V_n ≥ c ρ^n φ` for all `n ≥ 1`. -/
theorem corollary9b (hm : 0 < m) (hφ : InK m φ) {M Λ ρ c : ℝ}
    (hM : ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ M) (hΛ : 0 ≤ Λ) (hL : LipOn m Λ φ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hc : 0 ≤ c)
    (hlow : ∀ k < m, ∀ z ∈ Set.Icc (0 : ℝ) 1, ρ * φ (k + z) ≤ LAt m k φ z)
    (h1 : ∀ x ∈ Set.Icc (0 : ℝ) m, V m 1 x ≤ W m x - c * ρ * φ x)
    (hcρ : c * ρ * (4 * M + 3 * Λ) ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    ∀ x ∈ Set.Icc (0 : ℝ) m, c * ρ ^ n * φ x ≤ W m x - V m n x := by
  have hM0 : 0 ≤ M := (hφ.nonneg 0 ⟨le_rfl, Nat.cast_nonneg m⟩).trans
    (hM 0 ⟨le_rfl, Nat.cast_nonneg m⟩)
  refine corollary9b_of_T hm hφ.nonneg (ε₀ := c * ρ) hρ hρ1 hc (fun ε e0 e1 x hx => ?_) h1
    le_rfl n hn
  exact T_le_of_LAt hm hφ hM hΛ hL hlow e0
    ((mul_le_mul_of_nonneg_right e1 (by linarith)).trans hcρ) x hx

/-- **Two-sided rate bound.** If `lo φ ≤ L φ ≤ hi φ` for some Lipschitz `φ ∈ 𝒦` with `W ≤ C φ`,
then the error `W - V_n` lies between positive multiples of `lo^n φ` and `hi^n φ`. -/
theorem two_sided (hm : 3 ≤ m) (hφ : InK m φ) {Λ C lo hi : ℝ} (hΛ : 0 ≤ Λ) (hL : LipOn m Λ φ)
    (hC : 0 ≤ C) (hW : ∀ X ∈ Set.Icc (0 : ℝ) m, W m X ≤ C * φ X)
    (hlo : 0 < lo) (hlo1 : lo ≤ 1) (hhi : 0 ≤ hi)
    (hlow : ∀ k < m, ∀ z ∈ Set.Icc (0 : ℝ) 1, lo * φ (k + z) ≤ LAt m k φ z)
    (hupp : ∀ k < m, ∀ z ∈ Set.Icc (0 : ℝ) 1, LAt m k φ z ≤ hi * φ (k + z)) :
    ∃ c C' : ℝ, 0 < c ∧ 0 < C' ∧ ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) m,
      c * lo ^ n * φ x ≤ W m x - V m n x ∧ W m x - V m n x ≤ C' * hi ^ n * φ x := by
  have hm0 : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hM : ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ Λ * m := fun X hX =>
    (le_min_of_lip hφ hL hX).trans
      (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hX.2) hΛ)
  have hΛm : 0 ≤ Λ * m := mul_nonneg hΛ hm'.le
  set K := 4 * (Λ * m) + 3 * Λ + 2 * m * Λ + 1 with hK
  have hKpos : 0 < K := by nlinarith
  have hcl : 1 / (lo * K) * lo = 1 / K := by field_simp
  refine ⟨1 / (lo * K), C + 1, by positivity, by linarith, fun n hn x hx => ⟨?_, ?_⟩⟩
  · refine corollary9b hm0 hφ hM hΛ hL hlo.le hlo1 (by positivity) hlow (fun y hy => ?_) ?_ n hn
      x hx
    · rw [hcl]
      have h1 := lemma10 hm hy
      have h2 := le_min_of_lip hφ hL hy
      have hmin0 : 0 ≤ min y (m - y) := le_min hy.1 (by linarith [hy.2])
      have h3 : 1 / K * φ y ≤ min y (m - y) / (2 * m) := by
        rw [one_div_mul_eq_div, div_le_div_iff₀ hKpos (by linarith)]
        have h4 : φ y * (2 * m) ≤ Λ * min y (m - y) * (2 * m) :=
          mul_le_mul_of_nonneg_right h2 (by linarith)
        have h5 : min y (m - y) * (2 * m * Λ) ≤ min y (m - y) * K :=
          mul_le_mul_of_nonneg_left (by rw [hK]; linarith) hmin0
        linarith
      linarith
    · rw [hcl, one_div_mul_eq_div, div_le_one hKpos, hK]
      nlinarith
  · refine corollary9a hm0 hφ.nonneg hhi (by linarith) hupp (fun X hX => ?_) n x hx
    have := hW X hX
    have := hφ.nonneg X hX
    linarith

end Insider
