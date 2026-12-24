/-
Theorem 1 with every property of `φ` that the paper lists, and the older bound `cos(π/m)^n` as a
consequence.
-/
import Insider.Main

namespace Insider

variable {m : ℕ}

/-- **Theorem 1**, as printed. The function `φ` is Lipschitz, zero at the ends, convex between whole
numbers and positive inside, `L φ = r φ`, and the error lies between two multiples of `r^n φ`. The
number `r = r_m` lies in `(0,1)` and is less than `cos(π/m)`. -/
theorem theorem1_full (hm : 3 ≤ m) :
    0 < rate m ∧ rate m < 1 ∧ rate m < Real.cos (Real.pi / m) ∧
    ∃ φ : ℝ → ℝ, (∃ Λ : ℝ, 0 ≤ Λ ∧ LipOn m Λ φ) ∧ φ 0 = 0 ∧ φ m = 0 ∧
      (∀ k < m, ConvexOn ℝ (Set.Icc (k : ℝ) (k + 1)) φ) ∧ (∀ x : ℝ, 0 < x → x < m → 0 < φ x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) m, L m φ x = rate m * φ x) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) m,
        c * rate m ^ n * φ x ≤ W m x - V m n x ∧ W m x - V m n x ≤ C * rate m ^ n * φ x := by
  obtain ⟨φ, h⟩ := theorem13 hm
  have hr : 0 < rate m := by linarith [(rate_bounds hm).1]
  have h14 := (rate_bounds hm).2
  refine ⟨hr, h14.trans_le (Real.cos_le_one _), h14, φ, h.lip, h.inK.zero, h.inK.top,
    fun k hk => h.inK.convex k hk, h.pos, fun x hx => ?_, h.two_sided hm hr⟩
  obtain ⟨k, hk, z, hz, rfl⟩ := exists_kz (by omega) hx
  rw [L_eq h.inK hk hz, h.eq k hk z hz]
  rfl

/-- The bound known before: the error is at most a multiple of `cos(π/m)^n`. -/
theorem cos_bound (hm : 3 ≤ m) : ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Set.Icc (0 : ℝ) m,
    0 ≤ W m x - V m n x ∧ W m x - V m n x ≤ K * Real.cos (Real.pi / m) ^ n := by
  obtain ⟨hr, -, h2, φ, ⟨Λ, hΛ, hL⟩, z0, -, -, -, -, c, C, -, hC, H⟩ := theorem1_full hm
  refine ⟨C * (Λ * m), fun n hn x hx => ⟨sub_nonneg.2 (V_le_W (by omega) n x hx), ?_⟩⟩
  have hφ : φ x ≤ Λ * m := by
    have h := hL x hx 0 ⟨le_rfl, hx.1.trans hx.2⟩
    rw [z0, sub_zero, sub_zero, abs_of_nonneg hx.1] at h
    exact ((le_abs_self _).trans h).trans (mul_le_mul_of_nonneg_left hx.2 hΛ)
  calc W m x - V m n x ≤ C * rate m ^ n * φ x := (H n hn x hx).2
    _ ≤ C * rate m ^ n * (Λ * m) := mul_le_mul_of_nonneg_left hφ (by positivity)
    _ = C * (Λ * m) * rate m ^ n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h2.le n) (by positivity)

end Insider
