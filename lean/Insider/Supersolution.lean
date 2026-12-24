/-
**Lemma 11, second part**: `L σ ≤ cos(π/m) σ`, where `σ` is linear between whole numbers with
`σ(j) = sin(π j/m)`.
-/
import Insider.Operator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Finset Real

namespace Insider

variable {m k : ℕ}

/-- The function that is linear between whole numbers with the values `f j`. -/
noncomputable def interp (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  f ⌊x⌋₊ + (f (⌊x⌋₊ + 1) - f ⌊x⌋₊) * (x - ⌊x⌋₊)

theorem interp_eq (f : ℕ → ℝ) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    interp f (k + t) = f k + (f (k + 1) - f k) * t := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases ht.2.lt_or_eq with h1 | h1
  · have hf : ⌊(k : ℝ) + t⌋₊ = k := by
      rw [Nat.floor_eq_iff (by linarith [ht.1])]; constructor <;> linarith [ht.1]
    rw [interp, hf, add_sub_cancel_left]
  · subst h1
    have hf : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by
      have : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [this, Nat.floor_natCast]
    rw [interp, hf]; push_cast; ring

theorem interp_nat (f : ℕ → ℝ) (k : ℕ) : interp f k = f k := by
  have := interp_eq f k (t := 0) ⟨le_rfl, zero_le_one⟩
  simpa using this

theorem interp_inK (hm : 0 < m) {f : ℕ → ℝ} (h0 : f 0 = 0) (h1 : f m = 0)
    (hf : ∀ j ≤ m, f j ∈ Set.Icc (0 : ℝ) 1) : InK m (interp f) := by
  have hloc : ∀ {k : ℕ} {x : ℝ}, x ∈ Set.Icc (k : ℝ) (k + 1) →
      interp f x = f k + (f (k + 1) - f k) * (x - k) := fun {k x} hx => by
    rw [← interp_eq f k ⟨by linarith [hx.1], by linarith [hx.2]⟩, add_sub_cancel]
  have hlip : LipOn m 1 (interp f) := LipOn.of_units fun k hk x hx y hy => by
    rw [hloc hx, hloc hy, show f k + (f (k + 1) - f k) * (x - k)
      - (f k + (f (k + 1) - f k) * (y - k)) = (f (k + 1) - f k) * (x - y) by ring, abs_mul]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ?_) (abs_nonneg _)
    have a1 := hf k hk.le
    have a2 := hf (k + 1) hk
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  refine ⟨hlip.continuousOn, fun x hx => ?_, ?_, by rw [interp_nat, h1], fun k hk => ?_⟩
  · obtain ⟨k, hk, a1, a2⟩ := exists_unit hm hx
    rw [hloc ⟨a1, a2⟩]
    have b1 := mul_nonneg (hf k hk.le).1 (by linarith : 0 ≤ (k : ℝ) + 1 - x)
    have b2 := mul_nonneg (hf (k + 1) hk).1 (by linarith : 0 ≤ x - (k : ℝ))
    linarith
  · have := interp_nat f 0
    rw [Nat.cast_zero] at this
    rw [this, h0]
  · refine ⟨convex_Icc _ _, fun x hx y hy p q hp hq hpq => le_of_eq ?_⟩
    have h2 := (convex_Icc (k : ℝ) (k + 1)) hx hy hp hq hpq
    simp only [smul_eq_mul] at *
    rw [hloc h2, hloc hx, hloc hy]
    linear_combination (-(f k) + (f (k + 1) - f k) * k) * hpq

/-- The values `sin(π j / m)`. -/
noncomputable def sinv (m j : ℕ) : ℝ := sin (π * j / m)

/-- The function `σ` of the paper. -/
noncomputable def sig (m : ℕ) : ℝ → ℝ := interp (sinv m)

theorem sinv_zero : sinv m 0 = 0 := by simp [sinv]

theorem sinv_top (hm : 0 < m) : sinv m m = 0 := by
  have : (m : ℝ) ≠ 0 := by positivity
  rw [sinv, mul_div_cancel_right₀ _ this, sin_pi]

theorem sinv_pos {j : ℕ} (h0 : 0 < j) (h1 : j < m) : 0 < sinv m j := by
  have hm : (0 : ℝ) < m := by exact_mod_cast h0.trans h1
  have hj : (0 : ℝ) < j := by exact_mod_cast h0
  have hjm : (j : ℝ) < m := by exact_mod_cast h1
  refine sin_pos_of_pos_of_lt_pi (div_pos (mul_pos pi_pos hj) hm) ?_
  rw [div_lt_iff₀ hm]
  exact mul_lt_mul_of_pos_left hjm pi_pos

theorem sinv_mem (hm : 0 < m) {j : ℕ} (hj : j ≤ m) : sinv m j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, sin_le_one _⟩
  rcases Nat.eq_zero_or_pos j with h | h
  · rw [h, sinv_zero]
  · rcases hj.lt_or_eq with h1 | h1
    · exact (sinv_pos h h1).le
    · rw [h1, sinv_top hm]

/-- `sin(π(j-1)/m) + sin(π(j+1)/m) = 2 cos(π/m) sin(π j/m)`. -/
theorem sinv_rec {j : ℕ} (hj : 0 < j) :
    sinv m (j - 1) + sinv m (j + 1) = 2 * cos (π / m) * sinv m j := by
  unfold sinv
  rw [Nat.cast_sub hj, Nat.cast_add, Nat.cast_one,
    show π * ((j : ℝ) - 1) / m = π * j / m - π / m by ring,
    show π * ((j : ℝ) + 1) / m = π * j / m + π / m by ring, sin_sub, sin_add]
  ring

theorem sig_inK (hm : 0 < m) : InK m (sig m) :=
  interp_inK hm sinv_zero (sinv_top hm) fun _ hj => sinv_mem hm hj

/-- At a whole number `j`, splitting to `j ± 1` costs `cos(π/m) σ(j)`. -/
theorem L_sig_le (hm : 0 < m) (hk : k < m) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    LAt m k (sig m) z ≤ cos (π / m) * sig m (k + z) := by
  have hK := sig_inK hm
  have vn : ∀ j : ℕ, sig m j = sinv m j := interp_nat _
  have hu : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hv : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨Q₀, h₀⟩ : ∃ Q : LPlan m k 0, Q.cost (sig m) ≤ cos (π / m) * sinv m k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · refine ⟨LPlan.stay hv, le_of_eq ?_⟩
      subst h
      have := vn 0
      rw [Nat.cast_zero] at this
      simp [LPlan.cost, LPlan.stay, this, sinv_zero]
    · refine ⟨{ A := 1 / 2, B := 1 / 2, C := 0, u := 1, s := 1, v := 0
                A_nonneg := by norm_num, B_nonneg := by norm_num, C_nonneg := le_rfl
                u_mem := hu, s_mem := hu, v_mem := hv
                sum := by norm_num, mean := by norm_num, P1 := by norm_num, P2 := by norm_num
                low := fun h0 => by omega, high := fun _ => rfl }, le_of_eq ?_⟩
      have a1 := vn (k - 1)
      have a2 := vn (k + 1)
      rw [Nat.cast_sub h, Nat.cast_one] at a1
      rw [Nat.cast_add, Nat.cast_one] at a2
      simp only [LPlan.cost, a1, a2]
      linear_combination (1 / 2 : ℝ) * sinv_rec (m := m) h
  obtain ⟨Q₁, h₁⟩ : ∃ Q : LPlan m k 1, Q.cost (sig m) ≤ cos (π / m) * sinv m (k + 1) := by
    by_cases h : k + 1 = m
    · refine ⟨LPlan.stay hu, le_of_eq ?_⟩
      have := vn (k + 1)
      rw [Nat.cast_add, Nat.cast_one] at this
      simp [LPlan.cost, LPlan.stay, this, h, sinv_top hm]
    · refine ⟨{ A := 0, B := 1 / 2, C := 1 / 2, u := 0, s := 0, v := 1
                A_nonneg := le_rfl, B_nonneg := by norm_num, C_nonneg := by norm_num
                u_mem := hv, s_mem := hv, v_mem := hu
                sum := by norm_num, mean := by norm_num, P1 := by norm_num, P2 := by norm_num
                low := fun _ => rfl, high := fun h0 => absurd h0 h }, le_of_eq ?_⟩
      have a1 := vn k
      have a2 := vn (k + 1 + 1)
      push_cast at a2
      simp only [LPlan.cost, add_zero, a1, a2]
      have := sinv_rec (m := m) (j := k + 1) (by omega)
      rw [Nat.add_sub_cancel] at this
      linear_combination (1 / 2 : ℝ) * this
  have := LAt_le_line hK hk (c₀ := cos (π / m) * sinv m k)
    (c₁ := cos (π / m) * (sinv m (k + 1) - sinv m k)) Q₀ Q₁ (by linarith) (by linarith)
    one_pos hz
  refine this.trans (le_of_eq ?_)
  rw [sig, interp_eq _ k hz]; ring

/-- `e` is at most a multiple of `σ`. -/
theorem trap_le_sig (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Set.Icc (0 : ℝ) m, trap m x ≤ C * sig m x := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.Ioo 0 m) (sinv m) ⟨1, by simp; omega⟩
  rw [Finset.mem_Ioo] at hi
  have hδ := sinv_pos hi.1 hi.2
  refine ⟨1 / sinv m i, one_div_pos.2 hδ, fun x hx => ?_⟩
  obtain ⟨k, hk, a1, a2⟩ := exists_unit (by omega) hx
  have ht : x - k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have e := interp_eq (sinv m) k ht
  rw [add_sub_cancel] at e
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hδ, sig, e]
  have h0 := trap_nonneg hx
  have low : 0 < k → sinv m i ≤ sinv m k := fun h => hmin k (Finset.mem_Ioo.2 ⟨h, hk⟩)
  have high : k + 1 < m → sinv m i ≤ sinv m (k + 1) := fun h =>
    hmin (k + 1) (Finset.mem_Ioo.2 ⟨by omega, h⟩)
  have t1 := mul_le_mul_of_nonneg_right (trap_le_one (m := m) x) hδ.le
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    have b1 := mul_le_mul_of_nonneg_left (high (by omega)) hx.1
    have b2 := mul_le_mul_of_nonneg_right (trap_le_left (m := m) x) hδ.le
    rw [sinv_zero]; push_cast; linarith
  · by_cases h' : k + 1 = m
    · have hm' : (k : ℝ) + 1 = m := by exact_mod_cast h'
      have b1 := mul_le_mul_of_nonneg_left (low h) (by linarith : (0 : ℝ) ≤ m - x)
      have b2 := mul_le_mul_of_nonneg_right (trap_le_right (m := m) x) hδ.le
      rw [h', sinv_top (by omega)]
      have : sinv m k * (m - x) = sinv m k + (0 - sinv m k) * (x - k) := by rw [← hm']; ring
      linarith
    · have b1 := mul_le_mul_of_nonneg_left (low h) (by linarith [ht.2] : 0 ≤ 1 - (x - (k : ℝ)))
      have b2 := mul_le_mul_of_nonneg_left (high (by omega)) ht.1
      linarith

end Insider
