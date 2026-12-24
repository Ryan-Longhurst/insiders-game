/-
Bounds and scaling for `L`, and Corollary 9.
-/
import Insider.Multipliers
import Insider.Mix
import Mathlib.Basic.Real.Pointwise

open Finset

namespace Insider

variable {m k : ℕ} {z : ℝ} {φ : ℝ → ℝ}

theorem LPlan.cost_nonneg (Q : LPlan m k z) (hk : k < m)
    (hφ : ∀ X ∈ Set.Icc (0 : ℝ) m, 0 ≤ φ X) : 0 ≤ Q.cost φ := by
  have h1 := Q.sum_toPlan hk (fun _ X => φ X)
  unfold LPlan.cost
  rw [← h1]
  exact sum_nonneg fun i _ => mul_nonneg (Plan.w_nonneg _ i) (hφ _ (Plan.X_mem _ i))

theorem bddBelow_cost (hk : k < m) (hφ : ∀ X ∈ Set.Icc (0 : ℝ) m, 0 ≤ φ X) :
    BddBelow (Set.range fun Q : LPlan m k z => Q.cost φ) :=
  ⟨0, by rintro _ ⟨Q, rfl⟩; exact Q.cost_nonneg hk hφ⟩

theorem LAt_le_cost (hk : k < m) (hφ : ∀ X ∈ Set.Icc (0 : ℝ) m, 0 ≤ φ X) (Q : LPlan m k z) :
    LAt m k φ z ≤ Q.cost φ := ciInf_le (bddBelow_cost hk hφ) Q

/-- `L (c φ) = c L φ` for `c ≥ 0`. -/
theorem LAt_smul (c : ℝ) (hc : 0 ≤ c) (φ : ℝ → ℝ) (z : ℝ) :
    LAt m k (fun X => c * φ X) z = c * LAt m k φ z := by
  unfold LAt
  rw [Real.mul_iInf_of_nonneg hc]
  exact iInf_congr fun Q => by unfold LPlan.cost; ring

/-- Lemma 5 for `c φ`. -/
theorem lemma5_smul (hk : k < m) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hφ : ∀ X ∈ Set.Icc (0 : ℝ) m, 0 ≤ φ X) {c : ℝ} (hc : 0 ≤ c) :
    W m (k + z) - c * LAt m k φ z ≤ T m (fun X => W m X - c * φ X) (k + z) := by
  have := lemma5 (φ := fun X => c * φ X) hk hz fun X hX => mul_nonneg hc (hφ X hX)
  rwa [LAt_smul c hc] at this

/-! ### Corollary 9 -/

/-- **Corollary 9(a).** If `L φ ≤ ρ φ` and `W ≤ C φ`, then `W - V_n ≤ C ρ^n φ` for all `n`. -/
theorem corollary9a (hm : 0 < m) (hφ : ∀ X ∈ Set.Icc (0 : ℝ) m, 0 ≤ φ X) {ρ C : ℝ} (hρ : 0 ≤ ρ)
    (hC : 0 ≤ C)
    (hL : ∀ k < m, ∀ z ∈ Set.Icc (0 : ℝ) 1, LAt m k φ z ≤ ρ * φ (k + z))
    (hW : ∀ X ∈ Set.Icc (0 : ℝ) m, W m X ≤ C * φ X) (n : ℕ) :
    ∀ x ∈ Set.Icc (0 : ℝ) m, W m x - V m n x ≤ C * ρ ^ n * φ x := by
  induction n with
  | zero => intro x hx; simpa [V] using hW x hx
  | succ n ih =>
    intro x hx
    obtain ⟨k, hk, h1, h2⟩ := exists_unit hm hx
    obtain ⟨z, rfl⟩ : ∃ z, x = k + z := ⟨x - k, by ring⟩
    have hz : z ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hc : 0 ≤ C * ρ ^ n := mul_nonneg hC (pow_nonneg hρ n)
    have a1 := lemma5_smul hk hz hφ hc
    have a2 : T m (fun X => W m X - C * ρ ^ n * φ X) (k + z) ≤ T m (V m n) (k + z) :=
      T_mono (V_bdd hm n) (fun X hX => by linarith [ih X hX]) hm hx
    have a3 := mul_le_mul_of_nonneg_left (hL k hk z hz) hc
    have a4 : V m (n + 1) (k + z) = T m (V m n) (k + z) := rfl
    rw [a4, pow_succ]
    linarith

/-- **Corollary 9(b)**, in the form used below. The hypothesis `hT` is what Theorem 8 gives when
`L φ ≥ ρ φ`: one round of the game shrinks an error `ε φ` by a factor `ρ` at most. -/
theorem corollary9b_of_T (hm : 0 < m) (hφ : ∀ X ∈ Set.Icc (0 : ℝ) m, 0 ≤ φ X) {ρ c ε₀ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hc : 0 ≤ c)
    (hT : ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ x ∈ Set.Icc (0 : ℝ) m,
      T m (fun X => W m X - ε * φ X) x ≤ W m x - ε * (ρ * φ x))
    (h1 : ∀ x ∈ Set.Icc (0 : ℝ) m, V m 1 x ≤ W m x - c * ρ * φ x) (hcρ : c * ρ ≤ ε₀) (n : ℕ)
    (hn : 1 ≤ n) : ∀ x ∈ Set.Icc (0 : ℝ) m, c * ρ ^ n * φ x ≤ W m x - V m n x := by
  induction n, hn using Nat.le_induction with
  | base => intro x hx; rw [pow_one]; linarith [h1 x hx]
  | succ n hn ih =>
    intro x hx
    have hpow : ρ ^ n ≤ ρ := by
      calc ρ ^ n ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ hρ1 hn
        _ = ρ := pow_one ρ
    have he0 : 0 ≤ c * ρ ^ n := mul_nonneg hc (pow_nonneg hρ n)
    have a1 := hT (c * ρ ^ n) he0 ((mul_le_mul_of_nonneg_left hpow hc).trans hcρ) x hx
    have a2 : T m (V m n) x ≤ T m (fun X => W m X - c * ρ ^ n * φ X) x := by
      refine T_mono (B := (m : ℝ) * m) (fun X hX => ?_) (fun X hX => by linarith [ih X hX]) hm hx
      linarith [W_le_bound m X hX, mul_nonneg he0 (hφ X hX)]
    have a4 : V m (n + 1) x = T m (V m n) x := rfl
    rw [a4, pow_succ]
    linarith

end Insider
