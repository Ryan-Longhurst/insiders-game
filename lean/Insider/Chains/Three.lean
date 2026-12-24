/-
For `m = 3` the infimum in Theorem 15 is attained by a chain with the single belief `√3`.
-/
import Insider.Chains.Lower
import Insider.Table

open Finset

namespace Insider

/-- The plan of the paper at `√3`: bid `0`, `1`, `2` with chances `2 - √3`, `ρ`, `ρ`, leading to the
beliefs `0`, `√3`, `3`. -/
theorem plan_sqrt3 : ∃ Q : SPlan 3 1 √3 (insert 0 (insert ((3 : ℕ) : ℝ) {√3})),
    Q.cost phi3 = rho3 * phi3 √3 := by
  have h1 := s3_lo
  have h2 := s3_hi
  have h3 := sq3
  obtain ⟨v0, -, vs, -, v3⟩ := phi3_values
  have hρ : 0 ≤ rho3 := by unfold rho3; linarith
  refine ⟨SPlan.ofThree (A := 2 - √3) (B := rho3) (C := rho3) (XA := 0) (XB := √3) (XC := 3)
    (by norm_num) ⟨by push_cast; linarith, by push_cast; linarith⟩ (by linarith) hρ hρ
    (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
    (fun _ => ⟨by norm_num, by norm_num⟩)
    (fun _ => ⟨by push_cast; linarith, by push_cast; linarith⟩)
    (fun _ => ⟨by norm_num, by norm_num⟩)
    (by unfold rho3; ring) (by unfold rho3; linear_combination h3 / 2)
    (by unfold rho3; push_cast; linarith) (by push_cast; linarith)
    (fun h => by omega) (fun h => by omega), ?_⟩
  rw [SPlan.cost_ofThree, v0, vs, v3]; ring

/-- For `m = 3` the infimum is attained, by a chain whose only belief is `√3`. -/
theorem attained_three : ∃ C : Chain 3, C.F = {√3} ∧ topEig C.P = rate 3 ∧
    topEig C.P = (√3 - 1) / 2 := by
  have h1 := s3_lo
  have h2 := s3_hi
  obtain ⟨v0, -, vs, -, v3⟩ := phi3_values
  obtain ⟨Q, hQ⟩ := plan_sqrt3
  obtain ⟨C, hF, hlo, hhi⟩ := exists_chain (m := 3) (F := {√3}) (ψ := phi3) (lo := rho3)
    (hi := rho3) ⟨√3, by simp⟩
    (fun x hx => by
      rw [mem_singleton.1 hx]; constructor
      · linarith
      · push_cast; linarith)
    v0 (by exact_mod_cast v3) (fun x hx => by rw [mem_singleton.1 hx, vs]; exact one_pos)
    (fun x hx => by
      obtain rfl := mem_singleton.1 hx
      exact ⟨1, Q, hQ.ge, hQ.le⟩)
  have e : topEig C.P = rho3 := le_antisymm hhi hlo
  exact ⟨C, hF, by rw [e, rate_three]; rfl, by rw [e]; rfl⟩

end Insider
