/-
**Theorem 15, first claim**: the top eigenvalue of every chain is at least `r_m`.
Also a tool that turns plans at the points of a finite set into a chain.
-/
import Insider.Chains.Several
import Insider.Chains.Perron
import Insider.Main

open Finset

namespace Insider

variable {m : ℕ} {φ : ℝ → ℝ}

/-- `(P φ)(x)` is the cost of the plan at `x`, if `φ` is `0` at `0` and at `m`. -/
theorem Chain.sum_P (C : Chain m) (h0 : φ 0 = 0) (h1 : φ m = 0) (x : C.F) :
    ∑ y : C.F, C.P x y * φ y = (C.plan x).cost φ := by
  have e : ∑ y : C.F, C.P x y * φ y = ∑ X ∈ C.F, (C.plan x).w X * φ X :=
    sum_coe_sort C.F fun X => (C.plan x).w X * φ X
  rw [e]
  unfold SPlan.cost
  refine sum_subset (fun X hX => mem_insert_of_mem (mem_insert_of_mem hX)) fun X hX hX' => ?_
  rcases mem_insert.1 hX with h | h
  · rw [h, h0, mul_zero]
  · rcases mem_insert.1 h with h | h
    · rw [h, h1, mul_zero]
    · exact absurd h hX'

theorem Chain.P_nonneg (C : Chain m) (x y : C.F) : 0 ≤ C.P x y :=
  (C.plan x).w_nonneg (mem_insert_of_mem (mem_insert_of_mem y.2))

theorem Chain.instNonempty (C : Chain m) : Nonempty C.F := by
  obtain ⟨x, hx⟩ := C.nonempty
  exact ⟨⟨x, hx⟩⟩

/-- The spectral radius of the matrix of moves is itself an eigenvalue, with an eigenvector `≥ 0`,
so "top eigenvalue" is the right name for it. -/
theorem Chain.top_is_eigenvalue (C : Chain m) :
    0 ≤ topEig C.P ∧ (∀ μ : ℂ, IsEig C.P μ → ‖μ‖ ≤ topEig C.P) ∧ IsEig C.P (topEig C.P : ℂ) ∧
      ∃ w : C.F → ℝ, (∀ i, 0 ≤ w i) ∧ w ≠ 0 ∧ ∀ i, ∑ j, C.P i j * w j = topEig C.P * w i := by
  have := C.instNonempty
  obtain ⟨h0, h1, h2, h3, -⟩ := topEig_spec C.P_nonneg
  exact ⟨h0, h2, h1, h3⟩

/-- For an eigenfunction, a plan with several beliefs per bid costs at least `r φ`. -/
theorem Eigen.le_cost {r : ℝ} (h : Eigen m r φ) {k : ℕ} {x : ℝ} {S : Finset ℝ}
    (Q : SPlan m k x S) : r * φ x ≤ Q.cost φ := by
  have hx := Q.x_mem
  have h1 := Q.LAt_le h.inK (z := x - k) (by ring)
  rwa [h.eq k Q.k_lt (x - k) ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    add_sub_cancel] at h1

/-- **Theorem 15, first claim.** The top eigenvalue of every chain is at least `r_m`. -/
theorem theorem15_lower (hm : 3 ≤ m) (C : Chain m) : rate m ≤ topEig C.P := by
  obtain ⟨φ, h⟩ := theorem13 hm
  have hne := C.instNonempty
  have pos : ∀ x : C.F, 0 < φ x := fun x => h.pos x (C.inside x x.2).1 (C.inside x x.2).2
  refine le_topEig C.P_nonneg (y := fun x : C.F => φ x) (fun x => (pos x).le) (fun h0 => ?_)
    fun x => ?_
  · obtain ⟨x⟩ := hne
    exact (pos x).ne' (congrFun h0 x)
  · rw [C.sum_P h.inK.zero h.inK.top x]
    exact h.le_cost (C.plan x)

/-- Plans at the points of a finite set make a chain. If `lo ψ ≤ cost ≤ hi ψ` at each point for some
`ψ > 0`, the top eigenvalue is between `lo` and `hi`. -/
theorem exists_chain {F : Finset ℝ} {ψ : ℝ → ℝ} {lo hi : ℝ} (hF : F.Nonempty)
    (inside : ∀ x ∈ F, 0 < x ∧ x < m) (h0 : ψ 0 = 0) (h1 : ψ m = 0) (hψ : ∀ x ∈ F, 0 < ψ x)
    (h : ∀ x ∈ F, ∃ (k : ℕ) (Q : SPlan m k x (insert 0 (insert (m : ℝ) F))),
      lo * ψ x ≤ Q.cost ψ ∧ Q.cost ψ ≤ hi * ψ x) :
    ∃ C : Chain m, C.F = F ∧ lo ≤ topEig C.P ∧ topEig C.P ≤ hi := by
  choose k Q hlo hhi using h
  let C : Chain m :=
    { F := F, nonempty := hF, inside := inside, k := fun x => k x x.2, plan := fun x => Q x x.2 }
  have hne := C.instNonempty
  have pos : ∀ x : C.F, 0 < ψ x := fun x => hψ x x.2
  refine ⟨C, rfl, ?_, ?_⟩
  · refine le_topEig C.P_nonneg (y := fun x : C.F => ψ x) (fun x => (pos x).le) (fun h0 => ?_)
      fun x => ?_
    · obtain ⟨x⟩ := hne
      exact (pos x).ne' (congrFun h0 x)
    · rw [C.sum_P h0 h1 x]; exact hlo x x.2
  · refine topEig_le C.P_nonneg (ψ := fun x : C.F => ψ x) pos fun x => ?_
    rw [C.sum_P h0 h1 x]; exact hhi x x.2

end Insider
