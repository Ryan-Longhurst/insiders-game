/-
Limits of functions in `𝒦` with a common Lipschitz constant. An ultrafilter picks the limit at
every point at once, so no diagonal argument (Arzelà-Ascoli) is needed.
-/
import Insider.Slopes
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open Filter Topology

namespace Insider

variable {m : ℕ} {ι : Type*} {U : Ultrafilter ι}

/-- A bounded family of real numbers has a limit along an ultrafilter. -/
theorem exists_ulim (U : Ultrafilter ι) {g : ι → ℝ} {a b : ℝ} (h : ∀ᶠ i in U, g i ∈ Set.Icc a b) :
    ∃ c ∈ Set.Icc a b, Tendsto g U (𝓝 c) := by
  obtain ⟨c, hc, h1⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds (U.map g)
    (by rw [Ultrafilter.coe_map, le_principal_iff]; exact h)
  exact ⟨c, hc, h1⟩

/-- `φ_i → ψ` uniformly on `[0,m]` along `U`. -/
def UnifTo (m : ℕ) (U : Ultrafilter ι) (φ : ι → ℝ → ℝ) (ψ : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ i in U, ∀ X ∈ Set.Icc (0 : ℝ) m, |φ i X - ψ X| ≤ ε

theorem UnifTo.at {φ : ι → ℝ → ℝ} {ψ : ℝ → ℝ} (h : UnifTo m U φ ψ) {X : ℝ}
    (hX : X ∈ Set.Icc (0 : ℝ) m) : Tendsto (fun i => φ i X) U (𝓝 (ψ X)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with i hi
  rw [Real.dist_eq]
  exact (hi X hX).trans_lt (half_lt_self hε)

/-- **Compactness.** -/
theorem exists_limit (U : Ultrafilter ι) {φ : ι → ℝ → ℝ} {M Λ : ℝ} (hK : ∀ i, InK m (φ i))
    (hM : ∀ i, ∀ X ∈ Set.Icc (0 : ℝ) m, φ i X ≤ M) (hΛ : 0 ≤ Λ) (hL : ∀ i, LipOn m Λ (φ i)) :
    ∃ ψ, InK m ψ ∧ LipOn m Λ ψ ∧ (∀ X ∈ Set.Icc (0 : ℝ) m, ψ X ≤ M) ∧ UnifTo m U φ ψ := by
  have pt : ∀ X, ∃ c, X ∈ Set.Icc (0 : ℝ) m →
      c ∈ Set.Icc 0 M ∧ Tendsto (fun i => φ i X) U (𝓝 c) := by
    intro X
    by_cases hX : X ∈ Set.Icc (0 : ℝ) m
    · obtain ⟨c, h1, h2⟩ := exists_ulim U (g := fun i => φ i X) (a := 0) (b := M)
        (Eventually.of_forall fun i => ⟨(hK i).nonneg X hX, hM i X hX⟩)
      exact ⟨c, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hX⟩
  choose ψ hψ using pt
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) m := ⟨le_rfl, Nat.cast_nonneg m⟩
  have h1 : (m : ℝ) ∈ Set.Icc (0 : ℝ) m := ⟨Nat.cast_nonneg m, le_rfl⟩
  have hLip : LipOn m Λ ψ := fun x hx y hy =>
    le_of_tendsto (((hψ x hx).2.sub (hψ y hy).2).abs) (Eventually.of_forall fun i => hL i x hx y hy)
  refine ⟨ψ, ⟨hLip.continuousOn, fun x hx => (hψ x hx).1.1, ?_, ?_, fun k hk => ?_⟩, hLip,
    fun X hX => (hψ X hX).1.2, fun ε hε => ?_⟩
  · refine tendsto_nhds_unique (hψ 0 h0).2 ?_
    simp only [(hK _).zero]; exact tendsto_const_nhds
  · refine tendsto_nhds_unique (hψ m h1).2 ?_
    simp only [(hK _).top]; exact tendsto_const_nhds
  · have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have sub : ∀ x ∈ Set.Icc (k : ℝ) (k + 1), x ∈ Set.Icc (0 : ℝ) m := fun x hx =>
      ⟨hk0.trans hx.1, hx.2.trans hkm⟩
    refine ⟨convex_Icc _ _, fun x hx y hy p q hp hq hpq => ?_⟩
    have h2 := (convex_Icc (k : ℝ) (k + 1)) hx hy hp hq hpq
    simp only [smul_eq_mul] at *
    exact le_of_tendsto_of_tendsto' (hψ _ (sub _ h2)).2
      (((hψ x (sub x hx)).2.const_mul p).add ((hψ y (sub y hy)).2.const_mul q))
      fun i => ((hK i).convex k hk).2 hx hy hp hq hpq
  · -- finitely many points control the whole interval
    have hδ : 0 < ε / (3 * (Λ + 1)) := div_pos hε (by linarith)
    obtain ⟨t, ht, htf, hcov⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := m)).finite_cover_balls hδ
    have hfin : ∀ᶠ i in U, ∀ y ∈ t, |φ i y - ψ y| < ε / 3 := by
      rw [eventually_all_finite htf]
      intro y hy
      have := (Metric.tendsto_nhds.1 (hψ y (ht hy)).2) (ε / 3) (by linarith)
      simpa only [Real.dist_eq] using this
    filter_upwards [hfin] with i hi X hX
    obtain ⟨y, hy, hXy⟩ := Set.mem_iUnion₂.1 (hcov hX)
    rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ (by linarith)] at hXy
    have a1 := abs_le.1 (hL i X hX y (ht hy))
    have a2 := abs_le.1 (hLip X hX y (ht hy))
    have a3 := abs_lt.1 (hi y hy)
    have a4 := abs_nonneg (X - y)
    have a5 : 3 * (Λ * |X - y|) ≤ ε := by linarith
    exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.1], by linarith [a1.2, a2.1, a3.2]⟩

theorem LAt_tendsto {φ : ι → ℝ → ℝ} {ψ : ℝ → ℝ} (h : UnifTo m U φ ψ) (hK : ∀ i, InK m (φ i))
    (hψ : InK m ψ) {k : ℕ} (hk : k < m) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun i => LAt m k (φ i) z) U (𝓝 (LAt m k ψ z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with i hi
  have h1 := LAt_le_add hk (hK i).nonneg (ψ := ψ) (ε := ε / 2)
    (fun X hX => by linarith [(abs_le.1 (hi X hX)).2]) hz
  have h2 := LAt_le_add hk hψ.nonneg (ψ := φ i) (ε := ε / 2)
    (fun X hX => by linarith [(abs_le.1 (hi X hX)).1]) hz
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The equation `s χ = L φ + η e` passes to the limit. -/
theorem Step.limit {φ χ : ι → ℝ → ℝ} {s η : ι → ℝ} {φ' χ' : ℝ → ℝ} {s' η' : ℝ}
    (h : ∀ i, Step m (s i) (η i) (φ i) (χ i)) (hφ : UnifTo m U φ φ') (hK : ∀ i, InK m (φ i))
    (hK' : InK m φ') (hχ : ∀ X ∈ Set.Icc (0 : ℝ) m, Tendsto (fun i => χ i X) U (𝓝 (χ' X)))
    (hs : Tendsto s U (𝓝 s')) (hη : Tendsto η U (𝓝 η')) : Step m s' η' φ' χ' := by
  intro k hk z hz
  have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hX : (k : ℝ) + z ∈ Set.Icc (0 : ℝ) m :=
    ⟨add_nonneg (Nat.cast_nonneg k) hz.1, by linarith [hz.2]⟩
  have h1 := hs.mul (hχ _ hX)
  have h2 := (LAt_tendsto hφ hK hK' hk hz).add (hη.mul_const (trap m (k + z)))
  simp only [h _ k hk z hz] at h1
  exact tendsto_nhds_unique h1 h2

end Insider
