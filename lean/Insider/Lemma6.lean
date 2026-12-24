/-
**Lemma 6** in full, for every `φ ∈ 𝒦` (no Lipschitz condition).
-/
import Insider.Concave
import Insider.Limit

open Filter Topology

namespace Insider

variable {m k : ℕ} {φ ψ : ℝ → ℝ} {z : ℝ}

/-- The cost of a plan, with beliefs forced into `[0,m]`; this changes nothing. -/
theorem LPlan.cost_clamp (Q : LPlan m k z) (hk : k < m) (φ : ℝ → ℝ) :
    Q.cost φ = Q.A * φ (clamp m (k - Q.u)) + Q.B * φ (clamp m (k + Q.s))
      + Q.C * φ (clamp m (k + 1 + Q.v)) := by
  have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨u0, u1⟩ := Q.u_mem
  obtain ⟨s0, s1⟩ := Q.s_mem
  obtain ⟨v0, v1⟩ := Q.v_mem
  have e1 : Q.A * φ (k - Q.u) = Q.A * φ (clamp m (k - Q.u)) := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [Q.low h]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      rw [clamp_eq ⟨by linarith, by linarith⟩]
  have e2 : φ (k + Q.s) = φ (clamp m (k + Q.s)) := by
    rw [clamp_eq ⟨by linarith, by linarith⟩]
  have e3 : Q.C * φ (k + 1 + Q.v) = Q.C * φ (clamp m (k + 1 + Q.v)) := by
    rcases Nat.lt_or_ge (k + 1) m with h | h
    · have : (k : ℝ) + 1 + 1 ≤ m := by exact_mod_cast h
      rw [clamp_eq ⟨by linarith, by linarith⟩]
    · simp [Q.high (by omega)]
  unfold LPlan.cost
  rw [e1, e2, e3]

/-- `z ↦ L φ (k + z)` can only jump down in a limit (lower semicontinuity). -/
theorem LAt_lsc {ι : Type*} {U : Ultrafilter ι} (hφ : InK m φ) (hk : k < m) {y : ι → ℝ} {c : ℝ}
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) (hyz : Tendsto y U (𝓝 z))
    (hc : Tendsto (fun i => LAt m k φ (y i)) U (𝓝 c)) : LAt m k φ z ≤ c := by
  choose Q hQ using fun i => LAt_attained hφ hk (hy i)
  have wt : ∀ i, (Q i).A ≤ 1 ∧ (Q i).B ≤ 1 ∧ (Q i).C ≤ 1 := fun i => by
    have h1 := (Q i).sum
    have hA := (Q i).A_nonneg
    have hB := (Q i).B_nonneg
    have hC := (Q i).C_nonneg
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  obtain ⟨A, hA, tA⟩ := exists_ulim U (g := fun i => (Q i).A)
    (Eventually.of_forall fun i => ⟨(Q i).A_nonneg, (wt i).1⟩)
  obtain ⟨B, hB, tB⟩ := exists_ulim U (g := fun i => (Q i).B)
    (Eventually.of_forall fun i => ⟨(Q i).B_nonneg, (wt i).2.1⟩)
  obtain ⟨C, hC, tC⟩ := exists_ulim U (g := fun i => (Q i).C)
    (Eventually.of_forall fun i => ⟨(Q i).C_nonneg, (wt i).2.2⟩)
  obtain ⟨u, hu, tu⟩ := exists_ulim U (g := fun i => (Q i).u)
    (Eventually.of_forall fun i => (Q i).u_mem)
  obtain ⟨s, hs, ts⟩ := exists_ulim U (g := fun i => (Q i).s)
    (Eventually.of_forall fun i => (Q i).s_mem)
  obtain ⟨v, hv, tv⟩ := exists_ulim U (g := fun i => (Q i).v)
    (Eventually.of_forall fun i => (Q i).v_mem)
  let R : LPlan m k z :=
    { A := A, B := B, C := C, u := u, s := s, v := v
      A_nonneg := hA.1, B_nonneg := hB.1, C_nonneg := hC.1, u_mem := hu, s_mem := hs, v_mem := hv
      sum := by
        refine tendsto_nhds_unique ((tA.add tB).add tC) ?_
        simp only [(Q _).sum]; exact tendsto_const_nhds
      mean := by
        refine tendsto_nhds_unique (((tA.neg.mul tu).add (tB.mul ts)).add
          (tC.mul (tv.const_add 1))) ?_
        simp only [(Q _).mean]; exact hyz
      P1 := le_of_tendsto_of_tendsto' (tC.mul (tv.const_add 1)) hyz fun i => (Q i).P1
      P2 := le_of_tendsto_of_tendsto' (tA.mul tu) (hyz.const_sub 1) fun i => (Q i).P2
      low := fun h => by
        refine tendsto_nhds_unique tA ?_
        simp only [(Q _).low h]; exact tendsto_const_nhds
      high := fun h => by
        refine tendsto_nhds_unique tC ?_
        simp only [(Q _).high h]; exact tendsto_const_nhds }
  have hcl := continuous_clamp hφ.cont
  have lim : Tendsto (fun i => (Q i).cost φ) U (𝓝 (R.cost φ)) := by
    simp only [fun i => (Q i).cost_clamp hk φ, R.cost_clamp hk φ]
    exact ((tA.mul ((hcl.tendsto _).comp (tu.const_sub (k : ℝ)))).add
      (tB.mul ((hcl.tendsto _).comp (ts.const_add (k : ℝ))))).add
      (tC.mul ((hcl.tendsto _).comp (tv.const_add ((k : ℝ) + 1))))
  simp only [hQ] at lim
  rw [tendsto_nhds_unique hc lim]
  exact LAt_le_cost hk hφ.nonneg R

/-- `z ↦ L φ (k + z)` is continuous on `[0,1]`. -/
theorem LAt_continuousOn (hφ : InK m φ) (hk : k < m) :
    ContinuousOn (LAt m k φ) (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.cont
    exact ⟨M, fun X hX => (le_abs_self _).trans (hM X hX)⟩
  have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have bd : ∀ y ∈ Set.Icc (0 : ℝ) 1, LAt m k φ y ∈ Set.Icc 0 M := fun y hy =>
    ⟨LAt_nonneg hk hφ.nonneg hy, (LAt_le_self hk hφ.nonneg hy).trans
      (hM _ ⟨add_nonneg (Nat.cast_nonneg k) hy.1, by linarith [hy.2]⟩)⟩
  have hM0 : 0 ≤ M := (bd 0 ⟨le_rfl, zero_le_one⟩).1.trans (bd 0 ⟨le_rfl, zero_le_one⟩).2
  -- near `z`, convexity bounds the function from above
  have upper : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      LAt m k φ y ≤ LAt m k φ z + (1 / z + 1 / (1 - z)) * M * |y - z| := by
    intro z hz y hy
    have q1 : 0 ≤ 1 / z := one_div_nonneg.2 hz.1
    have q2 : 0 ≤ 1 / (1 - z) := one_div_nonneg.2 (by linarith [hz.2])
    have fz := (bd z hz).1
    have aux : ∀ e ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, y = (1 - t) * z + t * e →
        LAt m k φ y ≤ LAt m k φ z + t * M := by
      intro e he t ht hyt
      have h1 := (LAt_convex hφ hk).2 hz he (by linarith [ht.2] : 0 ≤ 1 - t) ht.1 (by ring)
      simp only [smul_eq_mul] at h1
      rw [← hyt] at h1
      have h2 := mul_le_mul_of_nonneg_left (bd e he).2 ht.1
      have h3 := mul_nonneg ht.1 fz
      linarith
    rcases lt_trichotomy y z with h | h | h
    · have z0 : 0 < z := hy.1.trans_lt h
      have h1 := aux 0 ⟨le_rfl, zero_le_one⟩ ((z - y) / z)
        ⟨div_nonneg (by linarith) z0.le, (div_le_one z0).2 (by linarith [hy.1])⟩
        (by field_simp; ring)
      rw [abs_of_neg (by linarith)]
      have h2 : (z - y) / z * M = 1 / z * M * -(y - z) := by ring
      have h3 := mul_nonneg (mul_nonneg q2 hM0) (by linarith : 0 ≤ -(y - z))
      linarith
    · subst h; simp
    · have z1 : 0 < 1 - z := by linarith [hy.2]
      have h1 := aux 1 ⟨zero_le_one, le_rfl⟩ ((y - z) / (1 - z))
        ⟨div_nonneg (by linarith) z1.le, (div_le_one z1).2 (by linarith [hy.2])⟩
        (by field_simp; ring)
      rw [abs_of_pos (by linarith)]
      have h2 : (y - z) / (1 - z) * M = 1 / (1 - z) * M * (y - z) := by ring
      have h3 := mul_nonneg (mul_nonneg q1 hM0) (by linarith : 0 ≤ y - z)
      linarith
  intro z hz
  rw [ContinuousWithinAt, tendsto_iff_ultrafilter]
  intro U hU
  have hUz : Tendsto (fun y : ℝ => y) U (𝓝 z) := hU.trans nhdsWithin_le_nhds
  have hUm : ∀ᶠ y in (U : Filter ℝ), y ∈ Set.Icc (0 : ℝ) 1 := hU self_mem_nhdsWithin
  obtain ⟨c, -, hc⟩ := exists_ulim U (g := LAt m k φ) (hUm.mono bd)
  have e1 : c ≤ LAt m k φ z := by
    have h1 : Tendsto (fun y => LAt m k φ z + (1 / z + 1 / (1 - z)) * M * |y - z|) U
        (𝓝 (LAt m k φ z + (1 / z + 1 / (1 - z)) * M * |z - z|)) :=
      ((hUz.sub_const z).abs.const_mul _).const_add _
    rw [sub_self, abs_zero, mul_zero, add_zero] at h1
    exact le_of_tendsto_of_tendsto hc h1 (hUm.mono fun y hy => upper z hz y hy)
  have e2 : LAt m k φ z ≤ c := by
    -- replace the points outside `[0,1]` by `0`
    classical
    have ev : (fun y : ℝ => y) =ᶠ[(U : Filter ℝ)]
        fun y => if y ∈ Set.Icc (0 : ℝ) 1 then y else 0 :=
      hUm.mono fun y hy => (ite_eq_left hy).symm
    refine LAt_lsc (U := U) (y := fun y : ℝ => if y ∈ Set.Icc (0 : ℝ) 1 then y else 0) hφ hk
      (fun y => ?_) (hUz.congr' ev) (hc.congr' (ev.mono fun y hy => ?_))
    · by_cases h : y ∈ Set.Icc (0 : ℝ) 1
      · simp only [h, ite_true]
      · simp only [h, ite_false]; exact ⟨le_rfl, zero_le_one⟩
    · exact congrArg (LAt m k φ) hy
  rwa [le_antisymm e1 e2] at hc

/-- A function that is continuous on every `[k,k+1]`, `k < n`, is continuous on `[0,n]`. -/
theorem continuousOn_units {g : ℝ → ℝ} : ∀ n : ℕ,
    (∀ k < n, ContinuousOn g (Set.Icc (k : ℝ) (k + 1))) → ContinuousOn g (Set.Icc 0 (n : ℝ))
  | 0, _ => by simp
  | n + 1, h => by
    have h1 := continuousOn_units n fun k hk => h k (by omega)
    have h2 := h1.union_of_isClosed (h n (by omega)) isClosed_Icc isClosed_Icc
    rw [Set.Icc_union_Icc_eq_Icc (Nat.cast_nonneg n) (by linarith)] at h2
    push_cast; exact h2

/-- **Lemma 6: `L` maps `𝒦` into `𝒦`.** -/
theorem lemma6_inK (hm : 0 < m) (hφ : InK m φ) : InK m (L m φ) := by
  have i0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨continuousOn_units m fun k hk => ?_, fun x hx => ?_, ?_, ?_, fun k hk =>
    convexOn_shift (LAt_convex hφ hk) fun t ht => L_eq hφ hk ht⟩
  · have h1 : ContinuousOn (fun x : ℝ => LAt m k φ (x - k)) (Set.Icc (k : ℝ) (k + 1)) :=
      (LAt_continuousOn hφ hk).comp (by fun_prop) fun x hx =>
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine h1.congr fun x hx => ?_
    have := L_eq hφ hk (z := x - k) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rwa [add_sub_cancel] at this
  · obtain ⟨k, hk, h1, h2⟩ := exists_unit hm hx
    have := L_eq hφ hk (z := x - k) ⟨by linarith, by linarith⟩
    rw [add_sub_cancel] at this
    rw [this]; exact LAt_nonneg hk hφ.nonneg ⟨by linarith, by linarith⟩
  · have h1 := L_eq hφ hm i0
    have h2 := LAt_le_self hm hφ.nonneg i0
    have h3 := LAt_nonneg hm hφ.nonneg i0
    rw [Nat.cast_zero, add_zero] at h1 h2
    rw [hφ.zero] at h2
    rw [h1]; exact le_antisymm h2 h3
  · have hk : m - 1 < m := by omega
    have h1 := L_eq hφ hk i1
    have h2 := LAt_le_self hk hφ.nonneg i1
    have h3 := LAt_nonneg hk hφ.nonneg i1
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, sub_add_cancel] at h1 h2
    rw [hφ.top] at h2
    rw [h1]; exact le_antisymm h2 h3

/-- **Lemma 6: the simple properties of `L`.** -/
theorem lemma6 (hk : k < m) (hz : z ∈ Set.Icc (0 : ℝ) 1) (hφ : InK m φ) (hψ : InK m ψ) :
    -- monotone
    ((∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ ψ X) → LAt m k φ z ≤ LAt m k ψ z) ∧
    LAt m k φ z ≤ φ (k + z) ∧
    (∀ t : ℝ, 0 ≤ t → LAt m k (fun X => t * φ X) z = t * LAt m k φ z) ∧
    LAt m k φ z + LAt m k ψ z ≤ LAt m k (fun X => φ X + ψ X) z ∧
    -- contraction for the supremum norm
    (∀ ε : ℝ, (∀ X ∈ Set.Icc (0 : ℝ) m, |φ X - ψ X| ≤ ε) →
      |LAt m k φ z - LAt m k ψ z| ≤ ε) := by
  have : Nonempty (LPlan m k z) := ⟨LPlan.stay hz⟩
  refine ⟨fun h => LAt_mono hk hφ.nonneg h hz, LAt_le_self hk hφ.nonneg hz,
    fun t ht => LAt_smul t ht φ z, le_ciInf fun Q => ?_, fun ε h => ?_⟩
  · have h1 := LAt_le_cost hk hφ.nonneg Q
    have h2 := LAt_le_cost hk hψ.nonneg Q
    unfold LPlan.cost at *; linarith
  · have h1 := LAt_le_add hk hφ.nonneg (ψ := ψ) (ε := ε)
      (fun X hX => by linarith [(abs_le.1 (h X hX)).2]) hz
    have h2 := LAt_le_add hk hψ.nonneg (ψ := φ) (ε := ε)
      (fun X hX => by linarith [(abs_le.1 (h X hX)).1]) hz
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Lemma 6, whole numbers.** For `1 ≤ j ≤ m-1`, `L φ(j)` is the minimum of `p φ(X) + q φ(Y)`
over all splits `j = p X + q Y` with `X ∈ I_{j-1}`, `Y ∈ I_j`. -/
theorem lemma6_split {j : ℕ} (h0 : 0 < j) (hj : j < m) (hφ : InK m φ) :
    IsLeast {c : ℝ | ∃ p q X Y : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p + q = 1 ∧
      X ∈ Set.Icc ((j : ℝ) - 1) j ∧ Y ∈ Set.Icc (j : ℝ) (j + 1) ∧ p * X + q * Y = j ∧
      c = p * φ X + q * φ Y} (LAt m j φ 0) := by
  constructor
  · obtain ⟨Q, hQ⟩ := LAt_attained hφ hj (z := 0) ⟨le_rfl, zero_le_one⟩
    obtain ⟨u0, u1⟩ := Q.u_mem
    obtain ⟨s0, s1⟩ := Q.s_mem
    obtain ⟨v0, v1⟩ := Q.v_mem
    have hC : Q.C = 0 := by
      have h1 := Q.P1
      have h2 := mul_nonneg Q.C_nonneg v0
      linarith [Q.C_nonneg]
    have hsum := Q.sum
    have hmean := Q.mean
    rw [hC] at hsum hmean
    refine ⟨Q.A, Q.B, j - Q.u, j + Q.s, Q.A_nonneg, Q.B_nonneg, by linarith,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · linear_combination hmean + (j : ℝ) * hsum
    · rw [← hQ, LPlan.cost, hC]; ring
  · rintro c ⟨p, q, X, Y, hp, hq, hpq, hX, hY, he, rfl⟩
    have h1 : p * (j - X) ≤ 1 := by
      have := mul_le_mul (by linarith : p ≤ 1) (by linarith [hX.1] : (j : ℝ) - X ≤ 1)
        (by linarith [hX.2]) zero_le_one
      linarith
    let Q : LPlan m j 0 :=
      { A := p, B := q, C := 0, u := j - X, s := Y - j, v := 0
        A_nonneg := hp, B_nonneg := hq, C_nonneg := le_rfl
        u_mem := ⟨by linarith [hX.2], by linarith [hX.1]⟩
        s_mem := ⟨by linarith [hY.1], by linarith [hY.2]⟩
        v_mem := ⟨le_rfl, zero_le_one⟩
        sum := by linarith
        mean := by linear_combination he - (j : ℝ) * hpq
        P1 := by simp
        P2 := by linarith
        low := fun h => by omega
        high := fun _ => rfl }
    refine (LAt_le_cost hj hφ.nonneg Q).trans (le_of_eq ?_)
    simp only [LPlan.cost, Q]
    rw [sub_sub_cancel, add_sub_cancel]; ring

end Insider
