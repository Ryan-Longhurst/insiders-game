/-
Positivity of eigenfunctions (step 4 of the proof of Theorem 13), by an argument that is shorter
than the one in the paper.

If `L w < w` inside `(0,m)`, then for every `k` the graph of `w` over `[k-1,k+2]` has a chord that
lies below it and touches it at a point `p ≤ k` and at a point `q ≥ k+1`. The slopes of these
chords go down as `k` goes up. Both facts survive a limit, and they leave no room for zeros.
-/
import Insider.Limit

open Filter Topology

namespace Insider

variable {m : ℕ} {w φ : ℝ → ℝ}

/-- The chord of `w` from `p` to `q`, with slope `s`, lies below `w` on `[k-1,k+2] ∩ [0,m]`, and
`p ≤ k`, `q ≥ k+1`. -/
structure Contact (m k : ℕ) (w : ℝ → ℝ) (p q s : ℝ) : Prop where
  p_mem : p ∈ Set.Icc (0 : ℝ) m
  q_mem : q ∈ Set.Icc (0 : ℝ) m
  p_low : (k : ℝ) - 1 ≤ p
  p_le : p ≤ k
  q_ge : (k : ℝ) + 1 ≤ q
  q_high : q ≤ k + 2
  chord : w q = w p + s * (q - p)
  below : ∀ X ∈ Set.Icc (0 : ℝ) m, (k : ℝ) - 1 ≤ X → X ≤ k + 2 → w p + s * (X - p) ≤ w X

/-- If a line lies below `w` on `[k-1,k+2]`, it lies below `L w` on `I_k`. -/
theorem line_le_LAt {k : ℕ} (hk : k < m) {a s : ℝ}
    (h : ∀ X ∈ Set.Icc (0 : ℝ) m, (k : ℝ) - 1 ≤ X → X ≤ k + 2 → a + s * X ≤ w X) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) : a + s * (k + z) ≤ LAt m k w z := by
  have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have : Nonempty (LPlan m k z) := ⟨LPlan.stay hz⟩
  refine le_ciInf fun Q => ?_
  obtain ⟨u0, u1⟩ := Q.u_mem
  obtain ⟨s0, s1⟩ := Q.s_mem
  obtain ⟨v0, v1⟩ := Q.v_mem
  have h1 : Q.A * (a + s * (k - Q.u)) ≤ Q.A * w (k - Q.u) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [Q.low h0, zero_mul, zero_mul]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h0
      exact mul_le_mul_of_nonneg_left (h _ ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
        Q.A_nonneg
  have h2 : Q.B * (a + s * (k + Q.s)) ≤ Q.B * w (k + Q.s) :=
    mul_le_mul_of_nonneg_left (h _ ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
      Q.B_nonneg
  have h3 : Q.C * (a + s * (k + 1 + Q.v)) ≤ Q.C * w (k + 1 + Q.v) := by
    by_cases h0 : k + 1 = m
    · rw [Q.high h0, zero_mul, zero_mul]
    · have : (k : ℝ) + 2 ≤ m := by
        have : k + 2 ≤ m := by omega
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_left (h _ ⟨by linarith, by linarith⟩ (by linarith) (by linarith))
        Q.C_nonneg
  unfold LPlan.cost
  linear_combination h1 + h2 + h3 - (a + s * k) * Q.sum - s * Q.mean

/-- **Contact chords exist** when `L w < w` inside. They touch strictly outside `I_k`, except at
the ends of `[0,m]`. -/
theorem exists_contact (hw : InK m w)
    (hlt : ∀ k < m, ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 < (k : ℝ) + z → (k : ℝ) + z < m →
      LAt m k w z < w (k + z)) {k : ℕ} (hk : k < m) :
    ∃ p q s, Contact m k w p q s ∧ (0 < k → p < k) ∧ (k + 1 < m → (k : ℝ) + 1 < q) := by
  have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- `p` ranges over `[lo,k]` and `q` over `[k+1,hi]`
  set lo : ℝ := max 0 (k - 1) with hlo
  set hi : ℝ := min m (k + 2) with hhi
  have lo0 : 0 ≤ lo := le_max_left _ _
  have lo1 : (k : ℝ) - 1 ≤ lo := le_max_right _ _
  have lok : lo ≤ k := max_le hk0 (by linarith)
  have hi0 : hi ≤ m := min_le_left _ _
  have hi1 : hi ≤ k + 2 := min_le_right _ _
  have hik : (k : ℝ) + 1 ≤ hi := le_min hkm (by linarith)
  -- the height of the chord from `p` to `q` over the point `k + 1/2`
  let c : ℝ × ℝ → ℝ := fun r =>
    (w r.1 * (r.2 - (k + 1 / 2)) + w r.2 * (k + 1 / 2 - r.1)) / (r.2 - r.1)
  have hcont : ContinuousOn c (Set.Icc lo k ×ˢ Set.Icc ((k : ℝ) + 1) hi) := by
    have w1 : ContinuousOn (fun r : ℝ × ℝ => w r.1) (Set.Icc lo k ×ˢ Set.Icc ((k : ℝ) + 1) hi) :=
      hw.cont.comp continuousOn_fst fun r hr => ⟨lo0.trans hr.1.1, by linarith [hr.1.2]⟩
    have w2 : ContinuousOn (fun r : ℝ × ℝ => w r.2) (Set.Icc lo k ×ˢ Set.Icc ((k : ℝ) + 1) hi) :=
      hw.cont.comp continuousOn_snd fun r hr => ⟨by linarith [hr.2.1], hr.2.2.trans hi0⟩
    have f1 : Continuous fun r : ℝ × ℝ => r.2 - ((k : ℝ) + 1 / 2) := by fun_prop
    have f2 : Continuous fun r : ℝ × ℝ => (k : ℝ) + 1 / 2 - r.1 := by fun_prop
    have f3 : Continuous fun r : ℝ × ℝ => r.2 - r.1 := by fun_prop
    have f4 := ((w1.mul f1.continuousOn).add (w2.mul f2.continuousOn)).div f3.continuousOn
      (fun r hr => by
        have h1 := hr.1.2
        have h2 := hr.2.1
        have : 0 < r.2 - r.1 := by linarith
        exact this.ne')
    exact f4
  obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (⟨(k, k + 1), ⟨⟨lok, le_rfl⟩, ⟨le_rfl, hik⟩⟩⟩ :
      (Set.Icc lo (k : ℝ) ×ˢ Set.Icc ((k : ℝ) + 1) hi).Nonempty) hcont
  simp only at hp hq
  have hpq : 0 < q - p := by linarith [hp.2, hq.1]
  obtain ⟨s, hs⟩ : ∃ s, s = (w q - w p) / (q - p) := ⟨_, rfl⟩
  have hchord : w q = w p + s * (q - p) := by rw [hs]; field_simp; ring
  have hcpq : c (p, q) = w p + s * (k + 1 / 2 - p) := by
    simp only [c]; rw [div_eq_iff hpq.ne', hchord]; ring
  -- `ℓ ≤ w` to the left of `I_k`
  have left : ∀ X ∈ Set.Icc lo (k : ℝ), w p + s * (X - p) ≤ w X := by
    intro X hX
    have h1 : c (p, q) ≤ c (X, q) := isMinOn_iff.1 hmin (X, q) ⟨hX, hq⟩
    have hXq : 0 < q - X := by linarith [hX.2, hq.1]
    rw [hcpq] at h1
    simp only [c] at h1
    rw [le_div_iff₀ hXq, hchord] at h1
    have h2 : 0 < q - (k + 1 / 2) := by linarith [hq.1]
    refine le_of_mul_le_mul_right ?_ h2
    linarith
  have right : ∀ X ∈ Set.Icc ((k : ℝ) + 1) hi, w p + s * (X - p) ≤ w X := by
    intro X hX
    have h1 : c (p, q) ≤ c (p, X) := isMinOn_iff.1 hmin (p, X) ⟨hp, hX⟩
    have hXq : 0 < X - p := by linarith [hX.1, hp.2]
    rw [hcpq] at h1
    simp only [c] at h1
    rw [le_div_iff₀ hXq] at h1
    have h2 : 0 < (k + 1 / 2) - p := by linarith [hp.2]
    refine le_of_mul_le_mul_right ?_ h2
    linarith
  -- the lowest point of `w - ℓ` on `I_k`
  have subm : ∀ X ∈ Set.Icc (k : ℝ) (k + 1), X ∈ Set.Icc (0 : ℝ) m := fun X hX =>
    ⟨hk0.trans hX.1, hX.2.trans hkm⟩
  have hc2 : ContinuousOn (fun X => w X - (w p + s * (X - p))) (Set.Icc (k : ℝ) (k + 1)) :=
    (hw.cont.mono subm).sub (by fun_prop)
  obtain ⟨x, hx, hxmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨(k : ℝ), le_rfl, by linarith⟩ : (Set.Icc (k : ℝ) (k + 1)).Nonempty) hc2
  -- it is not a point of contact, unless `x` is an end of `[0,m]`
  have touch : ∀ y ∈ Set.Icc (k : ℝ) (k + 1), 0 < y → y < m →
      w y - (w p + s * (y - p)) ≤ 0 →
      (∀ X ∈ Set.Icc (k : ℝ) (k + 1),
        w y - (w p + s * (y - p)) ≤ w X - (w p + s * (X - p))) → False := by
    intro y hy y0 ym hneg hle
    have hz : y - k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h1 := line_le_LAt (w := w) hk (a := w y - s * y) (s := s) (fun X hX hX1 hX2 => ?_) hz
    · have h2 := hlt k hk (y - k) hz (by linarith) (by linarith)
      rw [add_sub_cancel] at h1 h2
      linarith
    · rcases le_total X k with h2 | h2
      · linarith [left X ⟨max_le hX.1 hX1, h2⟩]
      · rcases le_total X (k + 1) with h3 | h3
        · linarith [hle X ⟨h2, h3⟩]
        · linarith [right X ⟨h3, le_min hX.2 hX2⟩]
  have mid : ∀ X ∈ Set.Icc (k : ℝ) (k + 1), w p + s * (X - p) ≤ w X := by
    by_contra hcon
    push Not at hcon
    obtain ⟨X, hX, hXlt⟩ := hcon
    have h1 : w x - (w p + s * (x - p)) ≤ w X - (w p + s * (X - p)) := hxmin hX
    have h2 : w x - (w p + s * (x - p)) < 0 := by linarith
    refine touch x hx ?_ ?_ h2.le fun Y hY => hxmin hY
    · rcases (subm x hx).1.eq_or_lt with h3 | h3
      · have h4 : x = k := le_antisymm (by rw [← h3]; exact hk0) hx.1
        have := left k ⟨lok, le_rfl⟩
        rw [h4] at h2; linarith
      · exact h3
    · rcases (subm x hx).2.eq_or_lt with h3 | h3
      · have h4 : x = k + 1 := le_antisymm hx.2 (by rw [h3]; exact hkm)
        have := right (k + 1) ⟨le_rfl, hik⟩
        rw [h4] at h2; linarith
      · exact h3
  refine ⟨p, q, s, ⟨⟨lo0.trans hp.1, by linarith [hp.2]⟩, ⟨by linarith [hq.1], hq.2.trans hi0⟩,
    lo1.trans hp.1, hp.2, hq.1, hq.2.trans hi1, hchord, fun X hX hX1 hX2 => ?_⟩, fun h0 => ?_,
    fun h0 => ?_⟩
  · rcases le_total X k with h2 | h2
    · exact left X ⟨max_le hX.1 hX1, h2⟩
    · rcases le_total X (k + 1) with h3 | h3
      · exact mid X ⟨h2, h3⟩
      · exact right X ⟨h3, le_min hX.2 hX2⟩
  · refine hp.2.lt_of_ne fun h => ?_
    have hk1 : (0 : ℝ) < k := by exact_mod_cast h0
    refine touch p (by rw [h]; exact ⟨le_rfl, by linarith⟩) (by rw [h]; exact hk1)
      (by rw [h]; linarith) (by simp) fun X hX => ?_
    linarith [mid X hX]
  · refine hq.1.lt_of_ne' fun h => ?_
    have hk1 : (k : ℝ) + 1 < m := by exact_mod_cast h0
    refine touch q (by rw [h]; exact ⟨by linarith, le_rfl⟩) (by rw [h]; linarith)
      (by rw [h]; exact hk1) (by linarith) fun X hX => ?_
    linarith [mid X hX]

/-- The slopes of the chords go down. -/
theorem slope_order {k : ℕ} {p q s p' q' s' : ℝ} (h : Contact m k w p q s)
    (h' : Contact m (k + 1) w p' q' s') (hq : (k : ℝ) + 1 < q) (hp' : p' < k + 1) : s' ≤ s := by
  have c1 := h.chord
  have c2 := h'.p_low
  have c3 := h'.q_ge
  have c4 := h.q_high
  have c5 := h.p_low
  push_cast at c2 c3
  have h1 := h'.below q h.q_mem (by push_cast; linarith) (by push_cast; linarith)
  have h2 := h.below p' h'.p_mem (by linarith) (by linarith)
  have h3 : (s' - s) * (q - p') ≤ 0 := by linarith
  by_contra hcon
  push Not at hcon
  have := mul_pos (sub_pos.2 hcon) (by linarith : 0 < q - p')
  linarith

/-- What is left of the chords in the limit: contact, and slopes in order. -/
def Chords (m : ℕ) (φ : ℝ → ℝ) (p q s : ℕ → ℝ) : Prop :=
  (∀ k < m, Contact m k φ (p k) (q k) (s k)) ∧ ∀ k, k + 1 < m → s (k + 1) ≤ s k

theorem exists_chords (hw : InK m w)
    (hlt : ∀ k < m, ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 < (k : ℝ) + z → (k : ℝ) + z < m →
      LAt m k w z < w (k + z)) : ∃ p q s, Chords m w p q s := by
  have : ∀ k, ∃ t : ℝ × ℝ × ℝ, k < m → Contact m k w t.1 t.2.1 t.2.2 ∧
      (0 < k → t.1 < k) ∧ (k + 1 < m → (k : ℝ) + 1 < t.2.1) := by
    intro k
    by_cases hk : k < m
    · obtain ⟨p, q, s, h⟩ := exists_contact hw hlt hk
      exact ⟨(p, q, s), fun _ => h⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose t ht using this
  refine ⟨fun k => (t k).1, fun k => (t k).2.1, fun k => (t k).2.2, fun k hk => (ht k hk).1,
    fun k hk => ?_⟩
  have h1 := ht k (by omega)
  have h2 := ht (k + 1) hk
  refine slope_order h1.1 h2.1 (h1.2.2 hk) ?_
  have := h2.2.1 (by omega)
  push_cast at this
  exact this

/-- **Chords pass to the limit.** -/
theorem Chords.limit {ι : Type*} {U : Ultrafilter ι} {w : ι → ℝ → ℝ} {M Λ : ℝ}
    (hK : ∀ i, InK m (w i)) (hM : ∀ i, ∀ X ∈ Set.Icc (0 : ℝ) m, w i X ≤ M)
    (hL : LipOn m Λ φ) (hU : UnifTo m U w φ)
    (h : ∀ i, ∃ p q s, Chords m (w i) p q s) : ∃ p q s, Chords m φ p q s := by
  choose p q s hc ho using h
  -- limits of the numbers
  have lims : ∀ k, ∃ t : ℝ × ℝ × ℝ, k < m → (t.1 ∈ Set.Icc (0 : ℝ) m ∧
      Tendsto (fun i => p i k) U (𝓝 t.1)) ∧ (t.2.1 ∈ Set.Icc (0 : ℝ) m ∧
      Tendsto (fun i => q i k) U (𝓝 t.2.1)) ∧ Tendsto (fun i => s i k) U (𝓝 t.2.2) := by
    intro k
    by_cases hk : k < m
    · obtain ⟨a, ha, ha'⟩ := exists_ulim U (g := fun i => p i k)
        (Eventually.of_forall fun i => (hc i k hk).p_mem)
      obtain ⟨b, hb, hb'⟩ := exists_ulim U (g := fun i => q i k)
        (Eventually.of_forall fun i => (hc i k hk).q_mem)
      obtain ⟨c, -, hc'⟩ := exists_ulim U (g := fun i => s i k) (a := -M) (b := M)
        (Eventually.of_forall fun i => by
          have h1 := hc i k hk
          have e1 := (hK i).nonneg _ h1.p_mem
          have e2 := (hK i).nonneg _ h1.q_mem
          have e3 := hM i _ h1.p_mem
          have e4 := hM i _ h1.q_mem
          have e5 := h1.chord
          have e6 : 1 ≤ q i k - p i k := by linarith [h1.p_le, h1.q_ge]
          have M0 : 0 ≤ M := e1.trans e3
          constructor
          · by_contra hcon
            push Not at hcon
            have : s i k * (q i k - p i k) ≤ s i k * 1 :=
              mul_le_mul_of_nonpos_left e6 (by linarith)
            linarith
          · by_contra hcon
            push Not at hcon
            have : s i k * 1 ≤ s i k * (q i k - p i k) :=
              mul_le_mul_of_nonneg_left e6 (by linarith)
            linarith)
      exact ⟨(a, b, c), fun _ => ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hc'⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose t ht using lims
  -- values at moving points converge
  have moving : ∀ {x : ι → ℝ} {y : ℝ}, (∀ i, x i ∈ Set.Icc (0 : ℝ) m) → y ∈ Set.Icc (0 : ℝ) m →
      Tendsto x U (𝓝 y) → Tendsto (fun i => w i (x i)) U (𝓝 (φ y)) := by
    intro x y hx hy hxy
    have h1 : Tendsto (fun i => φ (x i)) U (𝓝 (φ y)) := by
      have := (hL.continuousOn y hy).tendsto
      exact this.comp (tendsto_nhdsWithin_iff.2 ⟨hxy, Eventually.of_forall hx⟩)
    have h2 : Tendsto (fun i => w i (x i) - φ (x i)) U (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hU (ε / 2) (half_pos hε)] with i hi
      rw [Real.dist_eq, sub_zero]
      exact (hi _ (hx i)).trans_lt (half_lt_self hε)
    simpa using h2.add h1
  refine ⟨fun k => (t k).1, fun k => (t k).2.1, fun k => (t k).2.2, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c2⟩ := ht k hk
    have wp := moving (fun i => (hc i k hk).p_mem) a1 a2
    have wq := moving (fun i => (hc i k hk).q_mem) b1 b2
    refine ⟨a1, b1, ge_of_tendsto' a2 fun i => (hc i k hk).p_low,
      le_of_tendsto' a2 fun i => (hc i k hk).p_le, ge_of_tendsto' b2 fun i => (hc i k hk).q_ge,
      le_of_tendsto' b2 fun i => (hc i k hk).q_high, ?_, fun X hX hX1 hX2 => ?_⟩
    · refine tendsto_nhds_unique wq ?_
      simp only [fun i => (hc i k hk).chord]
      exact wp.add (c2.mul (b2.sub a2))
    · exact le_of_tendsto_of_tendsto' (wp.add (c2.mul (tendsto_const_nhds.sub a2))) (hU.at hX)
        fun i => (hc i k hk).below X hX hX1 hX2
  · exact le_of_tendsto_of_tendsto' (ht (k + 1) hk).2.2 (ht k (by omega)).2.2 fun i => ho i k hk

/-- **Positivity.** A function in `𝒦` with such chords and with `L φ = r φ`, `r ≠ 0`, is either
`0` at all whole numbers or positive on `(0,m)`, with non-zero slopes at both ends. -/
theorem Chords.positive (hm3 : 3 ≤ m) (hφ : InK m φ) {p q s : ℕ → ℝ} (h : Chords m φ p q s) {r : ℝ}
    (hr : r ≠ 0) (hL : ∀ k < m, ∀ z ∈ Set.Icc (0 : ℝ) 1, LAt m k φ z = r * φ (k + z))
    (hne : ∃ j < m, φ j ≠ 0) :
    (∀ x : ℝ, 0 < x → x < m → 0 < φ x) ∧
    (∃ a > 0, ∀ x ∈ Set.Icc (0 : ℝ) 1, a * x ≤ φ x) ∧
    (∃ a > 0, ∀ x ∈ Set.Icc ((m : ℝ) - 1) m, a * (m - x) ≤ φ x) := by
  obtain ⟨hc, ho⟩ := h
  have hm : 0 < m := by omega
  have nn := hφ.nonneg
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have p0 : p 0 = 0 := le_antisymm (by simpa using (hc 0 hm).p_le) (hc 0 hm).p_mem.1
  -- the first chord goes up
  have s0 : 0 < s 0 := by
    by_contra hcon
    push Not at hcon
    have sneg : ∀ k < m, s k ≤ 0 := by
      intro k
      induction k with
      | zero => exact fun _ => hcon
      | succ k ih => exact fun hk => (ho k hk).trans (ih (by omega))
    -- then `φ` vanishes at every right contact point
    have qz : ∀ k < m, φ (q k) = 0 := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h1 := hc 0 hk
        have h2 := h1.chord
        rw [p0, hφ.zero, zero_add, sub_zero] at h2
        exact le_antisymm (by rw [h2]; exact mul_nonpos_of_nonpos_of_nonneg hcon h1.q_mem.1)
          (nn _ h1.q_mem)
      | succ k ih =>
        intro hk
        have h1 := hc k (by omega)
        have h2 := hc (k + 1) hk
        have e1 := h1.q_ge
        have e2 := h1.q_high
        have e3 := h2.q_ge
        have h3 := h2.below (q k) h1.q_mem (by push_cast; linarith) (by push_cast; linarith)
        rw [ih (by omega)] at h3
        have h4 := h2.chord
        push_cast at e3
        have h5 := mul_le_mul_of_nonpos_left (by linarith : q k ≤ q (k + 1)) (sneg (k + 1) hk)
        exact le_antisymm (by linarith) (nn _ h2.q_mem)
    -- so every whole number can be split between two zeros
    obtain ⟨j, hj, hjne⟩ := hne
    have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; exact absurd (by simpa using hφ.zero) hjne
      · exact h
    have hj0' : (1 : ℝ) ≤ j := by exact_mod_cast hj0
    obtain ⟨a, ha0, ha1, hza⟩ : ∃ a : ℝ, (j : ℝ) - 1 ≤ a ∧ a ≤ j ∧ φ a = 0 := by
      rcases Nat.lt_or_ge j 2 with h | h
      · have : j = 1 := by omega
        subst this
        exact ⟨0, by simp, by simp, hφ.zero⟩
      · have h1 := hc (j - 2) (by omega)
        have e1 := h1.q_ge
        have e2 := h1.q_high
        rw [Nat.cast_sub h] at e1 e2
        push_cast at e1 e2
        exact ⟨q (j - 2), by linarith, by linarith, qz _ (by omega)⟩
    obtain ⟨b, hb0, hb1, hzb⟩ : ∃ b : ℝ, (j : ℝ) ≤ b ∧ b ≤ j + 1 ∧ φ b = 0 := by
      have h1 := hc (j - 1) (by omega)
      have e1 := h1.q_ge
      have e2 := h1.q_high
      rw [Nat.cast_sub hj0] at e1 e2
      push_cast at e1 e2
      exact ⟨q (j - 1), by linarith, by linarith, qz _ (by omega)⟩
    have hbj : (j : ℝ) < b := hb0.lt_of_ne fun h => hjne (by rw [h]; exact hzb)
    have hab : 0 < b - a := by linarith
    have hAu : (b - j) / (b - a) * (j - a) = (b - j) * (j - a) / (b - a) := by ring
    let Q : LPlan m j 0 :=
      { A := (b - j) / (b - a), B := (j - a) / (b - a), C := 0, u := j - a, s := b - j, v := 0
        A_nonneg := div_nonneg (by linarith) hab.le
        B_nonneg := div_nonneg (by linarith) hab.le
        C_nonneg := le_rfl
        u_mem := ⟨by linarith, by linarith⟩, s_mem := ⟨by linarith, by linarith⟩
        v_mem := ⟨le_rfl, zero_le_one⟩
        sum := by field_simp; ring
        mean := by field_simp; ring
        P1 := by simp
        P2 := by
          have h1 : (b - j) / (b - a) ≤ 1 := (div_le_one hab).2 (by linarith)
          have h2 : 0 ≤ (b - j) / (b - a) := div_nonneg (by linarith) hab.le
          have := mul_le_mul h1 (by linarith : (j : ℝ) - a ≤ 1) (by linarith) zero_le_one
          linarith
        low := fun h => by omega
        high := fun _ => rfl }
    have h1 := LAt_le_cost hj nn Q
    have h2 : Q.cost φ = 0 := by
      simp only [LPlan.cost, Q]
      rw [sub_sub_cancel, add_sub_cancel, hza, hzb]; ring
    rw [h2, hL j hj 0 ⟨le_rfl, zero_le_one⟩, add_zero] at h1
    have h3 := LAt_nonneg hj nn (z := 0) ⟨le_rfl, zero_le_one⟩
    rw [hL j hj 0 ⟨le_rfl, zero_le_one⟩, add_zero] at h3
    exact (mul_ne_zero hr hjne) (le_antisymm h1 h3)
  have near0 : ∀ X ∈ Set.Icc (0 : ℝ) m, X ≤ 2 → s 0 * X ≤ φ X := by
    intro X hX hX2
    have := (hc 0 hm).below X hX (by push_cast; linarith [hX.1]) (by push_cast; linarith)
    rw [p0, hφ.zero, zero_add, sub_zero] at this
    exact this
  -- no zeros, one interval after another
  have nz : ∀ k < m, ∀ x ∈ Set.Icc (k : ℝ) (k + 1), 0 < x → x < m → φ x ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro _ x hx x0 xm hz
      have := near0 x ⟨x0.le, xm.le⟩ (by push_cast at hx; linarith [hx.2])
      linarith [mul_pos s0 x0]
    | succ k ih =>
      intro hk x hx x0 xm hz
      push_cast at hx
      have ihk := ih (by omega)
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        have := near0 x ⟨x0.le, xm.le⟩ (by push_cast at hx; linarith [hx.2])
        linarith [mul_pos s0 x0]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h0
      rcases hx.1.eq_or_lt with h1 | h1
      · exact ihk x ⟨by linarith, h1.ge⟩ x0 xm hz
      -- the chord of this interval is non-negative at `p` and `q`, and `≤ 0` at `x`
      have hck := hc (k + 1) hk
      have e1 := hck.p_le
      have e2 := hck.q_ge
      have e3 := hck.p_low
      have e4 := hck.chord
      push_cast at e1 e2 e3
      have np := nn _ hck.p_mem
      have nq := nn _ hck.q_mem
      have e5 := hck.below x ⟨x0.le, xm.le⟩ (by push_cast; linarith) (by push_cast; linarith [hx.2])
      rw [hz] at e5
      have hpx : 0 < x - p (k + 1) := by linarith
      have hsle : s (k + 1) ≤ 0 := by
        by_contra hcon
        push Not at hcon
        linarith [mul_pos hcon hpx]
      have hs0 : 0 ≤ s (k + 1) := by
        rcases hx.2.lt_or_eq with h2 | h2
        · by_contra hcon
          push Not at hcon
          have := mul_neg_of_neg_of_pos hcon (by linarith : 0 < q (k + 1) - x)
          linarith
        · -- `x` is a whole number: use the next chord
          have hk2 : k + 1 + 1 < m := by
            have : ((k + 1 + 1 : ℕ) : ℝ) < m := by push_cast; linarith
            exact_mod_cast this
          refine le_trans ?_ (ho (k + 1) hk2)
          have hck' := hc (k + 1 + 1) hk2
          have f1 := hck'.p_le
          have f2 := hck'.q_ge
          have f4 := hck'.chord
          push_cast at f1 f2
          have f5 := hck'.below x ⟨x0.le, xm.le⟩ (by push_cast; linarith) (by push_cast; linarith)
          rw [hz] at f5
          have nq' := nn _ hck'.q_mem
          by_contra hcon
          push Not at hcon
          have := mul_neg_of_neg_of_pos hcon (by linarith : 0 < q (k + 1 + 1) - x)
          linarith
      have hs1 : s (k + 1) = 0 := le_antisymm hsle hs0
      -- so `p` is a zero as well, one interval further left
      rw [hs1, zero_mul, add_zero] at e5
      exact ihk (p (k + 1)) ⟨by linarith, e1⟩ (by linarith) (by linarith) (le_antisymm e5 np)
  have pos : ∀ x : ℝ, 0 < x → x < m → 0 < φ x := by
    intro x x0 xm
    obtain ⟨k, hk, h1, h2⟩ := exists_unit hm ⟨x0.le, xm.le⟩
    exact lt_of_le_of_ne (nn x ⟨x0.le, xm.le⟩) (nz k hk x ⟨h1, h2⟩ x0 xm).symm
  refine ⟨pos, ⟨s 0, s0, fun x hx => near0 x ⟨hx.1, by linarith [hx.2]⟩ (by linarith [hx.2])⟩, ?_⟩
  -- the last chord goes down to `φ(m) = 0`
  have hk : m - 1 < m := by omega
  have hck := hc (m - 1) hk
  have cast1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have e1 := hck.p_le
  have e2 := hck.q_ge
  have e3 := hck.p_low
  have e4 := hck.chord
  rw [cast1] at e1 e2 e3
  have hq : q (m - 1) = m := le_antisymm hck.q_mem.2 (by linarith)
  rw [hq, hφ.top] at e4
  have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hp := pos (p (m - 1)) (by linarith) (by linarith)
  have hmp : 0 < m - p (m - 1) := by linarith
  have hsneg : s (m - 1) < 0 := by
    by_contra hcon
    push Not at hcon
    linarith [mul_nonneg hcon hmp.le]
  refine ⟨-s (m - 1), by linarith, fun x hx => ?_⟩
  have := hck.below x ⟨by linarith [hx.1], hx.2⟩ (by rw [cast1]; linarith [hx.1])
    (by rw [cast1]; linarith [hx.2])
  linarith

end Insider
