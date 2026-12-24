/-
**Lemma 7** (duality) in the form in which the paper uses it, and a counterexample showing
that the Lipschitz condition is needed.

An earlier draft of the paper said that for every `φ ∈ 𝒦` and every `z ∈ [0,1]` the number `L φ(k+z)` is the *maximum*
of `λ(z)` over the multipliers. For Lipschitz `φ` this is right (`lemma7`). Without the Lipschitz
condition it is right for `0 < z < 1` (`strong_duality`) but can fail at `z = 1`
(`lemma7_needs_lipschitz`).
-/
import Insider.Lemma6
import Insider.Duality
import Insider.ThreeBids
import Mathlib.Tactic.IntervalCases

open Filter Topology

namespace Insider

variable {m k : ℕ} {φ : ℝ → ℝ} {z : ℝ}

/-- **Lemma 7** with all its bounds, for every `k < m` and `z ∈ [0,1]`. (At the two ends of
`[0,m]` this allows one weight to be non-zero; `lemma7` removes it.) -/
theorem lemma7_all (hφ : InK m φ) (hk : k < m) {M Λ : ℝ}
    (hM : ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ M) (hΛ : 0 ≤ Λ) (hL : LipOn m Λ φ)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∃ l₀ l₁ a b, Mult m k φ l₀ l₁ a b ∧ l₀ + l₁ * z = LAt m k φ z ∧ a ≤ M ∧ b ≤ M + Λ ∧
      |l₁| ≤ 2 * M + Λ := by
  have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hM0 : 0 ≤ M := (hφ.nonneg 0 ⟨le_rfl, by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩).trans
    (hM 0 ⟨le_rfl, by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩)
  -- approach `z` from inside `(0,1)`
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1 + 1)
  let y : ℕ → ℝ := fun n => (1 - d n) * z + d n * (1 / 2)
  have d0 : ∀ n, 0 < d n := fun n => by positivity
  have d1 : ∀ n, d n < 1 := fun n => by
    change 1 / ((n : ℝ) + 1 + 1) < 1
    rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have y0 : ∀ n, 0 < y n := fun n => by
    have h1 := mul_nonneg (sub_nonneg.2 (d1 n).le) hz.1
    have h2 := d0 n
    change 0 < (1 - d n) * z + d n * (1 / 2); linarith
  have y1 : ∀ n, y n < 1 := fun n => by
    have h1 := mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.2 (d1 n).le)
    have h2 := d0 n
    change (1 - d n) * z + d n * (1 / 2) < 1; linarith
  have ty : Tendsto y (hyperfilter ℕ) (𝓝 z) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto d atTop (𝓝 0) := by
      have := (tendsto_add_atTop_iff_nat 1).2 h1
      simpa [d] using this
    have h3 : Tendsto y atTop (𝓝 ((1 - 0) * z + 0 * (1 / 2))) :=
      ((h2.const_sub 1).mul_const z).add (h2.mul_const _)
    rw [show (1 - 0 : ℝ) * z + 0 * (1 / 2) = z by ring] at h3
    exact h3.mono_left Nat.hyperfilter_le_atTop
  have key : ∀ n, ∃ t : ℝ × ℝ × ℝ × ℝ, Mult m k φ t.1 t.2.1 t.2.2.1 t.2.2.2 ∧
      t.1 + t.2.1 * y n = LAt m k φ (y n) ∧ t.2.2.1 ≤ M ∧ t.2.2.2 ≤ M + Λ ∧
      |t.2.1| ≤ 2 * M + Λ := fun n => by
    have hy : y n ∈ Set.Icc (0 : ℝ) 1 := ⟨(y0 n).le, (y1 n).le⟩
    obtain ⟨l₀, l₁, a, b, h1, h2⟩ := strong_duality hφ hk hM (y0 n) (y1 n) le_rfl
    obtain ⟨l₀', l₁', a', b', h3, h4, -, h5, -, h6, h7⟩ := h1.bounded hφ hk hM hΛ hL (y0 n) (y1 n)
      (by rw [h2]; exact LAt_nonneg hk hφ.nonneg hy)
    exact ⟨(l₀', l₁', a', b'), h3, le_antisymm (h3.le_LAt hk hy) (h2 ▸ h4), h6, h7, h5⟩
  choose t ht using key
  have bd : ∀ n, LAt m k φ (y n) ∈ Set.Icc 0 M := fun n => by
    have hy : y n ∈ Set.Icc (0 : ℝ) 1 := ⟨(y0 n).le, (y1 n).le⟩
    exact ⟨LAt_nonneg hk hφ.nonneg hy, (LAt_le_self hk hφ.nonneg hy).trans
      (hM _ ⟨add_nonneg (Nat.cast_nonneg k) hy.1, by linarith [hy.2]⟩)⟩
  obtain ⟨l₁, h1, t1⟩ := exists_ulim (hyperfilter ℕ) (g := fun n => (t n).2.1)
    (Eventually.of_forall fun n => abs_le.1 (ht n).2.2.2.2)
  obtain ⟨a, ha, ta⟩ := exists_ulim (hyperfilter ℕ) (g := fun n => (t n).2.2.1)
    (Eventually.of_forall fun n => ⟨(ht n).1.a_nonneg, (ht n).2.2.1⟩)
  obtain ⟨b, hb, tb⟩ := exists_ulim (hyperfilter ℕ) (g := fun n => (t n).2.2.2)
    (Eventually.of_forall fun n => ⟨(ht n).1.b_nonneg, (ht n).2.2.2.1⟩)
  obtain ⟨c, -, tc⟩ := exists_ulim (hyperfilter ℕ) (g := fun n => LAt m k φ (y n))
    (Eventually.of_forall bd)
  have t0 : Tendsto (fun n => (t n).1) (hyperfilter ℕ) (𝓝 (c - l₁ * z)) := by
    have : ∀ n, (t n).1 = LAt m k φ (y n) - (t n).2.1 * y n := fun n => by
      linarith [(ht n).2.1]
    simp only [this]
    exact tc.sub (t1.mul ty)
  have hmult : Mult m k φ (c - l₁ * z) l₁ a b := by
    refine ⟨ha.1, hb.1, fun h => ?_, fun h => ?_, fun h s hs => ?_, fun s hs => ?_,
      fun h s hs => ?_⟩
    · refine tendsto_nhds_unique ta ?_
      simp only [(ht _).1.low h]; exact tendsto_const_nhds
    · refine tendsto_nhds_unique tb ?_
      simp only [(ht _).1.high h]; exact tendsto_const_nhds
    · exact le_of_tendsto' (((t0.add (t1.mul_const s)).add tb).add (ta.mul_const s))
        fun n => (ht n).1.Dm h s hs
    · exact le_of_tendsto' (((t0.add (t1.mul_const s)).add (ta.mul_const s)).add
        (tb.mul_const (1 - s))) fun n => (ht n).1.Dz s hs
    · exact le_of_tendsto' ((t0.add (t1.mul_const s)).add (tb.mul_const (1 - s)))
        fun n => (ht n).1.Dp h s hs
  have hle := LAt_lsc hφ hk (fun n => ⟨(y0 n).le, (y1 n).le⟩) ty tc
  exact ⟨_, l₁, a, b, hmult, le_antisymm (hmult.le_LAt hk hz) (by linarith), ha.2, hb.2,
    abs_le.2 h1⟩

/-- **Lemma 7** as the paper states it, for Lipschitz `φ`: the maximum is attained, with the
stated bounds, and with `a = b = 0` for `k = 0` and `k = m-1`. Together with weak duality
(`Mult.le_LAt`) this says that `L φ(k+z)` is the maximum of `λ(z)`. -/
theorem lemma7 (hm : 2 ≤ m) (hφ : InK m φ) (hk : k < m) {M Λ : ℝ}
    (hM : ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ M) (hΛ : 0 ≤ Λ) (hL : LipOn m Λ φ)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∃ l₀ l₁ a b, Mult m k φ l₀ l₁ a b ∧ (k = 0 ∨ k + 1 = m → a = 0 ∧ b = 0) ∧
      l₀ + l₁ * z = LAt m k φ z ∧ a ≤ M ∧ b ≤ M + Λ ∧ |l₁| ≤ 2 * M + Λ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, l₀ + l₁ * t ≤ M := by
  have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hM0 : 0 ≤ M := (hφ.nonneg 0 ⟨le_rfl, by linarith⟩).trans (hM 0 ⟨le_rfl, by linarith⟩)
  have height : ∀ {l₀ l₁ a b : ℝ}, Mult m k φ l₀ l₁ a b → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      l₀ + l₁ * t ≤ M := fun h t ht => by
    have h1 := h.Dz t ht
    have h2 := mul_nonneg h.a_nonneg ht.1
    have h3 := mul_nonneg h.b_nonneg (sub_nonneg.2 ht.2)
    linarith [hM (k + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  have nn : 0 ≤ LAt m k φ z := LAt_nonneg hk hφ.nonneg hz
  obtain ⟨l₀, l₁, a, b, h, hv, ha, hb, hs⟩ := lemma7_all hφ hk hM hΛ hL hz
  -- the zero line, for the points `0` and `m`
  have zero : LAt m k φ z = 0 → ∃ l₀ l₁ a b, Mult m k φ l₀ l₁ a b ∧
      (k = 0 ∨ k + 1 = m → a = 0 ∧ b = 0) ∧ l₀ + l₁ * z = LAt m k φ z ∧ a ≤ M ∧ b ≤ M + Λ ∧
      |l₁| ≤ 2 * M + Λ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, l₀ + l₁ * t ≤ M := fun h0 => by
    refine ⟨0, 0, 0, 0, ⟨le_rfl, le_rfl, fun _ => rfl, fun _ => rfl, fun hk1 t ht => ?_,
      fun t ht => ?_, fun hk1 t ht => ?_⟩, fun _ => ⟨rfl, rfl⟩, by rw [h0]; ring, hM0,
      by linarith, by rw [abs_zero]; linarith, fun t _ => by linarith⟩
    · have hk2 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have := hφ.nonneg (k + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      linarith
    · have := hφ.nonneg (k + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      linarith
    · have hk2 : (k : ℝ) + 2 ≤ m := by exact_mod_cast hk1
      have := hφ.nonneg (k + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      linarith
  by_cases hend : k = 0 ∨ k + 1 = m
  swap
  · exact ⟨l₀, l₁, a, b, h, fun h1 => absurd h1 hend, hv, ha, hb, hs, height h⟩
  rcases hend with h0 | h0
  · -- `k = 0`: move `b (1 - t)` into the line
    subst h0
    rcases hz.1.eq_or_lt with hz0 | hz0
    · refine zero (le_antisymm ?_ nn)
      have := LAt_le_self hk hφ.nonneg hz
      rw [← hz0] at this ⊢
      rwa [Nat.cast_zero, add_zero, hφ.zero] at this
    have a0 : a = 0 := h.low rfl
    have h1m : 0 + 1 < m := by omega
    have h' : Mult m 0 φ (l₀ + b) (l₁ - b) 0 0 := by
      refine ⟨le_rfl, le_rfl, fun _ => rfl, fun _ => rfl, fun h => by omega, fun t ht => ?_,
        fun hk1 t ht => ?_⟩
      · have := h.Dz t ht; rw [a0] at this; linarith
      · have := h.Dp hk1 t ht; linarith
    have e1 := h'.le_LAt hk hz
    have e2 := mul_nonneg h.b_nonneg (sub_nonneg.2 hz.2)
    have e3 : l₀ + b + (l₁ - b) * z = LAt m 0 φ z := le_antisymm e1 (by linarith)
    have p0 := h'.Dz 0 ⟨le_rfl, zero_le_one⟩
    have p2 := h'.Dp h1m 2 ⟨by norm_num, le_rfl⟩
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have q2 := hM ((0 : ℕ) + 2) (by push_cast; exact ⟨by norm_num, by linarith⟩)
    rw [Nat.cast_zero, add_zero, hφ.zero] at p0
    have s0 : 0 ≤ l₁ - b := by
      by_contra hcon
      push Not at hcon
      linarith [mul_neg_of_neg_of_pos hcon hz0]
    have s1 : l₁ - b ≤ M := by
      have := mul_le_mul_of_nonneg_left hz.2 s0
      linarith
    exact ⟨_, _, 0, 0, h', fun _ => ⟨rfl, rfl⟩, e3, hM0, by linarith,
      abs_le.2 ⟨by linarith, by linarith⟩, height h'⟩
  · -- `k = m-1`: move `a t` into the line
    have hkm' : (k : ℝ) + 1 = m := by exact_mod_cast h0
    rcases hz.2.eq_or_lt with hz1 | hz1
    · refine zero (le_antisymm ?_ nn)
      have := LAt_le_self hk hφ.nonneg hz
      rw [hz1] at this ⊢
      rwa [hkm', hφ.top] at this
    have b0 : b = 0 := h.high h0
    have hk1 : 0 < k := by omega
    have h' : Mult m k φ l₀ (l₁ + a) 0 0 := by
      refine ⟨le_rfl, le_rfl, fun _ => rfl, fun _ => rfl, fun hk1 t ht => ?_, fun t ht => ?_,
        fun h => by omega⟩
      · have := h.Dm hk1 t ht; rw [b0] at this; linarith
      · have := h.Dz t ht; rw [b0] at this; linarith
    have e1 := h'.le_LAt hk hz
    have e2 := mul_nonneg h.a_nonneg hz.1
    have e3 : l₀ + (l₁ + a) * z = LAt m k φ z := le_antisymm e1 (by linarith)
    have p1 := h'.Dz 1 ⟨zero_le_one, le_rfl⟩
    have p2 := h'.Dm hk1 (-1) ⟨le_rfl, by norm_num⟩
    have hk2 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have q2 := hM (k + -1) ⟨by linarith, by linarith⟩
    rw [hkm', hφ.top] at p1
    have s0 : l₁ + a ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have := mul_pos hcon (sub_pos.2 hz1)
      linarith
    have s1 : -M ≤ l₁ + a := by
      have := mul_nonpos_of_nonpos_of_nonneg s0 hz.1
      linarith
    exact ⟨_, _, 0, 0, h', fun _ => ⟨rfl, rfl⟩, e3, hM0, by linarith,
      abs_le.2 ⟨by linarith, by linarith⟩, height h'⟩

/-! ### Without a Lipschitz condition the maximum need not be attained -/

/-- A member of `𝒦` for `m = 3` with a vertical tangent at `1`: it is `1 - √(1-x)` on `[0,1]`,
`x` on `[1,2]` and `2(3-x)` on `[2,3]`. -/
noncomputable def cusp (x : ℝ) : ℝ :=
  if x ≤ 1 then 1 - √(1 - x) else if x ≤ 2 then x else 2 * (3 - x)

theorem cusp_eq1 {x : ℝ} (h : x ≤ 1) : cusp x = 1 - √(1 - x) := by simp [cusp, h]

theorem cusp_eq2 {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : cusp x = x := by
  rcases h1.eq_or_lt with h | h
  · subst h; simp [cusp]
  · simp [cusp, not_le.2 h, h2]

theorem cusp_eq3 {x : ℝ} (h1 : 2 ≤ x) : cusp x = 2 * (3 - x) := by
  have : ¬ x ≤ 1 := by linarith
  rcases h1.eq_or_lt with h | h
  · subst h; norm_num [cusp]
  · simp [cusp, this, not_le.2 h]

theorem cusp_inK : InK 3 cusp := by
  have c0 : ∀ x ∈ Set.Icc ((0 : ℕ) : ℝ) ((0 : ℕ) + 1), cusp x = 1 - √(1 - x) := fun x hx =>
    cusp_eq1 (by simpa using hx.2)
  have c1 : ∀ x ∈ Set.Icc ((1 : ℕ) : ℝ) ((1 : ℕ) + 1), cusp x = x := fun x hx =>
    cusp_eq2 (by simpa using hx.1) (by have := hx.2; push_cast at this; linarith)
  have c2 : ∀ x ∈ Set.Icc ((2 : ℕ) : ℝ) ((2 : ℕ) + 1), cusp x = 2 * (3 - x) := fun x hx =>
    cusp_eq3 (by simpa using hx.1)
  refine ⟨continuousOn_units 3 fun k hk => ?_, fun x hx => ?_, ?_, ?_, fun k hk => ?_⟩
  · interval_cases k
    · exact ContinuousOn.congr (by fun_prop) c0
    · exact ContinuousOn.congr (by fun_prop) c1
    · exact ContinuousOn.congr (by fun_prop) c2
  · have h3 : x ≤ 3 := by simpa using hx.2
    rcases le_total x 1 with h | h
    · rw [cusp_eq1 h]
      have : √(1 - x) ≤ 1 := Real.sqrt_le_one.2 (by linarith [hx.1])
      linarith
    · rcases le_total x 2 with h' | h'
      · rw [cusp_eq2 h h']; linarith
      · rw [cusp_eq3 h']; linarith
  · rw [cusp_eq1 zero_le_one]; simp
  · rw [cusp_eq3 (by norm_num)]; norm_num
  · interval_cases k
    · refine ⟨convex_Icc _ _, fun x hx y hy p q hp hq hpq => ?_⟩
      have hxy := (convex_Icc ((0 : ℕ) : ℝ) ((0 : ℕ) + 1)) hx hy hp hq hpq
      rw [c0 x hx, c0 y hy, c0 _ hxy]
      simp only [smul_eq_mul]
      have hx1 : 0 ≤ 1 - x := by have := hx.2; push_cast at this; linarith
      have hy1 : 0 ≤ 1 - y := by have := hy.2; push_cast at this; linarith
      have ex := Real.sq_sqrt hx1
      have ey := Real.sq_sqrt hy1
      have key : p * √(1 - x) + q * √(1 - y) ≤ √(1 - (p * x + q * y)) := by
        refine Real.le_sqrt_of_sq_le ?_
        have h1 := mul_nonneg (mul_nonneg hp hq) (sq_nonneg (√(1 - x) - √(1 - y)))
        have h2 : (p * √(1 - x) + q * √(1 - y)) ^ 2 + p * q * (√(1 - x) - √(1 - y)) ^ 2
            = (p + q) * (p * √(1 - x) ^ 2 + q * √(1 - y) ^ 2) := by ring
        rw [hpq, ex, ey] at h2
        linarith
      linarith
    · refine ⟨convex_Icc _ _, fun x hx y hy p q hp hq hpq => ?_⟩
      have hxy := (convex_Icc ((1 : ℕ) : ℝ) ((1 : ℕ) + 1)) hx hy hp hq hpq
      rw [c1 x hx, c1 y hy, c1 _ hxy]
    · refine ⟨convex_Icc _ _, fun x hx y hy p q hp hq hpq => ?_⟩
      have hxy := (convex_Icc ((2 : ℕ) : ℝ) ((2 : ℕ) + 1)) hx hy hp hq hpq
      rw [c2 x hx, c2 y hy, c2 _ hxy]
      simp only [smul_eq_mul]
      refine le_of_eq ?_
      linear_combination (-6 : ℝ) * hpq

/-- `L cusp (2) = 1/2`, computed from the interval `I_1` (that is, `k = 1`, `z = 1`). -/
theorem L_cusp : LAt 3 1 cusp 1 = 1 / 2 := by
  have i1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have i0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  apply le_antisymm
  · let Q : LPlan 3 1 1 :=
      { A := 0, B := 1 / 2, C := 1 / 2, u := 0, s := 0, v := 1
        A_nonneg := le_rfl, B_nonneg := by norm_num, C_nonneg := by norm_num
        u_mem := i0, s_mem := i0, v_mem := i1
        sum := by norm_num, mean := by norm_num, P1 := by norm_num, P2 := by norm_num
        low := fun h => by omega, high := fun h => by omega }
    refine (LAt_le_cost (by norm_num) cusp_inK.nonneg Q).trans (le_of_eq ?_)
    simp only [LPlan.cost, Q, Nat.cast_one]
    rw [show (1 : ℝ) + 0 = 1 by norm_num, show (1 : ℝ) + 1 + 1 = 3 by norm_num,
      cusp_eq2 (x := 1) le_rfl (by norm_num), cusp_eq3 (x := 3) (by norm_num)]
    norm_num
  · have : Nonempty (LPlan 3 1 1) := ⟨LPlan.stay i1⟩
    refine le_ciInf fun Q => ?_
    obtain ⟨u0, u1⟩ := Q.u_mem
    obtain ⟨s0, s1⟩ := Q.s_mem
    obtain ⟨v0, v1⟩ := Q.v_mem
    have hAu : Q.A * Q.u = 0 := le_antisymm (by linarith [Q.P2]) (mul_nonneg Q.A_nonneg u0)
    have hA : Q.A * cusp ((1 : ℕ) - Q.u) = Q.A := by
      rcases mul_eq_zero.1 hAu with h | h
      · rw [h]; ring
      · rw [h, Nat.cast_one, sub_zero, cusp_eq2 le_rfl (by norm_num)]; ring
    have hB : cusp ((1 : ℕ) + Q.s) = 1 + Q.s := by
      rw [Nat.cast_one, cusp_eq2 (by linarith) (by linarith)]
    have hC : cusp ((1 : ℕ) + 1 + Q.v) = 2 * (1 - Q.v) := by
      rw [Nat.cast_one, cusp_eq3 (by linarith)]; ring
    have h1 := Q.sum
    have h2 := Q.mean
    have h3 := Q.P1
    have h4 := mul_le_mul_of_nonneg_left v1 Q.C_nonneg
    unfold LPlan.cost
    rw [hA, hB, hC]
    linarith

/-- **The first sentence of Lemma 7 fails without a Lipschitz condition.** For this `φ ∈ 𝒦`,
`m = 3`, `k = 1`, `z = 1`, no multipliers reach `L φ(k+z)`: the supremum is not a maximum. -/
theorem lemma7_needs_lipschitz :
    ∃ φ, InK 3 φ ∧ ¬ ∃ l₀ l₁ a b, Mult 3 1 φ l₀ l₁ a b ∧ l₀ + l₁ * 1 = LAt 3 1 φ 1 := by
  refine ⟨cusp, cusp_inK, ?_⟩
  rintro ⟨l₀, l₁, a, b, h, hv⟩
  rw [L_cusp] at hv
  have p0 := h.Dz 0 ⟨le_rfl, zero_le_one⟩
  have p2 := h.Dp (by norm_num) 2 ⟨by norm_num, le_rfl⟩
  rw [Nat.cast_one, add_zero, cusp_eq2 le_rfl (by norm_num)] at p0
  rw [Nat.cast_one, cusp_eq3 (by norm_num)] at p2
  -- so `l₀ + b = 1`, and the line in (D-) passes through the point with the vertical tangent
  have hb : l₀ + b = 1 := by linarith
  have key : ∀ e : ℝ, 0 < e → e ≤ 1 → 1 ≤ (l₁ + a) * e := by
    intro e he he1
    have h1 := h.Dm (by norm_num) (-(e ^ 2)) ⟨by nlinarith, by nlinarith⟩
    rw [Nat.cast_one, cusp_eq1 (by nlinarith), show 1 - (1 + -(e ^ 2)) = e ^ 2 by ring,
      Real.sqrt_sq he.le] at h1
    have h2 : e * 1 ≤ e * ((l₁ + a) * e) := by linarith
    exact le_of_mul_le_mul_left h2 he
  have k1 := key 1 one_pos le_rfl
  have hpos : 0 < l₁ + a := by linarith
  have k2 := key (1 / (2 * (l₁ + a))) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith)
  have k3 : (l₁ + a) * (1 / (2 * (l₁ + a))) = 1 / 2 := by field_simp
  linarith

end Insider
