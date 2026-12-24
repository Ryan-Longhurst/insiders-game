/-
Lemma 7: strong duality, and the bounds on the multipliers.

The proof of strong duality here is not the one in the paper. The paper uses Sion's minimax
theorem and a limit. Here a wrong average belief is charged for at a fixed price `N`; a short
mixing argument (`penalty`) shows that a large enough price is never worth paying; and then one
separating hyperplane for an open convex set gives the multipliers. Compactness is not needed.
-/
import Insider.Rates
import Mathlib.Analysis.LocallyConvex.Separation

open Finset

namespace Insider

variable {m k : ℕ} {z : ℝ} {φ : ℝ → ℝ}

theorem Adj.cost_nonneg (Q : Adj m k) (hk : k < m)
    (hφ : ∀ X ∈ Set.Icc (0 : ℝ) m, 0 ≤ φ X) : 0 ≤ Q.cost φ := by
  have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨u0, u1⟩ := Q.u_mem
  obtain ⟨s0, s1⟩ := Q.s_mem
  obtain ⟨v0, v1⟩ := Q.v_mem
  have e1 : 0 ≤ Q.A * φ (k - Q.u) := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [Q.low h]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      exact mul_nonneg Q.A_nonneg (hφ _ ⟨by linarith, by linarith⟩)
  have e2 : 0 ≤ Q.B * φ (k + Q.s) :=
    mul_nonneg Q.B_nonneg (hφ _ ⟨by linarith, by linarith⟩)
  have e3 : 0 ≤ Q.C * φ (k + 1 + Q.v) := by
    rcases Nat.lt_or_ge (k + 1) m with h | h
    · have : (k : ℝ) + 1 + 1 ≤ m := by exact_mod_cast h
      exact mul_nonneg Q.C_nonneg (hφ _ ⟨by linarith, by linarith⟩)
    · simp [Q.high (by omega)]
  unfold Adj.cost; linarith

/-- An adjacent plan with average `k + z` that satisfies (P1) if there is a bid `k-1` and (P2) if
there is a bid `k+1` is lossless. -/
theorem Adj.LAt_le (Q : Adj m k) (hk : k < m) (hφ : ∀ X ∈ Set.Icc (0 : ℝ) m, 0 ≤ φ X)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (h : Q.avg = z) (h1 : 0 < k → Q.C * (1 + Q.v) ≤ z)
    (h2 : k + 1 < m → Q.A * Q.u ≤ 1 - z) : LAt m k φ z ≤ Q.cost φ := by
  have h1' : Q.C * (1 + Q.v) ≤ z := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact (P1_P2_of_low (Q.low h0) Q.B_nonneg Q.s_mem.1 hz.2 h).1
    · exact h1 h0
  have h2' : Q.A * Q.u ≤ 1 - z := by
    rcases Nat.lt_or_ge (k + 1) m with h0 | h0
    · exact h2 h0
    · exact (P1_P2_of_high (Q.high (by omega)) Q.A_nonneg Q.B_nonneg Q.s_mem.2 hz.1 Q.sum h).2
  exact LAt_le_cost hk hφ (Q.toLPlan h h1' h2')

/-- A wrong average belief is never worth more than `M / z + M / (1 - z)` per unit. -/
theorem penalty (hφ : InK m φ) (hk : k < m) {M : ℝ} (hM : ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ M)
    (hz0 : 0 < z) (hz1 : z < 1) (Q : Adj m k) (h1 : 0 < k → Q.C * (1 + Q.v) ≤ z)
    (h2 : k + 1 < m → Q.A * Q.u ≤ 1 - z) :
    LAt m k φ z ≤ Q.cost φ + (M / z + M / (1 - z)) * |Q.avg - z| := by
  have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hc := Q.cost_nonneg hk hφ.nonneg
  have hM0 : 0 ≤ M := (hφ.nonneg 0 ⟨le_rfl, by linarith⟩).trans (hM 0 ⟨le_rfl, by linarith⟩)
  have n1 : 0 ≤ M / z := div_nonneg hM0 hz0.le
  have n2 : 0 ≤ M / (1 - z) := div_nonneg hM0 (by linarith)
  -- mix with "bid `k`, move to `k + e`", where `e = 0` or `e = 1`
  have main : ∀ (θ e N : ℝ) (he : e ∈ Set.Icc (0 : ℝ) 1), 0 ≤ θ → θ ≤ 1 →
      (1 - θ) * Q.avg + θ * e = z → θ * M ≤ N → LAt m k φ z ≤ Q.cost φ + N := by
    intro θ e N he h0 h3 hav hN
    obtain ⟨R, r1, r2, r3, r4⟩ := Adj.mix hφ hk (sub_nonneg.2 h3) h0 (by ring) Q
      (Adj.mid m k e he)
    have a1 : (Adj.mid m k e he).avg = e := by simp [Adj.mid, Adj.avg]
    have a2 : (Adj.mid m k e he).cost φ = φ (k + e) := by simp [Adj.mid, Adj.cost]
    have a3 : (Adj.mid m k e he).A = 0 := rfl
    have a4 : (Adj.mid m k e he).C = 0 := rfl
    rw [a3, zero_mul, mul_zero, add_zero] at r1
    rw [a4, zero_mul, mul_zero, add_zero] at r2
    rw [a1] at r3
    rw [a2] at r4
    have b1 : 0 ≤ Q.C * (1 + Q.v) := mul_nonneg Q.C_nonneg (by linarith [Q.v_mem.1])
    have b2 : 0 ≤ Q.A * Q.u := mul_nonneg Q.A_nonneg Q.u_mem.1
    have key := R.LAt_le hk hφ.nonneg ⟨hz0.le, hz1.le⟩ (r3.trans hav)
      (fun h => by rw [r2]; nlinarith [h1 h, mul_nonneg h0 b1])
      (fun h => by rw [r1]; nlinarith [h2 h, mul_nonneg h0 b2])
    have b3 : θ * φ (k + e) ≤ θ * M :=
      mul_le_mul_of_nonneg_left (hM _ ⟨by linarith [he.1], by linarith [he.2]⟩) h0
    have b4 := mul_nonneg h0 hc
    linarith
  rcases le_total Q.avg z with h | h
  · have hd : 0 < 1 - Q.avg := by linarith
    rw [abs_of_nonpos (by linarith)]
    refine main ((z - Q.avg) / (1 - Q.avg)) 1 _ (by simp) (div_nonneg (by linarith) hd.le)
      ((div_le_one hd).2 (by linarith)) (by field_simp; ring) ?_
    have c1 : (z - Q.avg) / (1 - Q.avg) ≤ (z - Q.avg) / (1 - z) :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    calc (z - Q.avg) / (1 - Q.avg) * M ≤ (z - Q.avg) / (1 - z) * M :=
          mul_le_mul_of_nonneg_right c1 hM0
      _ = M / (1 - z) * (z - Q.avg) := by ring
      _ ≤ _ := by nlinarith [mul_nonneg n1 (sub_nonneg.2 h)]
  · have hd : 0 < Q.avg := by linarith
    rw [abs_of_nonneg (by linarith)]
    refine main ((Q.avg - z) / Q.avg) 0 _ (by simp) (div_nonneg (by linarith) hd.le)
      ((div_le_one hd).2 (by linarith)) (by field_simp; ring) ?_
    have c1 : (Q.avg - z) / Q.avg ≤ (Q.avg - z) / z :=
      div_le_div_of_nonneg_left (by linarith) hz0 h
    calc (Q.avg - z) / Q.avg * M ≤ (Q.avg - z) / z * M :=
          mul_le_mul_of_nonneg_right c1 hM0
      _ = M / z * (Q.avg - z) := by ring
      _ ≤ _ := by nlinarith [mul_nonneg n2 (sub_nonneg.2 h)]

/-- The open convex set that is separated from a point: error of the average, amounts by which
(P1) and (P2) may fail, and cost including the penalty `N |error|`. -/
def Sep (m k : ℕ) (φ : ℝ → ℝ) (z N : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {t | ∃ Q : Adj m k, (0 < k → Q.C * (1 + Q.v) - z < t.2.1) ∧
    (k + 1 < m → Q.A * Q.u - (1 - z) < t.2.2.1) ∧
    Q.cost φ + N * |t.1 - (Q.avg - z)| < t.2.2.2}

theorem Sep_open (N : ℝ) : IsOpen (Sep m k φ z N) := by
  have : Sep m k φ z N = ⋃ Q : Adj m k,
      ({t : ℝ × ℝ × ℝ × ℝ | 0 < k → Q.C * (1 + Q.v) - z < t.2.1} ∩
       ({t : ℝ × ℝ × ℝ × ℝ | k + 1 < m → Q.A * Q.u - (1 - z) < t.2.2.1} ∩
        {t : ℝ × ℝ × ℝ × ℝ | Q.cost φ + N * |t.1 - (Q.avg - z)| < t.2.2.2})) := by
    ext t; simp [Sep]
  rw [this]
  refine isOpen_iUnion fun Q => IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
  · by_cases h : 0 < k
    · simp only [h, true_imp_iff]; exact isOpen_lt (by fun_prop) (by fun_prop)
    · simp [h]
  · by_cases h : k + 1 < m
    · simp only [h, true_imp_iff]; exact isOpen_lt (by fun_prop) (by fun_prop)
    · simp [h]
  · exact isOpen_lt (by fun_prop) (by fun_prop)

theorem Sep_convex (hφ : InK m φ) (hk : k < m) {N : ℝ} (hN : 0 ≤ N) :
    Convex ℝ (Sep m k φ z N) := by
  rintro t ⟨Q₁, a1, a2, a3⟩ t' ⟨Q₂, b1, b2, b3⟩ p q hp hq hpq
  obtain ⟨Q, r1, r2, r3, r4⟩ := Adj.mix hφ hk hp hq hpq Q₁ Q₂
  -- strict inequalities survive averaging
  have avg_lt : ∀ {x y x' y' : ℝ}, x < y → x' < y' → p * x + q * x' < p * y + q * y' := by
    intro x y x' y' h h'
    rcases hp.eq_or_lt with h0 | h0
    · obtain rfl : q = 1 := by linarith
      rw [← h0]; linarith
    · have := mul_lt_mul_of_pos_left h h0
      have := mul_le_mul_of_nonneg_left h'.le hq
      linarith
  refine ⟨Q, fun h => ?_, fun h => ?_, ?_⟩
  · have := avg_lt (a1 h) (b1 h)
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    rw [r2]; linear_combination this + z * hpq
  · have := avg_lt (a2 h) (b2 h)
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    rw [r1]; linear_combination this + (1 - z) * hpq
  · have h1 := avg_lt a3 b3
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    have h2 : |p * t.1 + q * t'.1 - (Q.avg - z)|
        ≤ p * |t.1 - (Q₁.avg - z)| + q * |t'.1 - (Q₂.avg - z)| := by
      have e : p * t.1 + q * t'.1 - (Q.avg - z)
          = p * (t.1 - (Q₁.avg - z)) + q * (t'.1 - (Q₂.avg - z)) := by
        rw [r3]; linear_combination (-z) * hpq
      rw [e]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
    have h3 := mul_le_mul_of_nonneg_left h2 hN
    linarith

/-- **Lemma 7, strong duality** at an interior point of `I_k`, up to an arbitrarily small loss:
every number below `L φ (k + z)` is reached by some multipliers. -/
theorem strong_duality (hφ : InK m φ) (hk : k < m) {M : ℝ}
    (hM : ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ M) (hz0 : 0 < z) (hz1 : z < 1) {c : ℝ}
    (hc : c ≤ LAt m k φ z) : ∃ l₀ l₁ a b, Mult m k φ l₀ l₁ a b ∧ l₀ + l₁ * z = c := by
  have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hM0 : 0 ≤ M := (hφ.nonneg 0 ⟨le_rfl, by linarith⟩).trans (hM 0 ⟨le_rfl, by linarith⟩)
  set N := M / z + M / (1 - z) with hN
  have hN0 : 0 ≤ N := add_nonneg (div_nonneg hM0 hz0.le) (div_nonneg hM0 (by linarith))
  have hnot : ((0, 0, 0, c) : ℝ × ℝ × ℝ × ℝ) ∉ Sep m k φ z N := by
    rintro ⟨Q, a1, a2, a3⟩
    simp only at a1 a2 a3
    have := penalty hφ hk hM hz0 hz1 Q (fun h => by linarith [a1 h]) (fun h => by linarith [a2 h])
    rw [zero_sub, abs_neg] at a3
    linarith
  obtain ⟨F, hF⟩ := geometric_hahn_banach_point_open (Sep_convex (z := z) hφ hk hN0)
    (Sep_open N) hnot
  -- coordinates of the functional
  set μ := F (1, 0, 0, 0) with hμ
  set a := F (0, 1, 0, 0) with ha
  set b := F (0, 0, 1, 0) with hb
  set ν := F (0, 0, 0, 1) with hν
  have hFv : ∀ t₁ t₂ t₃ t₄ : ℝ, F (t₁, t₂, t₃, t₄) = t₁ * μ + t₂ * a + t₃ * b + t₄ * ν := by
    intro t₁ t₂ t₃ t₄
    have : ((t₁, t₂, t₃, t₄) : ℝ × ℝ × ℝ × ℝ) = t₁ • (1, 0, 0, 0) + t₂ • (0, 1, 0, 0)
        + t₃ • (0, 0, 1, 0) + t₄ • (0, 0, 0, 1) := by simp
    rw [this]; simp only [map_add, map_smul, smul_eq_mul]; rfl
  have key : ∀ (Q : Adj m k) (t₁ t₂ t₃ t₄ : ℝ), (0 < k → Q.C * (1 + Q.v) - z < t₂) →
      (k + 1 < m → Q.A * Q.u - (1 - z) < t₃) → Q.cost φ + N * |t₁ - (Q.avg - z)| < t₄ →
      c * ν < t₁ * μ + t₂ * a + t₃ * b + t₄ * ν := by
    intro Q t₁ t₂ t₃ t₄ h1 h2 h3
    have := hF (t₁, t₂, t₃, t₄) ⟨Q, h1, h2, h3⟩
    rw [hFv, hFv] at this
    linarith
  -- a number `x` with `d < e + x * t` for all `t ≥ 0` is non-negative, etc.
  have ray : ∀ {d e x : ℝ}, (∀ t, 0 ≤ t → d < e + t * x) → 0 ≤ x := by
    intro d e x h
    by_contra hx
    push Not at hx
    have h1 := h ((|d - e|) / (-x)) (div_nonneg (abs_nonneg _) (by linarith))
    have h2 : |d - e| / (-x) * x = -|d - e| := by
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hx.ne]
    rw [h2] at h1
    linarith [neg_abs_le (d - e)]
  let S := Adj.mid m k z ⟨hz0.le, hz1.le⟩
  have S1 : S.C * (1 + S.v) = 0 := by simp [S, Adj.mid]
  have S2 : S.A * S.u = 0 := by simp [S, Adj.mid]
  have S3 : S.avg = z := by simp [S, Adj.mid, Adj.avg]
  have ha0 : 0 ≤ a := ray (d := c * ν) (e := (S.cost φ + 1) * ν) fun t ht => by
    have := key S 0 t 0 (S.cost φ + 1) (fun _ => by rw [S1]; linarith)
      (fun _ => by rw [S2]; linarith) (by rw [S3]; simp)
    linarith
  have hb0 : 0 ≤ b := ray (d := c * ν) (e := (S.cost φ + 1) * ν) fun t ht => by
    have := key S 0 0 t (S.cost φ + 1) (fun _ => by rw [S1]; linarith)
      (fun _ => by rw [S2]; linarith) (by rw [S3]; simp)
    linarith
  have hν0 : 0 ≤ ν := ray (d := c * ν) (e := (S.cost φ + 1) * ν) fun t ht => by
    have := key S 0 0 0 (S.cost φ + 1 + t) (fun _ => by rw [S1]; linarith)
      (fun _ => by rw [S2]; linarith) (by rw [S3]; simp; linarith)
    linarith
  -- weights on missing bids vanish
  have hak : k = 0 → a = 0 := fun h0 => by
    have : 0 ≤ -a := ray (d := c * ν) (e := (S.cost φ + 1) * ν) fun t ht => by
      have := key S 0 (-t) 0 (S.cost φ + 1) (fun h => by omega)
        (fun _ => by rw [S2]; linarith) (by rw [S3]; simp)
      linarith
    linarith
  have hbk : k + 1 = m → b = 0 := fun h0 => by
    have : 0 ≤ -b := ray (d := c * ν) (e := (S.cost φ + 1) * ν) fun t ht => by
      have := key S 0 0 (-t) (S.cost φ + 1) (fun _ => by rw [S1]; linarith)
        (fun h => by omega) (by rw [S3]; simp)
      linarith
    linarith
  -- the cost really counts
  have hνpos : 0 < ν := by
    rcases hν0.eq_or_lt with h | h
    · exfalso
      have := key S 0 (-z / 2) (-(1 - z) / 2) (S.cost φ + 1) (fun _ => by rw [S1]; linarith)
        (fun _ => by rw [S2]; linarith) (by rw [S3]; simp)
      rw [← h] at this
      nlinarith [mul_nonneg ha0 hz0.le, mul_nonneg hb0 (by linarith : (0 : ℝ) ≤ 1 - z)]
    · exact h
  -- close the strict inequalities, and divide by `ν`
  have key2 : ∀ Q : Adj m k, c ≤ Q.cost φ + μ / ν * (Q.avg - z)
      + a / ν * (Q.C * (1 + Q.v) - z) + b / ν * (Q.A * Q.u - (1 - z)) := by
    intro Q
    have h1 : ∀ δ : ℝ, 0 < δ → c * ν ≤ ((Q.avg - z) * μ + (Q.C * (1 + Q.v) - z) * a
        + (Q.A * Q.u - (1 - z)) * b + Q.cost φ * ν) + δ * (a + b + ν) := by
      intro δ hδ
      have := key Q (Q.avg - z) (Q.C * (1 + Q.v) - z + δ) (Q.A * Q.u - (1 - z) + δ)
        (Q.cost φ + δ) (fun _ => by linarith) (fun _ => by linarith) (by simp [hδ])
      linarith
    have h2 : c * ν ≤ (Q.avg - z) * μ + (Q.C * (1 + Q.v) - z) * a
        + (Q.A * Q.u - (1 - z)) * b + Q.cost φ * ν := by
      have hs : 0 < a + b + ν := by linarith
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      have := h1 (δ / (a + b + ν)) (div_pos hδ hs)
      rwa [div_mul_cancel₀ _ hs.ne'] at this
    have h3 : c ≤ ((Q.avg - z) * μ + (Q.C * (1 + Q.v) - z) * a
        + (Q.A * Q.u - (1 - z)) * b + Q.cost φ * ν) / ν := (le_div_iff₀ hνpos).2 h2
    refine h3.trans (le_of_eq ?_)
    field_simp
    ring
  -- read off the multipliers: `λ(t) = c + (z - t)(μ + a - b)/ν`
  refine ⟨c + z * (μ / ν + a / ν - b / ν), -(μ / ν + a / ν - b / ν), a / ν, b / ν,
    ⟨div_nonneg ha0 hν0, div_nonneg hb0 hν0, fun h => by rw [hak h, zero_div],
      fun h => by rw [hbk h, zero_div], fun h t ht => ?_, fun t ht => ?_, fun h t ht => ?_⟩, by ring⟩
  · have := key2 (Adj.down m k h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    simp only [Adj.down, Adj.cost, Adj.avg] at this
    rw [sub_neg_eq_add] at this
    linarith
  · have := key2 (Adj.mid m k t ht)
    simp only [Adj.mid, Adj.cost, Adj.avg] at this
    linarith
  · have := key2 (Adj.up m k h (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    simp only [Adj.up, Adj.cost, Adj.avg] at this
    rw [add_assoc (k : ℝ) 1 (t - 1), add_sub_cancel] at this
    linarith

/-- **Lemma 7, bounds on the multipliers.** The multipliers can be cut down to `a ≤ M`,
`b ≤ M + Λ` in one step each (the paper halves the excess repeatedly), without lowering `λ(z)`.
Then the slope is at most `2M + Λ`. -/
theorem Mult.bounded {l₀ l₁ a b M Λ : ℝ} (h : Mult m k φ l₀ l₁ a b) (hφ : InK m φ) (hk : k < m)
    (hM : ∀ X ∈ Set.Icc (0 : ℝ) m, φ X ≤ M) (hΛ : 0 ≤ Λ) (hL : LipOn m Λ φ) (hz0 : 0 < z)
    (hz1 : z < 1) (h0 : 0 ≤ l₀ + l₁ * z) :
    ∃ l₀' l₁' a' b', Mult m k φ l₀' l₁' a' b' ∧ l₀ + l₁ * z ≤ l₀' + l₁' * z ∧
      a' + b' ≤ 2 * M + Λ ∧ |l₁'| ≤ 2 * M + Λ ∧ l₀' + l₁' ≤ M ∧ a' ≤ M ∧ b' ≤ M + Λ := by
  have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hM0 : 0 ≤ M := (hφ.nonneg 0 ⟨le_rfl, by linarith⟩).trans (hM 0 ⟨le_rfl, by linarith⟩)
  -- Step 1: reduce `a`
  obtain ⟨l₀, l₁, a, h, h0, hle, haM⟩ : ∃ l₀' l₁' a', Mult m k φ l₀' l₁' a' b ∧
      0 ≤ l₀' + l₁' * z ∧ l₀ + l₁ * z ≤ l₀' + l₁' * z ∧ a' ≤ M := by
    rcases le_or_gt a M with haM | haM
    · exact ⟨l₀, l₁, a, h, h0, le_rfl, haM⟩
    · have d1 : l₀ + l₁ ≤ M - a := by
        have := h.Dz 1 ⟨zero_le_one, le_rfl⟩
        have := hM (k + 1) ⟨by linarith, hk'⟩
        linarith
      have d2 : l₁ ≤ -(a - M) := by
        by_contra hcon
        push Not at hcon
        nlinarith
      refine ⟨l₀, l₁ + (a - M), M, ⟨hM0, h.b_nonneg, fun hk => ?_, h.high, fun hk t ht => ?_,
        fun t ht => ?_, fun hk t ht => ?_⟩, by nlinarith, by nlinarith, le_rfl⟩
      · have := h.low hk; linarith
      · have := h.Dm hk t ht; linarith
      · have := h.Dz t ht; linarith
      · have hk2 : (k : ℝ) + 2 ≤ m := by exact_mod_cast hk
        have e1 := hφ.nonneg (k + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have e2 := mul_nonneg h.b_nonneg (sub_nonneg.2 ht.1)
        have e3 := mul_le_mul_of_nonneg_right d2 (sub_nonneg.2 ht.1)
        nlinarith
  -- Step 2: reduce `b`
  obtain ⟨l₀, l₁, b, h, h0, hle', hbM⟩ : ∃ l₀' l₁' b', Mult m k φ l₀' l₁' a b' ∧
      0 ≤ l₀' + l₁' * z ∧ l₀ + l₁ * z ≤ l₀' + l₁' * z ∧ b' ≤ M + Λ := by
    rcases le_or_gt b (M + Λ) with hbM | hbM
    · exact ⟨l₀, l₁, b, h, h0, le_rfl, hbM⟩
    · have hφk := hM k ⟨hk0, by linarith⟩
      have d1 : l₀ + b ≤ φ k := by
        have := h.Dz 0 ⟨le_rfl, zero_le_one⟩
        simp only [mul_zero, add_zero, sub_zero, mul_one] at this
        exact this
      have d2 : b - M ≤ l₁ := by
        by_contra hcon
        push Not at hcon
        nlinarith
      refine ⟨l₀ + (b - (M + Λ)), l₁ - (b - (M + Λ)), M + Λ, ⟨h.a_nonneg, by linarith, h.low,
        fun hk => ?_, fun hk t ht => ?_, fun t ht => ?_, fun hk t ht => ?_⟩, by nlinarith,
        by nlinarith, le_rfl⟩
      · have := h.high hk; linarith
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have e1 := (abs_le.1 (hL k ⟨hk0, by linarith⟩ (k + t)
          ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2
        rw [show (k : ℝ) - (k + t) = -t by ring, abs_of_nonneg (by linarith [ht.2])] at e1
        have e2 := mul_le_mul_of_nonpos_right d2 ht.2
        have e3 := mul_nonneg h.a_nonneg (neg_nonneg.2 ht.2)
        nlinarith
      · have := h.Dz t ht; linarith
      · have := h.Dp hk t ht; linarith
  -- Step 3: the slope
  have d0 : l₀ + b ≤ φ k := by
    have := h.Dz 0 ⟨le_rfl, zero_le_one⟩
    simp only [mul_zero, add_zero, sub_zero, mul_one] at this
    exact this
  have d1 : l₀ + l₁ + a ≤ φ (k + 1) := by
    have := h.Dz 1 ⟨zero_le_one, le_rfl⟩; linarith
  have f0 := hM k ⟨hk0, by linarith⟩
  have f1 := hM (k + 1) ⟨by linarith, hk'⟩
  have ha0 := h.a_nonneg
  have hb0 := h.b_nonneg
  refine ⟨l₀, l₁, a, b, h, hle.trans hle', by linarith, abs_le.2 ⟨?_, ?_⟩, by linarith, haM, hbM⟩
  · by_contra hcon
    push Not at hcon
    have hl0 : 0 ≤ l₀ := by nlinarith
    rcases Nat.eq_zero_or_pos k with hk1 | hk1
    · have : φ k = 0 := by rw [hk1]; simpa using hφ.zero
      nlinarith
    · have hk2 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have := h.Dm hk1 (-1) ⟨le_rfl, by norm_num⟩
      have := hM (k + -1) ⟨by linarith, by linarith⟩
      linarith
  · by_contra hcon
    push Not at hcon
    have hl1 : 0 ≤ l₀ + l₁ := by nlinarith
    rcases Nat.lt_or_ge (k + 1) m with hk1 | hk1
    · have hk2 : (k : ℝ) + 2 ≤ m := by exact_mod_cast hk1
      have := h.Dp hk1 2 ⟨by norm_num, le_rfl⟩
      have := hM (k + 2) ⟨by linarith, by linarith⟩
      linarith
    · have : φ (k + 1) = 0 := by
        have h2 : ((k : ℝ) + 1) = m := by exact_mod_cast (by omega : k + 1 = m)
        rw [h2]; exact hφ.top
      nlinarith

end Insider
