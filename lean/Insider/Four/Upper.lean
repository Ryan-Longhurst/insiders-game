/-
Theorem 17, the insider's side: explicit lossless plans at the corners of `φ` give `L φ ≤ r φ`,
and so `W - V_n ≤ 2.06 r^n φ`.
-/
import Insider.Four.Phi
import Insider.ThreeBids

namespace Insider.Four

/-- `λ = r φ` at both ends of every piece. -/
theorem ends : ∀ p < 9, pc0 p + pc1 p * nX p = r * nF p ∧
    pc0 p + pc1 p * nX (p + 1) = r * nF (p + 1) := by
  intro p hp
  interval_cases p
  · exact ⟨by simp only [pc0, pc1, nX, nF]; ring, end01⟩
  · exact ⟨end10, end11⟩
  · exact ⟨end20, end21⟩
  · exact ⟨end30, end31⟩
  · exact ⟨end40, end41⟩
  · exact ⟨end50, end51⟩
  · exact ⟨end60, end61⟩
  · exact ⟨end70, end71⟩
  · exact ⟨end80, by simp only [pc0, pc1, nX, nF, Nat.reduceAdd]; linear_combination -2 * e_h2⟩

/-- `λ = r φ` on every piece. -/
theorem line_eq {p : ℕ} (hp : p < 9) {x : ℝ} (h0 : nX p ≤ x) (h1 : x ≤ nX (p + 1)) :
    pc0 p + pc1 p * x = r * phi4 x := by
  obtain ⟨t, -, -, ex, e⟩ := seg_mix (nF p) (nF (p + 1)) (step_nX p (by omega)) h0 h1
  obtain ⟨e0, e1⟩ := ends p hp
  rw [phi4_seg hp h0 h1, e, ex]
  linear_combination (1 - t) * e0 + t * e1

/-- A lossless plan, written with beliefs measured from `0`. -/
theorem mkPlan {k : ℕ} (κ : ℝ) (hκ : (k : ℝ) = κ) {x wa wb wc xa xb xc y : ℝ} (ha : 0 ≤ wa)
    (hb : 0 ≤ wb) (hc : 0 ≤ wc) (a0 : κ - 1 ≤ xa) (a1 : xa ≤ κ) (b0 : κ ≤ xb) (b1 : xb ≤ κ + 1)
    (c0 : κ + 1 ≤ xc) (c1 : xc ≤ κ + 2) (sum : wa + wb + wc = 1)
    (mean : wa * xa + wb * xb + wc * xc = x) (P1 : wc * (xc - κ) ≤ x - κ)
    (P2 : wa * (κ - xa) ≤ κ + 1 - x) (low : k = 0 → wa = 0) (high : k + 1 = 4 → wc = 0)
    (cost : wa * phi4 xa + wb * phi4 xb + wc * phi4 xc = y) :
    ∃ Q : LPlan 4 k (x - (k : ℝ)), Q.cost phi4 = y ∧ Q.A = wa ∧ Q.B = wb ∧ Q.C = wc := by
  subst hκ
  refine ⟨{ A := wa, B := wb, C := wc, u := k - xa, s := xb - k, v := xc - (k + 1)
            A_nonneg := ha, B_nonneg := hb, C_nonneg := hc
            u_mem := ⟨by linarith, by linarith⟩, s_mem := ⟨by linarith, by linarith⟩
            v_mem := ⟨by linarith, by linarith⟩, sum := sum
            mean := by linear_combination mean - (k : ℝ) * sum
            P1 := by linarith, P2 := by linarith, low := low, high := high }, ?_, rfl, rfl, rfl⟩
  rw [← cost]
  show wa * phi4 (k - (k - xa)) + wb * phi4 (k + (xb - k)) + wc * phi4 (k + 1 + (xc - (k + 1))) = _
  rw [sub_sub_cancel, add_sub_cancel, add_sub_cancel]

/-- "There is a lossless plan of `I_k` at `x` that costs `y`." -/
def HasPlan (k : ℕ) (x y : ℝ) : Prop := ∃ Q : LPlan 4 k (x - (k : ℝ)), Q.cost phi4 = y

section plans


theorem plan0 : HasPlan 0 0 (r * 0) := by
  obtain ⟨v0, v1, -⟩ := phi4_values
  obtain ⟨Q, h, -⟩ := mkPlan (k := 0) 0 Nat.cast_zero (x := 0) (wa := 0) (wb := 1) (wc := 0)
    (xa := 0) (xb := 0) (xc := 1) (y := r * 0) le_rfl zero_le_one le_rfl (by norm_num) le_rfl le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => rfl) (fun _ => rfl) (by rw [v0, v1]; ring)
  exact ⟨Q, h⟩

/-- `1 → {0, A}`, seen from `[0,1]`. -/
theorem plan1 : HasPlan 0 1 (r * f1) := by
  obtain ⟨v0, v1, vA, -⟩ := phi4_values
  have hA := pA_bd; have hi := ia_bd
  obtain ⟨Q, h, -⟩ := mkPlan (k := 0) 0 Nat.cast_zero (x := 1) (wa := 0) (wb := 1 - ia) (wc := ia)
    (xa := 0) (xb := 0) (xc := pA) (y := r * f1) le_rfl (by linarith [hi.2]) (by linarith [hi.1])
    (by norm_num) le_rfl le_rfl (by norm_num) (by linarith [hA.1]) (by linarith [hA.2]) (by ring)
    (by linear_combination e_ia) (by linarith [e_ia]) (by norm_num) (fun _ => rfl)
    (fun h => by omega) (by rw [v0, vA]; linear_combination -cost1)
  exact ⟨Q, h⟩

/-- `1 → {0, A}`, seen from `[1,2]`. -/
theorem plan1' : ∃ Q : LPlan 4 1 (1 - ((1 : ℕ) : ℝ)), Q.cost phi4 = r * f1 ∧ Q.A = 1 - ia ∧
    Q.B = ia ∧ Q.C = 0 := by
  obtain ⟨v0, v1, vA, vB, v2, -⟩ := phi4_values
  have hA := pA_bd; have hi := ia_bd
  exact mkPlan (k := 1) 1 Nat.cast_one (x := 1) (wa := 1 - ia) (wb := ia) (wc := 0)
    (xa := 0) (xb := pA) (xc := 2) (y := r * f1) (by linarith [hi.2]) (by linarith [hi.1]) le_rfl
    (by norm_num) (by norm_num) (by linarith [hA.1]) (by linarith [hA.2]) (by norm_num) (by norm_num)
    (by ring) (by linear_combination e_ia) (by norm_num) (by linarith [hi.1]) (fun h => by omega)
    (fun h => by omega) (by rw [v0, vA]; linear_combination -cost1)

/-- `A → {0, A, D}`. -/
theorem planA : ∃ Q : LPlan 4 1 (pA - ((1 : ℕ) : ℝ)), Q.cost phi4 = r * 1 ∧ Q.A = 2 - pA ∧
    Q.B = aA ∧ Q.C = aD := by
  obtain ⟨v0, v1, vA, vB, v2, vC, vD, -⟩ := phi4_values
  have hA := pA_bd; have hD := pD_bd; have h1 := aA_bd; have h2 := aD_bd
  exact mkPlan (k := 1) 1 Nat.cast_one (x := pA) (wa := 2 - pA) (wb := aA) (wc := aD)
    (xa := 0) (xb := pA) (xc := pD) (y := r * 1) (by linarith [hA.2]) (by linarith [h1.1])
    (by linarith [h2.1]) (by norm_num) (by norm_num) (by linarith [hA.1]) (by linarith [hA.2])
    (by linarith [hD.1]) (by linarith [hD.2]) (by linear_combination e_aA)
    (by linear_combination meanA) (by linarith [e_aD]) (by linarith) (fun h => by omega)
    (fun h => by omega) (by rw [v0, vA, vD]; linear_combination costA)

/-- `B → {0, A, C}`. -/
theorem planB : ∃ Q : LPlan 4 1 (pB - ((1 : ℕ) : ℝ)), Q.cost phi4 = r * fB ∧ Q.A = 2 - pB ∧
    Q.B = bA ∧ Q.C = bC := by
  obtain ⟨v0, v1, vA, vB, v2, vC, -⟩ := phi4_values
  have hA := pA_bd; have hB := pB_bd; have hC := pC_bd; have h1 := bA_bd; have h2 := bC_bd
  exact mkPlan (k := 1) 1 Nat.cast_one (x := pB) (wa := 2 - pB) (wb := bA) (wc := bC)
    (xa := 0) (xb := pA) (xc := pC) (y := r * fB) (by linarith [hB.2]) (by linarith [h1.1])
    (by linarith [h2.1]) (by norm_num) (by norm_num) (by linarith [hA.1]) (by linarith [hA.2])
    (by linarith [hC.1]) (by linarith [hC.2]) (by linear_combination e_bA)
    (by linear_combination meanB)
    (le_of_eq (by linear_combination e_bC + bC * e_pC)) (by linarith) (fun h => by omega)
    (fun h => by omega) (by rw [v0, vA, vC]; linear_combination costB)

/-- `2 → {1, C}`, seen from `[1,2]`. -/
theorem plan2 : HasPlan 1 2 (r * f2) := by
  obtain ⟨v0, v1, vA, vB, v2, vC, -⟩ := phi4_values
  have hC := pC_bd; have hw' := w_bd
  obtain ⟨Q, h, -⟩ := mkPlan (k := 1) 1 Nat.cast_one (x := 2) (wa := 0) (wb := 1 - w / 3)
    (wc := w / 3) (xa := 1) (xb := 1) (xc := pC) (y := r * f2) le_rfl (by linarith [hw'.2])
    (by linarith [hw'.1]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [hC.1]) (by linarith [hC.2]) (by ring) (by linear_combination mean2)
    (le_of_eq (by linear_combination w / 3 * e_pC + 1 / 3 * hw)) (by norm_num) (fun h => by omega)
    (fun h => by omega) (by rw [v1, vC]; linear_combination cost2)
  exact ⟨Q, h⟩

/-- `2 → {1, C}`, seen from `[2,3]`. -/
theorem plan2' : HasPlan 2 2 (r * f2) := by
  obtain ⟨v0, v1, vA, vB, v2, vC, vD, vE, v3, v4⟩ := phi4_values
  have hC := pC_bd; have hw' := w_bd
  obtain ⟨Q, h, -⟩ := mkPlan (k := 2) 2 Nat.cast_ofNat (x := 2) (wa := 1 - w / 3) (wb := w / 3)
    (wc := 0) (xa := 1) (xb := pC) (xc := 3) (y := r * f2) (by linarith [hw'.2])
    (by linarith [hw'.1]) le_rfl (by norm_num) (by norm_num) (by linarith [hC.1])
    (by linarith [hC.2]) (by norm_num) (by norm_num) (by ring) (by linear_combination mean2)
    (by norm_num) (by linarith [hw'.1]) (fun h => by omega) (fun h => by omega)
    (by rw [v1, vC]; linear_combination cost2)
  exact ⟨Q, h⟩

/-- `C → {1, C, 4}`. -/
theorem planC : ∃ Q : LPlan 4 2 (pC - ((2 : ℕ) : ℝ)), Q.cost phi4 = r * fC ∧ Q.A = 2 - w ∧
    Q.B = (w - 1) / 2 ∧ Q.C = (w - 1) / 2 := by
  obtain ⟨v0, v1, vA, vB, v2, vC, vD, vE, v3, v4⟩ := phi4_values
  have hC := pC_bd; have hw' := w_bd
  exact mkPlan (k := 2) 2 Nat.cast_ofNat (x := pC) (wa := 2 - w) (wb := (w - 1) / 2)
    (wc := (w - 1) / 2) (xa := 1) (xb := pC) (xc := 4) (y := r * fC) (by linarith [hw'.2])
    (by linarith [hw'.1]) (by linarith [hw'.1]) (by norm_num) (by norm_num) (by linarith [hC.1])
    (by linarith [hC.2]) (by norm_num) (by norm_num) (by ring) (by linear_combination meanC)
    (by linarith [e_pC]) (by linarith [e_pC]) (fun h => by omega) (fun h => by omega)
    (by rw [v1, vC, v4]; linear_combination costC)

/-- `D → {A, C, 4}`. -/
theorem planD : ∃ Q : LPlan 4 2 (pD - ((2 : ℕ) : ℝ)), Q.cost phi4 = r * fD ∧ Q.A = dA ∧
    Q.B = dC ∧ Q.C = d4 := by
  obtain ⟨v0, v1, vA, vB, v2, vC, vD, vE, v3, v4⟩ := phi4_values
  have hA := pA_bd; have hC := pC_bd; have hD := pD_bd
  have h1 := dA_bd; have h2 := dC_bd; have h3 := d4_bd
  exact mkPlan (k := 2) 2 Nat.cast_ofNat (x := pD) (wa := dA) (wb := dC) (wc := d4)
    (xa := pA) (xb := pC) (xc := 4) (y := r * fD) (by linarith [h1.1]) (by linarith [h2.1])
    (by linarith [h3.1]) (by linarith [hA.1]) (by linarith [hA.2]) (by linarith [hC.1])
    (by linarith [hC.2]) (by norm_num) (by norm_num) (by linear_combination e_dC)
    (by linear_combination meanD) (by linarith [e_d4]) (by linarith [e_dA]) (fun h => by omega)
    (fun h => by omega) (by rw [vA, vC, v4]; linear_combination costD)

/-- `E → {B, C, 4}`. -/
theorem planE : ∃ Q : LPlan 4 2 (pE - ((2 : ℕ) : ℝ)), Q.cost phi4 = r * fE ∧ Q.A = eB ∧
    Q.B = eC ∧ Q.C = e4 := by
  obtain ⟨v0, v1, vA, vB, v2, vC, vD, vE, v3, v4⟩ := phi4_values
  have hB := pB_bd; have hC := pC_bd; have hE := pE_bd
  have h1 := eB_bd; have h2 := eC_bd; have h3 := e4_bd
  exact mkPlan (k := 2) 2 Nat.cast_ofNat (x := pE) (wa := eB) (wb := eC) (wc := e4)
    (xa := pB) (xb := pC) (xc := 4) (y := r * fE) (by linarith [h1.1]) (by linarith [h2.1])
    (by linarith [h3.1]) (by linarith [hB.1]) (by linarith [hB.2]) (by linarith [hC.1])
    (by linarith [hC.2]) (by norm_num) (by norm_num) (by linear_combination e_eC)
    (by linear_combination meanE) (by linarith [e_e4]) (by linarith [e_eB]) (fun h => by omega)
    (fun h => by omega) (by rw [vB, vC, v4]; linear_combination costE)

/-- `3 → {2, 4}`, seen from `[2,3]`. -/
theorem plan3 : HasPlan 2 3 (r * f3) := by
  obtain ⟨v0, v1, vA, vB, v2, vC, vD, vE, v3, v4⟩ := phi4_values
  obtain ⟨Q, h, -⟩ := mkPlan (k := 2) 2 Nat.cast_ofNat (x := 3) (wa := 0) (wb := 1 / 2)
    (wc := 1 / 2) (xa := 2) (xb := 2) (xc := 4) (y := r * f3) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun h => by omega) (fun h => by omega)
    (by rw [v2, v4]; linear_combination cost3)
  exact ⟨Q, h⟩

/-- `3 → {2, 4}`, seen from `[3,4]`. -/
theorem plan3' : HasPlan 3 3 (r * f3) := by
  obtain ⟨v0, v1, vA, vB, v2, vC, vD, vE, v3, v4⟩ := phi4_values
  obtain ⟨Q, h, -⟩ := mkPlan (k := 3) 3 Nat.cast_ofNat (x := 3) (wa := 1 / 2) (wb := 1 / 2)
    (wc := 0) (xa := 2) (xb := 4) (xc := 4) (y := r * f3) (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun h => by omega) (fun _ => rfl)
    (by rw [v2, v4]; linear_combination cost3)
  exact ⟨Q, h⟩

theorem plan4 : HasPlan 3 4 (r * 0) := by
  obtain ⟨v0, v1, vA, vB, v2, vC, vD, vE, v3, v4⟩ := phi4_values
  obtain ⟨Q, h, -⟩ := mkPlan (k := 3) 3 Nat.cast_ofNat (x := 4) (wa := 0) (wb := 1)
    (wc := 0) (xa := 2) (xb := 4) (xc := 4) (y := r * 0) le_rfl (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => rfl) (fun _ => rfl)
    (by rw [v4]; ring)
  exact ⟨Q, h⟩

end plans

theorem planAt : ∀ p < 9, HasPlan (un p) (nX p) (r * nF p) ∧
    HasPlan (un p) (nX (p + 1)) (r * nF (p + 1)) := by
  have h1 : HasPlan 1 1 (r * f1) := let ⟨Q, h, _⟩ := plan1'; ⟨Q, h⟩
  have hA : HasPlan 1 pA (r * 1) := let ⟨Q, h, _⟩ := planA; ⟨Q, h⟩
  have hB : HasPlan 1 pB (r * fB) := let ⟨Q, h, _⟩ := planB; ⟨Q, h⟩
  have hC : HasPlan 2 pC (r * fC) := let ⟨Q, h, _⟩ := planC; ⟨Q, h⟩
  have hD : HasPlan 2 pD (r * fD) := let ⟨Q, h, _⟩ := planD; ⟨Q, h⟩
  have hE : HasPlan 2 pE (r * fE) := let ⟨Q, h, _⟩ := planE; ⟨Q, h⟩
  intro p hp
  interval_cases p
  · exact ⟨plan0, plan1⟩
  · exact ⟨h1, hA⟩
  · exact ⟨hA, hB⟩
  · exact ⟨hB, plan2⟩
  · exact ⟨plan2', hC⟩
  · exact ⟨hC, hD⟩
  · exact ⟨hD, hE⟩
  · exact ⟨hE, plan3⟩
  · exact ⟨plan3', plan4⟩

/-- `L φ ≤ r φ`. -/
theorem L_phi4_le : ∀ k < 4, ∀ z ∈ Set.Icc (0 : ℝ) 1, LAt 4 k phi4 z ≤ r * phi4 (k + z) := by
  intro k hk z hz
  obtain ⟨p, -, -, p3, p4, p5, p6⟩ := piece_of hk (x := k + z) (by linarith [hz.1])
    (by linarith [hz.2])
  obtain ⟨⟨Q₁, h₁⟩, ⟨Q₂, h₂⟩⟩ := planAt p p3
  obtain ⟨e₁, e₂⟩ := ends p p3
  rw [← line_eq p3 p5 p6]
  subst p4
  have := LAt_le_line phi4_inK hk (c₀ := pc0 p + pc1 p * (un p : ℝ)) (c₁ := pc1 p) (z := z) Q₁ Q₂
    (by rw [h₁, ← e₁]; exact le_of_eq (by ring)) (by rw [h₂, ← e₂]; exact le_of_eq (by ring))
    (by linarith [step_nX p (by omega)]) ⟨by linarith, by linarith⟩
  exact this.trans (le_of_eq (by ring))

/-- `W ≤ 2.06 φ`. -/
theorem W_le_phi4 : ∀ X ∈ Set.Icc (0 : ℝ) (4 : ℕ), W 4 X ≤ 2.06 * phi4 X := by
  intro X hX
  have hX4 : X ≤ 4 := by simpa using hX.2
  obtain ⟨p, -, p2, p3, p4⟩ := exists_piece (X := nX) (a := 0) (b := 9) hX.1 (by norm_num) hX4
  obtain ⟨t, t0, t1, ex, e⟩ := seg_mix (nF p) (nF (p + 1)) (step_nX p (by omega)) p3 p4
  have hc := check3 p p2
  simp only [Bool.and_eq_true] at hc
  have a1 := Ex.nn_sound enc hc.1.1.1.1.1.1
  have a2 := Ex.nn_sound enc hc.1.1.1.1.1.2
  simp only [upE, eval_sub, eval_mul, eval_c, wlE_eval (un_lt _), xE_eval, gE_eval,
    Nat.cast_ofNat] at a1 a2
  refine (W_le_wline 4 (un p : ℤ) X).trans ?_
  rw [phi4_seg p2 p3 p4, e]
  have m1 := mul_nonneg t1 a1
  have m2 := mul_nonneg t0 a2
  have e2 : wline 4 (un p : ℤ) X = (1 - t) * wline 4 (un p : ℤ) (nX p)
      + t * wline 4 (un p : ℤ) (nX (p + 1)) := by
    rw [ex]; unfold wline; ring
  rw [e2]
  linarith

theorem r_pos : 0 < r := by linarith [r_bd.1]
theorem r_lt_one : r < 1 := by linarith [r_bd.2]

/-- **Theorem 17, right-hand inequality** (it also holds for `n = 0`). -/
theorem upper (n : ℕ) : ∀ x ∈ Set.Icc (0 : ℝ) 4, W 4 x - V 4 n x ≤ 2.06 * r ^ n * phi4 x := by
  intro x hx
  exact corollary9a (m := 4) (by norm_num) phi4_inK.nonneg r_pos.le (by norm_num) L_phi4_le
    W_le_phi4 n x (by simpa using hx)

end Insider.Four
