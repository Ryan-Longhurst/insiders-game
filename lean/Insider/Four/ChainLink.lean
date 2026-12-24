/-
Table 2 as a chain in the sense of `Insider/Chains/Defs.lean`: its beliefs are `{1, A, C, D}`, and its
top eigenvalue is `rate 4`.
-/
import Insider.Four.Chain
import Insider.Chains.Lower

open Finset

namespace Insider.Four

/-- The four beliefs of the chain. -/
noncomputable def beliefs4 : Finset ℝ := {1, pA, pC, pD}

/-- A plan with one belief per bid, with beliefs measured from `0`, and its cost. -/
theorem mkS {k : ℕ} (κ : ℝ) (hκ : (k : ℝ) = κ) {x wa wb wc xa xb xc : ℝ} {S : Finset ℝ}
    (hk : k < 4) (ha : 0 ≤ wa) (hb : 0 ≤ wb) (hc : 0 ≤ wc) (sa : wa ≠ 0 → xa ∈ S)
    (sb : wb ≠ 0 → xb ∈ S) (sc : wc ≠ 0 → xc ∈ S) (x0 : κ ≤ x) (x1 : x ≤ κ + 1)
    (a0 : κ - 1 ≤ xa) (a1 : xa ≤ κ) (b0 : κ ≤ xb) (b1 : xb ≤ κ + 1)
    (c0 : κ + 1 ≤ xc) (c1 : xc ≤ κ + 2) (sum : wa + wb + wc = 1)
    (mean : wa * xa + wb * xb + wc * xc = x) (P1 : wc * (xc - κ) ≤ x - κ)
    (P2 : wa * (κ - xa) ≤ κ + 1 - x) (low : k = 0 → wa = 0) (high : k + 1 = 4 → wc = 0) :
    ∃ Q : SPlan 4 k x S, ∀ g : ℝ → ℝ, Q.cost g = wa * g xa + wb * g xb + wc * g xc := by
  subst hκ
  exact ⟨SPlan.ofThree hk ⟨x0, x1⟩ ha hb hc sa sb sc (fun _ => ⟨a0, a1⟩) (fun _ => ⟨b0, b1⟩)
    (fun _ => ⟨c0, c1⟩) sum mean P1 (by linarith) low high, fun g => SPlan.cost_ofThree ..⟩

/-- The move of Table 2 at each belief, as the expected value of a function `g`. -/
def Moves4 (x : ℝ) (g : ℝ → ℝ) (y : ℝ) : Prop :=
  (x = 1 → y = (1 - 1 / pA) * g 0 + 1 / pA * g pA) ∧
  (x = pA → y = (2 - pA) * g 0 + aA * g pA + aD * g pD) ∧
  (x = pC → y = (2 - √3) * g 1 + (√3 - 1) / 2 * g pC + (√3 - 1) / 2 * g 4) ∧
  (x = pD → y = dA * g pA + dC * g pC + d4 * g 4)

theorem exists_row {x : ℝ} (hx : x ∈ beliefs4) :
    ∃ (k : ℕ) (Q : SPlan 4 k x (insert 0 (insert ((4 : ℕ) : ℝ) beliefs4))),
      ∀ g : ℝ → ℝ, Moves4 x g (Q.cost g) := by
  have hA := pA_bd; have hC := pC_bd; have hD := pD_bd; have hi := ia_bd; have hw' := w_bd
  have a1 := aA_bd; have a2 := aD_bd; have d1 := dA_bd; have d2 := dC_bd; have d3 := d4_bd
  have n1 : (1 : ℝ) ≠ pA := by intro h; linarith [hA.1]
  have n2 : (1 : ℝ) ≠ pC := by intro h; linarith [hC.1]
  have n3 : (1 : ℝ) ≠ pD := by intro h; linarith [hD.1]
  have n4 : pA ≠ pC := by intro h; linarith [hA.2, hC.1]
  have n5 : pA ≠ pD := by intro h; linarith [hA.2, hD.1]
  have n6 : pC ≠ pD := by intro h; linarith [hC.2, hD.1]
  have m0 : (0 : ℝ) ∈ insert (0 : ℝ) (insert ((4 : ℕ) : ℝ) beliefs4) := by simp
  have m4 : (4 : ℝ) ∈ insert (0 : ℝ) (insert ((4 : ℕ) : ℝ) beliefs4) := by simp
  have m1 : (1 : ℝ) ∈ insert (0 : ℝ) (insert ((4 : ℕ) : ℝ) beliefs4) := by simp [beliefs4]
  have mA : pA ∈ insert (0 : ℝ) (insert ((4 : ℕ) : ℝ) beliefs4) := by simp [beliefs4]
  have mC : pC ∈ insert (0 : ℝ) (insert ((4 : ℕ) : ℝ) beliefs4) := by simp [beliefs4]
  have mD : pD ∈ insert (0 : ℝ) (insert ((4 : ℕ) : ℝ) beliefs4) := by simp [beliefs4]
  simp only [beliefs4, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · obtain ⟨Q, hQ⟩ := mkS (k := 1) 1 Nat.cast_one (x := 1) (wa := 1 - ia) (wb := ia) (wc := 0)
      (xa := 0) (xb := pA) (xc := 2) (by norm_num) (by linarith [hi.2]) (by linarith [hi.1]) le_rfl
      (fun _ => m0) (fun _ => mA) (fun h => absurd rfl h) le_rfl (by norm_num)
      (by norm_num) (by norm_num) (by linarith [hA.1]) (by linarith [hA.2]) (by norm_num)
      (by norm_num) (by ring) (by linear_combination e_ia) (by norm_num) (by linarith [hi.1])
      (fun h => by omega) (fun _ => rfl)
    refine ⟨1, Q, fun g => ⟨fun _ => ?_, fun h => absurd h n1, fun h => absurd h n2,
      fun h => absurd h n3⟩⟩
    rw [hQ g, show 1 / pA = ia from rfl]; ring
  · obtain ⟨Q, hQ⟩ := mkS (k := 1) 1 Nat.cast_one (x := pA) (wa := 2 - pA) (wb := aA) (wc := aD)
      (xa := 0) (xb := pA) (xc := pD) (by norm_num) (by linarith [hA.2]) (by linarith [a1.1])
      (by linarith [a2.1]) (fun _ => m0) (fun _ => mA) (fun _ => mD) (by linarith [hA.1])
      (by linarith [hA.2]) (by norm_num) (by norm_num) (by linarith [hA.1]) (by linarith [hA.2])
      (by linarith [hD.1]) (by linarith [hD.2]) (by linear_combination e_aA)
      (by linear_combination meanA) (by linarith [e_aD]) (by linarith) (fun h => by omega)
      (fun h => by omega)
    exact ⟨1, Q, fun g => ⟨fun h => absurd h.symm n1, fun _ => hQ g, fun h => absurd h n4,
      fun h => absurd h n5⟩⟩
  · obtain ⟨Q, hQ⟩ := mkS (k := 2) 2 Nat.cast_ofNat (x := pC) (wa := 2 - w) (wb := (w - 1) / 2)
      (wc := (w - 1) / 2) (xa := 1) (xb := pC) (xc := 4) (by norm_num) (by linarith [hw'.2])
      (by linarith [hw'.1]) (by linarith [hw'.1]) (fun _ => m1) (fun _ => mC) (fun _ => m4)
      (by linarith [hC.1]) (by linarith [hC.2]) (by norm_num) (by norm_num) (by linarith [hC.1])
      (by linarith [hC.2]) (by norm_num) (by norm_num) (by ring) (by linear_combination meanC)
      (by linarith [e_pC]) (by linarith [e_pC]) (fun h => by omega) (fun h => by omega)
    exact ⟨2, Q, fun g => ⟨fun h => absurd h.symm n2, fun h => absurd h.symm n4, fun _ => hQ g,
      fun h => absurd h n6⟩⟩
  · obtain ⟨Q, hQ⟩ := mkS (k := 2) 2 Nat.cast_ofNat (x := pD) (wa := dA) (wb := dC) (wc := d4)
      (xa := pA) (xb := pC) (xc := 4) (by norm_num) (by linarith [d1.1]) (by linarith [d2.1])
      (by linarith [d3.1]) (fun _ => mA) (fun _ => mC) (fun _ => m4) (by linarith [hD.1])
      (by linarith [hD.2]) (by linarith [hA.1]) (by linarith [hA.2]) (by linarith [hC.1])
      (by linarith [hC.2]) (by norm_num) (by norm_num) (by linear_combination e_dC)
      (by linear_combination meanD) (by linarith [e_d4]) (by linarith [e_dA]) (fun h => by omega)
      (fun h => by omega)
    exact ⟨2, Q, fun g => ⟨fun h => absurd h.symm n3, fun h => absurd h.symm n5,
      fun h => absurd h.symm n6, fun _ => hQ g⟩⟩

/-- **Theorem 17, first claim.** The plans of Table 2 form a chain on `{1, A, C, D}` whose top
eigenvalue is `rate 4`. -/
theorem chain4 : ∃ C : Chain 4, C.F = {1, pA, pC, pD} ∧ topEig C.P = rate 4 ∧
    ∀ (x : C.F) (g : ℝ → ℝ), Moves4 x g ((C.plan x).cost g) := by
  have hA := pA_bd; have hC := pC_bd; have hD := pD_bd
  obtain ⟨v0, v1, vA, vB, v2, vC, vD, vE, v3, v4⟩ := phi4_values
  choose k Q hQ using fun (x : ℝ) (hx : x ∈ beliefs4) => exists_row hx
  have inside : ∀ x ∈ beliefs4, 0 < x ∧ x < (4 : ℕ) := by
    intro x hx
    simp only [beliefs4, mem_insert, mem_singleton] at hx
    push_cast
    rcases hx with rfl | rfl | rfl | rfl <;> constructor <;>
      linarith [hA.1, hA.2, hC.1, hC.2, hD.1, hD.2]
  let C : Chain 4 :=
    { F := beliefs4, nonempty := ⟨1, by simp [beliefs4]⟩, inside := inside
      k := fun x => k x x.2, plan := fun x => Q x x.2 }
  have hne := C.instNonempty
  have v4' : phi4 ((4 : ℕ) : ℝ) = 0 := by rw [Nat.cast_ofNat]; exact v4
  have pos : ∀ x : C.F, 0 < phi4 x := fun x =>
    phi4_pos (inside x x.2).1 (by have := (inside x x.2).2; push_cast at this; exact this)
  have eig : ∀ x : C.F, ∑ y : C.F, C.P x y * phi4 y = rate 4 * phi4 x := by
    rintro ⟨x, hx⟩
    rw [C.sum_P v0 v4']
    obtain ⟨m1, m2, m3, m4⟩ := hQ x hx phi4
    show (Q x hx).cost phi4 = rate 4 * phi4 x
    have hx' := hx
    simp only [C, beliefs4, mem_insert, mem_singleton] at hx'
    rw [rate_four]
    rcases hx' with h | h | h | h
    · rw [m1 h, h, v0, v1, vA, show 1 / pA = ia from rfl]; linear_combination -cost1
    · rw [m2 h, h, v0, vA, vD]; linear_combination costA
    · rw [m3 h, h, v1, vC, v4]
      show (2 - w) * f1 + (w - 1) / 2 * fC + (w - 1) / 2 * 0 = _
      linear_combination costC
    · rw [m4 h, h, vA, vC, vD, v4]; linear_combination costD
  refine ⟨C, rfl, le_antisymm ?_ ?_, fun x g => hQ x x.2 g⟩
  · exact topEig_le C.P_nonneg (ψ := fun x : C.F => phi4 x) pos fun x => (eig x).le
  · refine le_topEig C.P_nonneg (y := fun x : C.F => phi4 x) (fun x => (pos x).le) (fun h0 => ?_)
      fun x => (eig x).ge
    obtain ⟨x⟩ := hne
    exact (pos x).ne' (congrFun h0 x)

end Insider.Four

#print axioms Insider.Four.chain4
