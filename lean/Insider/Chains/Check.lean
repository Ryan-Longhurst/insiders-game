/-
A checker, in exact fractions, for finite chains with rational beliefs. If a list of rows passes,
there is a chain with exactly these beliefs, and its top eigenvalue is between `lo` and `hi`.
-/
import Insider.Chains.Lower

open Finset

namespace Insider

/-- One belief `x ∈ [k, k+1]` of a chain. The bids `k-1`, `k`, `k+1` have chances `A`, `B`, `C` and
lead to the beliefs `XA`, `XB`, `XC`. A bid that is not used has chance `0`. The number `v` is the
entry at `x` of a positive test vector. -/
structure Row where
  x : ℚ
  k : ℕ
  A : ℚ
  B : ℚ
  C : ℚ
  XA : ℚ
  XB : ℚ
  XC : ℚ
  v : ℚ

/-- The test vector as a function of the belief. It is `0` outside the chain. -/
def val : List Row → ℚ → ℚ
  | [], _ => 0
  | r :: L, X => (if X = r.x then r.v else 0) + val L X

/-- The conditions of Definition 4 at one belief, and the two bounds for the test vector. -/
def rowOK (m : ℕ) (lo hi : ℚ) (L : List Row) (r : Row) : Bool :=
  decide (0 < r.x ∧ r.x < m ∧ r.k < m ∧ (r.k : ℚ) ≤ r.x ∧ r.x ≤ r.k + 1 ∧
    0 ≤ r.A ∧ 0 ≤ r.B ∧ 0 ≤ r.C ∧ 0 < r.v) &&
  decide (r.A = 0 ∨ (r.XA ∈ 0 :: (m : ℚ) :: L.map Row.x ∧ (r.k : ℚ) - 1 ≤ r.XA ∧ r.XA ≤ r.k)) &&
  decide (r.B = 0 ∨ (r.XB ∈ 0 :: (m : ℚ) :: L.map Row.x ∧ (r.k : ℚ) ≤ r.XB ∧ r.XB ≤ r.k + 1)) &&
  decide (r.C = 0 ∨ (r.XC ∈ 0 :: (m : ℚ) :: L.map Row.x ∧ (r.k : ℚ) + 1 ≤ r.XC ∧
    r.XC ≤ r.k + 2)) &&
  decide (r.A + r.B + r.C = 1 ∧ r.A * r.XA + r.B * r.XB + r.C * r.XC = r.x ∧
    r.C * (r.XC - r.k) ≤ r.x - r.k ∧ r.A * (r.k - r.XA) ≤ 1 - (r.x - r.k) ∧
    (r.k = 0 → r.A = 0) ∧ (r.k + 1 = m → r.C = 0)) &&
  decide (lo * val L r.x ≤ r.A * val L r.XA + r.B * val L r.XB + r.C * val L r.XC ∧
    r.A * val L r.XA + r.B * val L r.XB + r.C * val L r.XC ≤ hi * val L r.x)

theorem rowOK_sound {m : ℕ} {lo hi : ℚ} {L : List Row} {r : Row} (h : rowOK m lo hi L r = true) :
    (0 < r.x ∧ r.x < m ∧ r.k < m ∧ (r.k : ℚ) ≤ r.x ∧ r.x ≤ r.k + 1 ∧
    0 ≤ r.A ∧ 0 ≤ r.B ∧ 0 ≤ r.C ∧ 0 < r.v) ∧
    (r.A = 0 ∨ (r.XA ∈ 0 :: (m : ℚ) :: L.map Row.x ∧ (r.k : ℚ) - 1 ≤ r.XA ∧ r.XA ≤ r.k)) ∧
    (r.B = 0 ∨ (r.XB ∈ 0 :: (m : ℚ) :: L.map Row.x ∧ (r.k : ℚ) ≤ r.XB ∧ r.XB ≤ r.k + 1)) ∧
    (r.C = 0 ∨ (r.XC ∈ 0 :: (m : ℚ) :: L.map Row.x ∧ (r.k : ℚ) + 1 ≤ r.XC ∧
    r.XC ≤ r.k + 2)) ∧
    (r.A + r.B + r.C = 1 ∧ r.A * r.XA + r.B * r.XB + r.C * r.XC = r.x ∧
    r.C * (r.XC - r.k) ≤ r.x - r.k ∧ r.A * (r.k - r.XA) ≤ 1 - (r.x - r.k) ∧
    (r.k = 0 → r.A = 0) ∧ (r.k + 1 = m → r.C = 0)) ∧
    (lo * val L r.x ≤ r.A * val L r.XA + r.B * val L r.XB + r.C * val L r.XC ∧
    r.A * val L r.XA + r.B * val L r.XB + r.C * val L r.XC ≤ hi * val L r.x) := by
  unfold rowOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h
  exact ⟨a, b, c, d, e, f⟩

/-- The whole check: every row passes, and the beliefs are listed in increasing order. -/
def chainOK (m : ℕ) (lo hi : ℚ) (L : List Row) : Bool :=
  L.all (rowOK m lo hi L) && decide ((L.map Row.x).Pairwise (· < ·)) && !L.isEmpty

/-- `val` on real numbers. -/
noncomputable def valR (L : List Row) (X : ℝ) : ℝ :=
  (L.map fun r => if X = (r.x : ℝ) then (r.v : ℝ) else 0).sum

theorem valR_cast : ∀ (L : List Row) (X : ℚ), valR L (X : ℝ) = (val L X : ℝ)
  | [], X => by simp [valR, val]
  | r :: L, X => by
    have ih := valR_cast L X
    unfold valR at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, val]
    by_cases h : X = r.x
    · simp [h]
    · simp [h]

theorem valR_zero {L : List Row} {X : ℝ} (h : ∀ r ∈ L, X ≠ r.x) : valR L X = 0 := by
  unfold valR
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
  simp [h r hr]

theorem val_nonneg : ∀ {L : List Row}, (∀ r ∈ L, 0 < r.v) → ∀ X, 0 ≤ val L X
  | [], _, X => le_rfl
  | r :: L, h, X => by
    have ih := val_nonneg (L := L) (fun s hs => h s (List.mem_cons_of_mem _ hs)) X
    have h1 := h r List.mem_cons_self
    rw [val]
    split_ifs
    · linarith
    · linarith

theorem val_pos : ∀ {L : List Row}, (∀ r ∈ L, 0 < r.v) → ∀ r ∈ L, 0 < val L r.x
  | [], _, r, hr => by simp at hr
  | s :: L, h, r, hr => by
    have h0 : ∀ t ∈ L, 0 < t.v := fun t ht => h t (List.mem_cons_of_mem _ ht)
    have hs := h s List.mem_cons_self
    have ih := val_nonneg h0 r.x
    rw [val]
    rcases List.mem_cons.1 hr with e | e
    · subst e; simp only [ite_true]; linarith
    · have := val_pos h0 r e
      split_ifs <;> linarith

/-- The beliefs of the list, as real numbers. -/
noncomputable def beliefs (L : List Row) : Finset ℝ := (L.map fun r => (r.x : ℝ)).toFinset

theorem mem_beliefs {L : List Row} {X : ℝ} : X ∈ beliefs L ↔ ∃ r ∈ L, (r.x : ℝ) = X := by
  simp [beliefs]

theorem mem_pts {m : ℕ} {L : List Row} {X : ℚ} (h : X ∈ 0 :: (m : ℚ) :: L.map Row.x) :
    (X : ℝ) ∈ insert 0 (insert (m : ℝ) (beliefs L)) := by
  rw [mem_insert, mem_insert]
  rcases List.mem_cons.1 h with h | h
  · left; rw [h]; simp
  · rcases List.mem_cons.1 h with h | h
    · right; left; rw [h]; simp
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
      right; right
      exact mem_beliefs.2 ⟨r, hr, rfl⟩

/-- **The checker is sound.** -/
theorem chain_of_check {m : ℕ} {lo hi : ℚ} {L : List Row} (h : chainOK m lo hi L = true) :
    ∃ C : Chain m, C.F = beliefs L ∧ C.F.card = L.length ∧
      (lo : ℝ) ≤ topEig C.P ∧ topEig C.P ≤ (hi : ℝ) := by
  unfold chainOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨hrow, hlt⟩, hne⟩ := h
  have hrow' := fun (r : Row) (hr : r ∈ L) => rowOK_sound (hrow r hr)
  have hv : ∀ r ∈ L, 0 < r.v := fun r hr => (hrow' r hr).1.2.2.2.2.2.2.2.2
  have hx : ∀ r ∈ L, (0 : ℝ) < r.x ∧ (r.x : ℝ) < m := fun r hr => by
    obtain ⟨h0, h1, -⟩ := (hrow' r hr).1
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  have hcard : (beliefs L).card = L.length := by
    unfold beliefs
    rw [List.toFinset_card_of_nodup, List.length_map]
    have h1 : (L.map Row.x).Nodup := hlt.imp fun h => ne_of_lt h
    have h2 := h1.map (f := fun q : ℚ => (q : ℝ)) Rat.cast_injective
    rwa [List.map_map] at h2
  have ne : (beliefs L).Nonempty := by
    rcases L with _ | ⟨r, L⟩
    · simp at hne
    · exact ⟨r.x, mem_beliefs.2 ⟨r, List.mem_cons_self, rfl⟩⟩
  obtain ⟨C, hF, hlo, hhi⟩ := exists_chain (m := m) (ψ := valR L) (lo := lo) (hi := hi) ne
    (fun x hx' => by obtain ⟨r, hr, rfl⟩ := mem_beliefs.1 hx'; exact hx r hr)
    (valR_zero fun r hr => (hx r hr).1.ne) (valR_zero fun r hr => (hx r hr).2.ne')
    (fun x hx' => by
      obtain ⟨r, hr, rfl⟩ := mem_beliefs.1 hx'
      rw [valR_cast]; exact_mod_cast val_pos hv r hr)
    (fun x hx' => by
      obtain ⟨r, hr, rfl⟩ := mem_beliefs.1 hx'
      obtain ⟨⟨-, -, hk, k0, k1, A0, B0, C0, -⟩, hA, hB, hC,
        ⟨hsum, hmean, hP1, hP2, hlow, hhigh⟩, hl, hh⟩ := hrow' r hr
      have R : ∀ {p q : ℚ}, p ≤ q → (p : ℝ) ≤ (q : ℝ) := fun h => by exact_mod_cast h
      have ne' : ∀ {p : ℚ}, (p : ℝ) ≠ 0 → p ≠ 0 := fun h e => h (by rw [e]; simp)
      have hA' := fun h : (r.A : ℝ) ≠ 0 => hA.resolve_left (ne' h)
      have hB' := fun h : (r.B : ℝ) ≠ 0 => hB.resolve_left (ne' h)
      have hC' := fun h : (r.C : ℝ) ≠ 0 => hC.resolve_left (ne' h)
      refine ⟨r.k, SPlan.ofThree (A := r.A) (B := r.B) (C := r.C) (XA := r.XA) (XB := r.XB)
        (XC := r.XC) hk ⟨by exact_mod_cast k0, by exact_mod_cast k1⟩ (by exact_mod_cast A0)
        (by exact_mod_cast B0) (by exact_mod_cast C0) (fun h => mem_pts (hA' h).1)
        (fun h => mem_pts (hB' h).1) (fun h => mem_pts (hC' h).1)
        (fun h => ⟨by exact_mod_cast (hA' h).2.1, by exact_mod_cast (hA' h).2.2⟩)
        (fun h => ⟨by exact_mod_cast (hB' h).2.1, by exact_mod_cast (hB' h).2.2⟩)
        (fun h => ⟨by exact_mod_cast (hC' h).2.1, by exact_mod_cast (hC' h).2.2⟩)
        (by exact_mod_cast hsum) (by exact_mod_cast hmean) (by exact_mod_cast hP1)
        (by exact_mod_cast hP2) (fun h => by exact_mod_cast hlow h)
        (fun h => by exact_mod_cast hhigh h), ?_, ?_⟩
      · rw [SPlan.cost_ofThree]
        simp only [valR_cast]
        exact_mod_cast hl
      · rw [SPlan.cost_ofThree]
        simp only [valR_cast]
        exact_mod_cast hh)
  exact ⟨C, hF, by rw [hF, hcard], hlo, hhi⟩

end Insider
