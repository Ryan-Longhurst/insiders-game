/-
The 53-digit number `P(-110)`, where `P` is the appendix polynomial, is prime. The proof is a chain
of Lucas certificates: `p` is prime if some `a` has order `p - 1` modulo `p`, which is checked from
the prime factors of `p - 1`.
-/
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Prime
import Mathlib.Tactic.NormNum.Prime

namespace Insider.Four

/-- `a ^ e % p` by repeated squaring; the first argument bounds the number of steps. -/
def pm (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, e => if e = 0 then 1 else if e % 2 = 0 then (pm a p f (e / 2)) ^ 2 % p
      else (pm a p f (e / 2)) ^ 2 % p * a % p

theorem pm_eq (a p : ℕ) : ∀ f e : ℕ, e < 2 ^ f → ((pm a p f e : ℕ) : ZMod p) = (a : ZMod p) ^ e
  | 0, e, h => by
    obtain rfl : e = 0 := by simpa using h
    simp [pm]
  | f + 1, e, h => by
    have h2 : e / 2 < 2 ^ f := by rw [pow_succ] at h; omega
    have ih := pm_eq a p f (e / 2) h2
    unfold pm
    split_ifs with h0 h1
    · simp [h0]
    · rw [ZMod.natCast_mod, Nat.cast_pow, ih, ← pow_mul]
      congr 1; omega
    · rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow, ih, ← pow_mul, ← pow_succ]
      congr 1; omega

/-- The certificate: `fs` are the prime factors of `p - 1`, with repetitions. -/
def lucasOK (p a : ℕ) (fs : List ℕ) : Bool :=
  decide (1 < p) && decide (p < 2 ^ 200) && decide (fs.prod = p - 1) &&
    decide (pm a p 200 (p - 1) % p = 1 % p) &&
    fs.all fun q => decide (pm a p 200 ((p - 1) / q) % p ≠ 1 % p)

theorem prime_of_cert (p a : ℕ) (fs : List ℕ) (hf : ∀ q ∈ fs, q.Prime)
    (h : lucasOK p a fs = true) : p.Prime := by
  simp only [lucasOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨_, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hlt : p - 1 < 2 ^ 200 := lt_of_le_of_lt (Nat.sub_le _ _) h2
  refine lucas_primality p (a : ZMod p) ?_ fun q hq hd => ?_
  · rw [← pm_eq a p 200 _ hlt, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff']
    exact h4
  · rw [← h3] at hd
    obtain ⟨q', hq', hd'⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hf q' hq')).1 hd'
    rw [← pm_eq a p 200 _ (lt_of_le_of_lt (Nat.div_le_self _ _) hlt), ← Nat.cast_one (R := ZMod p), Ne,
      ZMod.natCast_eq_natCast_iff']
    exact h5 q hq'

theorem prime0 : Nat.Prime 4141289 := by
  refine prime_of_cert _ 3 [2, 2, 2, 23, 71, 317] ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem prime1 : Nat.Prime 50151009791 := by
  refine prime_of_cert _ 11 [2, 5, 7, 173, 4141289] ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime0

theorem prime2 : Nat.Prime 569432920436597507 := by
  refine prime_of_cert _ 2 [2, 349, 16267, 50151009791] ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime1

theorem prime3 : Nat.Prime 683319504523917008401 := by
  refine prime_of_cert _ 14 [2, 2, 2, 2, 3, 5, 5, 569432920436597507] ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime2

theorem prime4 : Nat.Prime 2251807 := by
  refine prime_of_cert _ 3 [2, 3, 263, 1427] ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem prime5 : Nat.Prime 6154814574093951947745722429 := by
  refine prime_of_cert _ 2 [2, 2, 2251807, 683319504523917008401] ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime4
  · exact prime3

theorem prime6 : Nat.Prime 13880417 := by
  refine prime_of_cert _ 3 [2, 2, 2, 2, 2, 11, 47, 839] ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem prime7 : Nat.Prime 752303 := by
  refine prime_of_cert _ 5 [2, 509, 739] ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

theorem prime8 : Nat.Prime 91520897420396138842266444830888300564952497 := by
  refine prime_of_cert _ 3 [2, 2, 2, 2, 89, 752303, 13880417, 6154814574093951947745722429] ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime7
  · exact prime6
  · exact prime5

theorem prime9 : Nat.Prime 22309104119383203755049606013116317276126836494205979 := by
  refine prime_of_cert _ 2 [2, 29, 1373, 3061, 91520897420396138842266444830888300564952497] ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime8

end Insider.Four
