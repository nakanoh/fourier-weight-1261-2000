module
public import Fourier.Phase1.BalanceLap

/-! Triangular action of the ordered swap generator on sign monomials. -/
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions
namespace Fourier.Balance
variable {k : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι]

def word {α : Type} (s : Finset α) (x : Cube α) : ℝ := ∏ i ∈ s, bit (x i)

def mon (s : Finset (Fin k)) (t : Finset ι) (p : State k ι) := word s p.1.val * word t p.2

theorem word_erase {α : Type} [DecidableEq α] (s : Finset α) {i : α}
    (hi : i ∈ s) (x : Cube α) : word (s.erase i) x * bit (x i) = word s x :=
  prod_erase_mul _ (fun i => bit (x i)) hi

theorem word_reduce {α : Type} [DecidableEq α] (s : Finset α) {i : α}
    (hi : i ∈ s) (x : Cube α) : word s x * bit (x i) = word (s.erase i) x := by
  rw [← word_erase s hi x, mul_assoc, bit_mul, mul_one]

omit [DecidableEq ι] [Fintype ι] in
theorem word_swap (s : Finset (Fin k)) {i j : Fin k} (hi : i ∈ s) (hj : j ∉ s)
    (p : State k ι) : word s (sw i j p).1.val = word (s.erase i) p.1.val * bit (p.1.val j) := by
  rw [← word_erase s hi]
  have h : word (s.erase i) (sw i j p).1.val = word (s.erase i) p.1.val := by
    apply prod_congr rfl
    intro l hl
    have hlj : l ≠ j := by rintro rfl; exact hj (mem_erase.mp hl).2
    simp [sw,Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hl).1 hlj]
  rw [h]
  simp [sw]

omit [DecidableEq ι] [Fintype ι] in
theorem word_same (s : Finset (Fin k)) {i j : Fin k} (h : i ∈ s ↔ j ∈ s)
    (p : State k ι) : word s (sw i j p).1.val = word s p.1.val := by
  let e := Equiv.swap i j
  have hm (l) (hl : l ∈ s) : e l ∈ s := by
    unfold e
    rw [Equiv.swap_apply_def]
    split
    · rename_i hi; exact h.mp (hi ▸ hl)
    split
    · rename_i hj; exact h.mpr (hj ▸ hl)
    exact hl
  refine prod_bij (fun l _ => e l) hm (fun _ _ _ _ h => e.injective h) ?_ (fun _ _ => rfl)
  intro l hl
  exact ⟨e l, hm l hl, Equiv.swap_apply_self _ _ _⟩

omit [DecidableEq ι] [Fintype ι] in
theorem cross_sum (s : Finset (Fin k)) (t : Finset ι) (p : State k ι) :
    (∑ i, ∑ j, (mon s t p - mon s t (sw i j p))) =
      2 * ∑ i ∈ s, ∑ j ∈ sᶜ, (mon s t p - mon s t (sw i j p)) := by
  let a i j := mon s t p - mon s t (sw i j p)
  let b i j := if i ∈ s then if j ∈ sᶜ then a i j else 0 else 0
  have he (i j : Fin k) : a i j = b i j + b j i := by
    have hs : a j i = a i j := by simp [a,sw,Equiv.swap_comm j i]
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · simp [b,hi,hj,a,mon,word_same s (show i ∈ s ↔ j ∈ s by simp [hi,hj]) p]
      exact sub_self _
    · simp [b,hi,hj]
    · simp [b,hi,hj,hs]
    · simp [b,hi,hj,a,mon,word_same s (show i ∈ s ↔ j ∈ s by simp [hi,hj]) p]
      exact sub_self _
  change (∑ i, ∑ j, a i j) = 2 * ∑ i ∈ s, ∑ j ∈ sᶜ, a i j
  conv_lhs => simp only [he, sum_add_distrib]
  rw [sum_comm (f := fun i j => b j i)]
  rw [← two_mul]
  congr 1
  simp only [b, ← ite_sum_zero, sum_ite_mem, univ_inter]

omit [DecidableEq ι] [Fintype ι] in
theorem row_sum (s : Finset (Fin k)) {i : Fin k} (hi : i ∈ s) (t : Finset ι)
    (p : State k ι) :
    (∑ j ∈ sᶜ, (mon s t p - mon s t (sw i j p))) =
      (k+1-(s.card : ℝ)) * mon s t p + ∑ j ∈ s.erase i, mon ((s.erase i).erase j) t p := by
  have H : (∑ j ∈ sᶜ, mon s t (sw i j p)) =
      (word (s.erase i) p.1.val * ∑ j ∈ sᶜ, bit (p.1.val j)) * word t p.2 := by
    rw [mul_sum,sum_mul]
    apply sum_congr rfl
    intro j hj
    rw [mon,word_swap s hi (mem_compl.mp hj)]
    rfl
  have hz : (∑ j ∈ sᶜ, bit (p.1.val j)) =
      -(∑ j ∈ s.erase i, bit (p.1.val j) + bit (p.1.val i)) := by
    rw [sum_erase_add _ _ hi]
    apply eq_neg_of_add_eq_zero_left
    rw [sum_compl_add_sum]
    exact p.1.property
  have hsum : (word (s.erase i) p.1.val * ∑ j ∈ s.erase i, bit (p.1.val j)) * word t p.2 =
      ∑ j ∈ s.erase i, mon ((s.erase i).erase j) t p := by
    rw [mul_sum,sum_mul]
    apply sum_congr rfl
    intro j hj
    rw [word_reduce _ hj,mon]
  have hcard : s.card ≤ k := by simpa using card_le_univ s
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,Nat.cast_sub hcard,
      H,hz,← hsum, mul_neg, mul_add, word_erase _ hi, mon]
  ring

omit [DecidableEq ι] [Fintype ι] in
theorem head_monomial (s : Finset (Fin k)) (t : Finset ι) (p : State k ι) :
    (∑ i, ∑ j, (mon s t p - mon s t (sw i j p))) =
      2*s.card*(k+1-(s.card : ℝ)) * mon s t p +
      2 * ∑ i ∈ s, ∑ j ∈ s.erase i, mon ((s.erase i).erase j) t p := by
  rw [cross_sum]
  rw [sum_congr rfl (fun i hi => row_sum s hi t p)]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  ring

omit [Fintype ι] in
theorem word_flip (t : Finset ι) (l : ι) (x : Cube ι) :
    word t (Khintchine.flip l x) = if l ∈ t then -word t x else word t x := by
  have hall (s : Finset ι) (hl : l ∉ s) : word s (Khintchine.flip l x) = word s x := by
    apply prod_congr rfl
    intro i hi
    rw [Khintchine.flip_other (by rintro rfl; contradiction : i ≠ l)]
  split
  · rename_i h
    rw [← word_erase t h, ← word_erase t h x,hall _ (notMem_erase _ _),
      Khintchine.flip_same, bit_add, bit_one]
    ring
  · rename_i h
    exact hall _ h

theorem tail_monomial (s : Finset (Fin k)) (t : Finset ι) (p : State k ι) :
    (∑ l, (mon s t p - mon s t (fl l p))) = 2 * t.card * mon s t p := by
  have H (l) : mon s t p - mon s t (fl l p) = if l ∈ t then 2 * mon s t p else 0 := by
    simp only [mon,fl,word_flip]
    split <;> ring
  simp only [H, sum_ite_mem, univ_inter,sum_const,nsmul_eq_mul]
  ring

def freq (k m r : ℕ) : ℝ := 2*m*(k+1-(m:ℝ))+2*((k:ℝ)-1)*r

theorem triangular (s : Finset (Fin k)) (t : Finset ι) (p : State k ι) :
    (lap k ι).op (mon s t) p - freq k s.card t.card * mon s t p =
      2 * ∑ i ∈ s, ∑ j ∈ s.erase i, mon ((s.erase i).erase j) t p := by
  change generator (mon s t) p - _ = _
  rw [generator,head_monomial,tail_monomial,freq]
  ring

end Fourier.Balance
