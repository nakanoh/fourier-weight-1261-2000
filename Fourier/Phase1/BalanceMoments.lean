module
public import Fourier.Phase1.BalanceGap

/-! Exact first-level action and second moments on the balanced product. -/
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions
namespace Fourier.Balance
variable {k : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι]

def first (b : Fin k → ℝ) (p : State k ι) : ℝ := form b p.1.val
def last (k : ℕ) (t : ι → ℝ) (p : State k ι) : ℝ := form t p.2

variable {X : Type} {L : Lap X}
theorem Mode.linear {α : Type} (s : Finset α) (f : α → X → ℝ) (b : α → ℝ) {a : ℝ}
    (hf : ∀ i, Mode L a (f i)) : Mode L a (fun p => ∑ i ∈ s, b i * f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro p
    simp [L.const]
  | @insert i s hi ih =>
    intro p
    simp only [sum_insert hi]
    rw [L.add,L.mul,hf i p,ih p]
    ring

theorem first_mode (b : Fin k → ℝ) : Mode (lap k ι) (2*k) (first b) := by
  refine Mode.linear (L := lap k ι) univ (fun i p => bit (p.1.val i)) b ?_
  intro i p
  have h := triangular ({i} : Finset (Fin k)) (∅ : Finset ι) p
  have hm : mon ({i} : Finset (Fin k)) (∅ : Finset ι) =
      fun x : State k ι => bit (x.1.val i) := funext (fun _ => by simp [mon,word])
  rw [hm] at h
  simp only [freq,card_singleton,card_empty,Nat.cast_zero,Nat.cast_one,sum_singleton,
    erase_singleton,sum_empty] at h
  linarith only [h]

theorem last_mode (t : ι → ℝ) : Mode (lap k ι) (2*((k:ℝ)-1)) (last k t) := by
  refine Mode.linear (L := lap k ι) univ (fun i p => bit (p.2 i)) t ?_
  intro i p
  have h := triangular (∅ : Finset (Fin k)) ({i} : Finset ι) p
  have hm : mon (∅ : Finset (Fin k)) ({i} : Finset ι) =
      fun x : State k ι => bit (x.2 i) := funext (fun _ => by simp [mon,word])
  rw [hm] at h
  simp only [freq,card_singleton,card_empty,Nat.cast_zero,Nat.cast_one,sum_empty] at h
  linarith only [h]

theorem mixed_zero (b : Fin k → ℝ) (t : ι → ℝ) :
    (𝔼 p, first b p * last k t p) = 0 := by
  have h := lap_sym (first b) (last k t)
  simp only [first_mode b _,last_mode t _,mul_left_comm (first b _) (2*((k:ℝ)-1)),
    mul_assoc (2*(k:ℝ)),← mul_expect] at h
  linarith only [h]

variable [Nonempty (Slice k)]

theorem last_sq (t : ι → ℝ) :
    (𝔼 p, last k t p ^ 2) = ∑ i, t i ^ 2 := by
  simp only [last,← univ_product_univ,expect_product]
  have h := Khintchine.second_form t
  simp only [sq_abs] at h
  simp only [h,Fintype.expect_const]

theorem slice_cov (hk : 2 ≤ k) (i j : Fin k) :
    (𝔼 p : State k ι, bit (p.1.val i) * bit (p.1.val j)) =
      (if j = i then (k:ℝ) else 0) / (k-1 : ℝ) - 1 / (k-1 : ℝ) := by
  have hp : (k:ℝ)-1 ≠ 0 := by
    linarith only [show (2:ℝ) ≤ k by exact_mod_cast hk]
  by_cases h : j = i
  · rw [ite_eq_left h,← sub_div, div_self hp]; simp [h]
  let E (j : Fin k) := 𝔼 p : State k ι, bit (p.1.val i) * bit (p.1.val j)
  have he (l : Fin k) (hl : l ∈ univ.erase i) : E l = E j := by
    have hne : i ≠ l := (mem_erase.mp hl).1.symm
    apply Fintype.expect_equiv ((sw_inv (ι := ι) j l).toPerm)
    intro p
    change bit (p.1.val i) * bit (p.1.val l) =
      bit (p.1.val (Equiv.swap j l i)) * bit (p.1.val (Equiv.swap j l j))
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm h) hne,Equiv.swap_apply_left]
  have hz : ∑ l, E l = 0 := by
    unfold E
    rw [← expect_sum_comm]
    have hi (p : State k ι) : (∑ l, bit (p.1.val i) * bit (p.1.val l)) = 0 := by
      rw [← mul_sum, show (∑ l, bit (p.1.val l)) = 0 from p.1.property, mul_zero]
    simp only [hi,Fintype.expect_const]
  have e : E i = 1 := by simp [E]
  rw [← sum_erase_add _ _ (mem_univ i),e,sum_congr rfl he,sum_const,
      nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      Nat.cast_sub (by omega),Nat.cast_one] at hz
  rw [ite_eq_right h,zero_div,zero_sub,← neg_div,eq_div_iff hp]
  change E j * _ = _
  linarith only [hz]

def centered (b : Fin k → ℝ) := (∑ i, b i ^ 2) - (∑ i, b i)^2 / k

theorem first_sq (hk : 2 ≤ k) (b : Fin k → ℝ) :
    (𝔼 p : State k ι, first b p ^ 2) = (k:ℝ)/(k-1 : ℝ) * centered b := by
  have hp : (k:ℝ)-1 ≠ 0 := by
    linarith only [show (2:ℝ) ≤ k by exact_mod_cast hk]
  have hk' : (k:ℝ) ≠ 0 := by
    linarith only [show (2:ℝ) ≤ k by exact_mod_cast hk]
  have hs (i : Fin k) : (𝔼 p : State k ι, bit (p.1.val i) * first b p) =
      b i * ((k:ℝ)/(k-1 : ℝ)) - (∑ j, b j) * (1/(k-1 : ℝ)) := by
    simp only [first,form,mul_sum,mul_left_comm (bit _) (b _),expect_sum_comm,← mul_expect,
      slice_cov hk,mul_sub,sum_sub_distrib,← sum_mul]
    simp only [ite_div,zero_div,mul_ite,mul_zero,sum_ite_eq']
    simp
  simp only [sq (first b _), show ∀ p : State k ι, first b p * first b p =
      ∑ i, b i * (bit (p.1.val i) * first b p) by
        intro p; simp [first,form,sum_mul,mul_assoc],
    expect_sum_comm,← mul_expect,hs]
  simp only [mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul,← sq, centered]
  field_simp

end Fourier.Balance
