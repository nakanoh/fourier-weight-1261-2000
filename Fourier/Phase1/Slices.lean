module
public import Fourier.Phase1.Tie
public import Fourier.Phase1.Khintchine

@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions
namespace Fourier.Blocks
open Projection
variable {m h k n : ℕ}

def tied (b : Fin h → ℝ) (c : Fin k → ℝ) (t : Fin n → ℝ) :=
  𝔼 x : Cube (Fin h), 𝔼 y : Cube (Fin k),
    if 2*signedSum x + signedSum y = 0 then
      𝔼 z, |form b x + form c y + form t z| else 0

def cen (c : Fin k → ℝ) := (∑ i, c i^2) - (∑ i, c i)^2 / k

theorem cen_nonneg (c : Fin k → ℝ) : 0 ≤ cen c := by
  by_cases h : k = 0
  · subst k; simp [cen]
  have hh := sum_mul_sq_le_sq_mul_sq univ c (fun _ => (1:ℝ))
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (by positivity : (0:ℝ) < k)]
  simpa using hh

theorem cen_one (c : Fin 1 → ℝ) : cen c = 0 := by simp [cen]

theorem split_slice {r : Row} (hm : r.h+r.k ≤ m) (a : Fin m → ℝ) :
    ∃ (n : ℕ) (b : Fin r.h → ℝ) (c : Fin r.k → ℝ) (t : Fin n → ℝ),
      (∑ i, a i^2) = (∑ i, b i^2) + (∑ i, c i^2) + (∑ i, t i^2) ∧
      pair a (H r m) = ∑ i, b i ∧ pair a (L r m) = ∑ i, c i ∧
      pair a (vector r m) = 2 * (∑ i, b i) + ∑ i, c i ∧
      (𝔼 x, if form (vector r m) x = 0 then |form a x| else 0) = tied b c t := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hm
  let e : (Fin r.h ⊕ Fin r.k) ⊕ Fin q ≃ Fin (r.h+r.k+q) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let split : Cube (Fin (r.h+r.k+q)) ≃ (Cube (Fin r.h) × Cube (Fin r.k)) × Cube (Fin q) :=
    (e.symm.arrowCongr (Equiv.refl (ZMod 2))).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ _) (Equiv.refl _)))
  have hh (i : Fin r.h) : H r _ (e (.inl (.inl i))) = 1 := by simp [H,e,i.isLt]
  have hl (i : Fin r.k) : H r _ (e (.inl (.inr i))) = 0 := by simp [H,e]
  have ht (i : Fin q) : H r _ (e (.inr i)) = 0 := by simp [H,e]; omega
  have lh (i : Fin r.h) : L r _ (e (.inl (.inl i))) = 0 := by simp [L,e]
  have ll (i : Fin r.k) : L r _ (e (.inl (.inr i))) = 1 := by simp [L,e,i.isLt]
  have lt (i : Fin q) : L r _ (e (.inr i)) = 0 := by simp [L,e]
  let b := fun i => a (e (.inl (.inl i)))
  let c := fun i => a (e (.inl (.inr i)))
  let t := fun i => a (e (.inr i))
  have ex (i : Fin (r.h+r.k+q)) : vector r _ i = 2*H r _ i + L r _ i := by
    unfold vector H L
    split_ifs <;> first | ring1 | omega
  refine ⟨q,b,c,t,?_,?_,?_,?_,?_⟩
  · rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  · rw [pair,← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [hh,hl,ht,mul_one,mul_zero,sum_const_zero,add_zero,b]
  · rw [pair,← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [lh,ll,lt,mul_one,mul_zero,sum_const_zero,add_zero,zero_add,c]
  · rw [pair,← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [ex,hh,hl,ht,lh,ll,lt,mul_one,mul_zero,zero_add,add_zero,sum_const_zero,b,c]
    rw [← sum_mul,mul_comm]
  · let f := fun p : (Cube (Fin r.h) × Cube (Fin r.k)) × Cube (Fin q) =>
      if 2*signedSum p.1.1 + signedSum p.1.2 = 0 then
        |form b p.1.1 + form c p.1.2 + form t p.2| else 0
    refine Eq.trans (b := 𝔼 p, f p) (Fintype.expect_equiv split _ f ?_) ?_
    · intro x
      rw [split_form,form,form,form,← e.sum_comp,← e.sum_comp,← e.sum_comp]
      simp only [Fintype.sum_sum_type,hh,hl,ht,lh,ll,lt,one_mul,zero_mul,zero_add,add_zero,
        sum_const_zero]
      rfl
    · rw [← univ_product_univ, expect_product, ← univ_product_univ,expect_product]
      apply expect_congr rfl
      intro x _
      apply expect_congr rfl
      intro y _
      unfold f
      by_cases h : 2*signedSum x + signedSum y = 0 <;> simp [h]

end Fourier.Blocks
