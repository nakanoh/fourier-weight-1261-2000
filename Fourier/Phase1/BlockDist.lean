module
public import Fourier.Phase1.BlockMoment

/-!
# Joint distribution of the two block sums

The head and the light block use disjoint coordinates. Extra signs outside
the two blocks contribute neither a factor nor a dimension constraint to
the resulting binomial average.
-/

@[expose] public section
noncomputable section
namespace Fourier.Blocks
open Books.AnalysisOfBooleanFunctions
open scoped BigOperators
open Finset

def H (r : Row) (m : ℕ) (i : Fin m) : ℝ := if i.val < r.h then 1 else 0

def L (r : Row) (m : ℕ) (i : Fin m) : ℝ :=
  if r.h ≤ i.val ∧ i.val < r.h + r.k then 1 else 0

theorem split_blocks (r : Row) (q : ℕ) (g : ℝ → ℝ → ℝ) :
    (𝔼 x, g (form (H r (r.h+r.k+q)) x) (form (L r (r.h+r.k+q)) x)) =
      𝔼 p : Cube (Fin r.h) × Cube (Fin r.k), g (signedSum p.1) (signedSum p.2) := by
  let e : (Fin r.h ⊕ Fin r.k) ⊕ Fin q ≃ Fin (r.h+r.k+q) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let split : Cube (Fin (r.h+r.k+q)) ≃ (Cube (Fin r.h) × Cube (Fin r.k)) × Cube (Fin q) :=
    (e.symm.arrowCongr (Equiv.refl (ZMod 2))).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ _) (Equiv.refl _)))
  rw [← expect_fst (κ := Cube (Fin q)) (fun p : Cube (Fin r.h) × Cube (Fin r.k) =>
    g (signedSum p.1) (signedSum p.2))]
  apply Fintype.expect_equiv split
  intro x
  change g (form (H r _) x) (form (L r _) x) =
    g (signedSum (fun i => x (e (.inl (.inl i))))) (signedSum (fun j => x (e (.inl (.inr j)))))
  have hh (i : Fin r.h) : H r _ (e (.inl (.inl i))) = 1 := by simp [H,e,i.isLt]
  have hl (i : Fin r.k) : H r _ (e (.inl (.inr i))) = 0 := by simp [H,e]
  have ht (i : Fin q) : H r _ (e (.inr i)) = 0 := by simp [H,e]; omega
  have lh (i : Fin r.h) : L r _ (e (.inl (.inl i))) = 0 := by simp [L,e]
  have ll (i : Fin r.k) : L r _ (e (.inl (.inr i))) = 1 := by simp [L,e,i.isLt]
  have lt (i : Fin q) : L r _ (e (.inr i)) = 0 := by simp [L,e]
  congr 1
  · rw [form, ← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [hh, hl, ht, one_mul, zero_mul, sum_const_zero, add_zero, signedSum]
  · rw [form, ← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [lh, ll, lt, one_mul, zero_mul, sum_const_zero, zero_add, add_zero, signedSum]

/-- Exact binomial average for an arbitrary two-variable test function. -/
theorem block_dist {m : ℕ} (r : Row) (hm : r.h+r.k ≤ m) (g : ℝ → ℝ → ℝ) :
    (𝔼 x, g (form (H r m) x) (form (L r m) x)) =
      (∑ i ∈ Finset.range (r.h+1), ∑ j ∈ Finset.range (r.k+1),
        (binom r.h i : ℝ) * (binom r.k j : ℝ) * g (2*i - r.h) (2*j - r.k)) / 2^(r.h+r.k) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [split_blocks, Fintype.expect_eq_sum_div_card, Fintype.card_prod, Fintype.sum_prod_type]
  congr 1
  · rw [binomial_sum r.h (fun s => ∑ y : Cube (Fin r.k), g s (signedSum y))]
    apply sum_congr rfl
    intro i _
    rw [binomial_sum r.k (g (2*i - r.h)), mul_sum]
    exact sum_congr rfl (fun j _ => (mul_assoc _ _ _).symm)
  · simp [Cube, ZMod.card, pow_add]

end Fourier.Blocks
