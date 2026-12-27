module
public import Fourier.Phase1.MatchVariance

/-! Convexity of the Euclidean norm and the shifted sign inequality. -/
@[expose] public section
noncomputable section
namespace Fourier.Match
open Books.AnalysisOfBooleanFunctions Fourier.Blocks Finset
open scoped BigOperators

theorem cs4 (a b c d x y z w : ℝ) :
    a*x+b*y+c*z+d*w ≤
    Real.sqrt (a^2+b^2+c^2+d^2) * Real.sqrt (x^2+y^2+z^2+w^2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  have H := add_nonneg (add_nonneg (sq_nonneg (a*y-b*x)) (sq_nonneg (a*z-c*x)))
    (add_nonneg (add_nonneg (sq_nonneg (a*w-d*x)) (sq_nonneg (b*z-c*y)))
                 (add_nonneg (sq_nonneg (b*w-d*y)) (sq_nonneg (c*w-d*z))))
  linarith only [H]

theorem jensen4 {ι : Type} [Fintype ι] (x y z w : ι → ℝ) :
    Real.sqrt ((𝔼 i, x i)^2 + (𝔼 i, y i)^2 + (𝔼 i, z i)^2 + (𝔼 i, w i)^2) ≤
      𝔼 i, Real.sqrt ((x i)^2 + (y i)^2 + (z i)^2 + (w i)^2) := by
  let S := (𝔼 i, x i)^2 + (𝔼 i, y i)^2 + (𝔼 i, z i)^2 + (𝔼 i, w i)^2
  change Real.sqrt S ≤ _
  rcases (Real.sqrt_nonneg S).eq_or_lt with hz|hp
  · rw [← hz]
    exact expect_nonneg fun _ _ => Real.sqrt_nonneg _
  apply le_of_mul_le_mul_left _ hp
  rw [Real.mul_self_sqrt (by unfold S; positivity)]
  rw [mul_expect]
  change (𝔼 i,x i)^2 + (𝔼 i,y i)^2 + (𝔼 i,z i)^2 + (𝔼 i,w i)^2 ≤ _
  conv_lhs =>
    rw [sq,sq,sq,sq,mul_expect,mul_expect,mul_expect,mul_expect,← expect_add_distrib,
      ← expect_add_distrib,← expect_add_distrib]
  apply expect_le_expect
  intro i _
  exact cs4 _ _ _ _ _ _ _ _

theorem shifted {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι → ℝ) (s : ℝ) :
    Real.sqrt (((∑ i,b i^2)+s^2)/2) ≤ 𝔼 x, |form b x + s| := by
  let a : Option ι → ℝ := fun i => Option.elim i s b
  have h := Khintchine.lower a
  rw [Fintype.sum_option, add_comm] at h
  refine h.trans_eq ?_
  rw [← expect_twist (fun x => |form b x + s|)]
  apply expect_congr rfl
  intro x _
  have he : form a x = bit (x none) * (form b (twist x) + s) := by
    simp only [form, Fintype.sum_option, a, Option.elim, twist, bit_add]
    simp only [← mul_assoc, ← Finset.sum_mul]
    rcases bit_cases (x none) with r|r <;> rw [r] <;> ring
  rw [he, abs_mul,bit_abs,one_mul]

theorem three_blocks {h k n : ℕ} (b : Fin h → ℝ) (c : Fin k → ℝ) (t : Fin n → ℝ) (s : ℝ) :
    Real.sqrt (((∑ i,b i^2)+(∑ i,c i^2)+(∑ i,t i^2)+s^2)/2) ≤
      𝔼 x, 𝔼 y, 𝔼 z, |form b x + form c y + form t z + s| := by
  let a : ((Fin h ⊕ Fin k) ⊕ Fin n) → ℝ := Sum.elim (Sum.elim b c) t
  let e : Cube ((Fin h ⊕ Fin k) ⊕ Fin n) ≃ Cube (Fin h) × Cube (Fin k) × Cube (Fin n) :=
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ _) (Equiv.refl _))).trans
      (Equiv.prodAssoc _ _ _)
  have hh := shifted a s
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at hh
  refine hh.trans_eq ?_
  refine Eq.trans (b := 𝔼 p : Cube (Fin h) × Cube (Fin k) × Cube (Fin n),
    |form b p.1 + form c p.2.1 + form t p.2.2 + s|) (Fintype.expect_equiv e _ _ ?_) ?_
  · intro x
    rw [form,Fintype.sum_sum_type,Fintype.sum_sum_type]
    rfl
  · rw [← univ_product_univ, expect_product]
    apply expect_congr rfl
    intro x _
    rw [← univ_product_univ,expect_product]

end Fourier.Match
