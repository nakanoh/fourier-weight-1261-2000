module
public import Fourier.Phase1.BalanceMoments

/-! A sharp lower bound for an affine form on the balanced slice with free signs.
The normalization on the right is the full-cube measure, including the slice mass. -/
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions
namespace Fourier.Balance
variable {k : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι]

def lin (b : Fin k → ℝ) (t : ι → ℝ) (p : State k ι) := first b p + last k t p

omit [DecidableEq ι] in
theorem lin_neg (b : Fin k → ℝ) (t : ι → ℝ) (p : State k ι) :
    lin b t (negAll p) = -lin b t p := by
  simp only [negAll,lin,first,last,form,Pi.add_apply,Pi.one_apply,bit_add,bit_one,
    mul_neg,mul_one,sum_neg_distrib,neg_add]

theorem lin_sq [Nonempty (Slice k)] (hk : 2 ≤ k) (b : Fin k → ℝ) (t : ι → ℝ) :
    (𝔼 p, |lin b t p|^2) = (k:ℝ)/(k-1 : ℝ) * centered b + ∑ i, t i ^ 2 := by
  simp only [lin,sq_abs,add_sq,expect_add_distrib,mul_assoc,← mul_expect,
    mixed_zero,first_sq hk,last_sq,mul_zero,add_zero]

theorem lin_ener [Nonempty (Slice k)] (hk : 2 ≤ k) (b : Fin k → ℝ) (t : ι → ℝ) :
    (𝔼 p, lin b t p * (lap k ι).op (lin b t) p) =
      2*k*((k:ℝ)/(k-1 : ℝ) * centered b) + 2*((k:ℝ)-1)*(∑ i, t i ^ 2) := by
  have e (p) : lin b t p * (lap k ι).op (lin b t) p =
      2*k*(first b p)^2 + 2*((k:ℝ)-1)*(last k t p)^2 +
        (2*k+2*((k:ℝ)-1))*(first b p*last k t p) := by
    unfold lin
    rw [(lap k ι).add,first_mode b p,last_mode t p]
    ring
  simp only [e,expect_add_distrib,← mul_expect,mixed_zero,first_sq hk,last_sq,mul_zero,add_zero]

theorem homogeneous [Nonempty (Slice k)] (hk : 2 ≤ k) (he : k%2=0)
    (b : Fin k → ℝ) (t : ι → ℝ) :
    Real.sqrt (((k:ℝ)*(k-2)/(2*(k-1)^2)) * centered b + (∑ i,t i^2)/2) ≤
    𝔼 p, |lin b t p| := by
  have h := (even_gap hk he (fun p => |lin b t p|) (fun p => by
    rw [lin_neg,abs_neg])).trans (contract hk (lin b t))
  rw [lin_sq hk,lin_ener hk] at h
  apply (Real.sqrt_le_left (expect_nonneg fun _ _ => abs_nonneg _)).mpr
  have hp : (k:ℝ)-1 ≠ 0 := by linarith only [show (2:ℝ) ≤ k by exact_mod_cast hk]
  have eq (V T : ℝ) : rate k * ((k:ℝ)*(k-2)/(2*(k-1)^2)*V + T/2) =
      rate k * ((k:ℝ)/(k-1)*V+T) - (2*k*((k:ℝ)/(k-1)*V) + 2*((k:ℝ)-1)*T) := by
    unfold rate
    field_simp
    ring
  apply le_of_mul_le_mul_left _ (rate_pos hk)
  rw [eq]
  linarith only [h]

omit [DecidableEq ι] [Fintype ι] in
theorem neg_inv : Function.Involutive (negAll (k := k) (ι := ι)) := by
  intro p
  have h : ∀ x : ZMod 2, x+1+1=x := by decide
  refine Prod.ext (Subtype.ext ?_) ?_ <;> funext i <;> exact h _

theorem translate (b : Fin k → ℝ) (t : ι → ℝ) (s : ℝ) :
    (𝔼 p, |lin b (fun j => Option.elim j s t) p|) =
      𝔼 p : State k ι, |s + form b p.1.val + form t p.2| := by
  let e : State k (Option ι) ≃ ZMod 2 × State k ι :=
    ((Equiv.prodCongr (Equiv.refl _) Equiv.piOptionEquivProd).trans
      (Equiv.prodAssoc _ _ _).symm).trans
      ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  let v (r : ZMod 2 × State k ι) := |s * bit r.1 + lin b t r.2|
  refine Eq.trans (Fintype.expect_equiv e _ v ?_) ?_
  · intro p
    change |form b p.1.val + form (fun j => Option.elim j s t) p.2| =
      |s * bit (p.2 none) + (form b p.1.val + form t (fun j => p.2 (some j)))|
    unfold form
    rw [Fintype.sum_option]
    simp only [Option.elim]
    ring_nf
  · rw [← univ_product_univ,expect_product]
    have h (r : ZMod 2) : (𝔼 p, v (r,p)) =
        𝔼 p : State k ι, |s + form b p.1.val + form t p.2| := by
      rcases bit_cases r with hr|hr
      · simp only [v,hr,mul_one,lin,first,last,add_assoc]
      · apply Fintype.expect_equiv neg_inv.toPerm
        intro p
        change |s * bit r + lin b t p| = |s + form b (negAll p).1.val + form t (negAll p).2|
        rw [add_assoc]
        change _ = |s + lin b t (negAll p)|
        rw [lin_neg,hr,← abs_neg (s * -1 + _)]
        congr 1
        ring
    simp only [h,Fintype.expect_const]

theorem lifted [Nonempty (Slice k)] (hk : 2 ≤ k) (he : k%2=0)
    (b : Fin k → ℝ) (t : ι → ℝ) (s : ℝ) :
    Real.sqrt (((k:ℝ)*(k-2)/(2*(k-1)^2)) * centered b + ((∑ i,t i^2)+s^2)/2) ≤
    𝔼 p : State k ι, |s + form b p.1.val + form t p.2| := by
  have h := homogeneous hk he b (fun j => Option.elim j s t)
  rw [translate, Fintype.sum_option] at h
  simp only [Option.elim] at h
  rw [add_comm (∑ i,t i^2)]
  exact h

theorem weighted (g : Cube (Fin k) → ℝ) :
    (𝔼 x, if Blocks.signedSum x = 0 then g x else 0) =
      (𝔼 x : Cube (Fin k), if Blocks.signedSum x = 0 then (1:ℝ) else 0) *
        𝔼 y : Slice k, g y.val := by
  have hs (f : Cube (Fin k) → ℝ) :
      (∑ x, if Blocks.signedSum x = 0 then f x else 0) = ∑ y : Slice k, f y.val := by
    rw [← sum_filter]
    exact sum_subtype _ (by simp) f
  simp only [Fintype.expect_eq_sum_div_card,hs g,hs (fun _ => 1),sum_const,card_univ,nsmul_eq_mul,mul_one]
  by_cases h : Nonempty (Slice k)
  · have he : (Fintype.card (Slice k) : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := Slice k)).ne'
    field_simp
  · have hempty := not_nonempty_iff.mp h
    simp

theorem balanced {k n : ℕ} (hk : 2 ≤ k) (he : k % 2 = 0)
    (b : Fin k → ℝ) (t : Fin n → ℝ) (s : ℝ) :
    (𝔼 x : Cube (Fin k), if Blocks.signedSum x = 0 then (1:ℝ) else 0) *
      Real.sqrt (((k:ℝ)*(k-2)/(2*(k-1)^2)) * ((∑ i, b i^2) - (∑ i,b i)^2/k) +
        ((∑ i,t i^2)+s^2)/2) ≤
    𝔼 x : Cube (Fin k) × Cube (Fin n),
      if Blocks.signedSum x.1 = 0 then |s + form b x.1 + form t x.2| else 0 := by
  let g := fun x : Cube (Fin k) => 𝔼 y, |s + form b x + form t y|
  have e : (𝔼 x : Cube (Fin k) × Cube (Fin n),
      if Blocks.signedSum x.1 = 0 then |s + form b x.1 + form t x.2| else 0) =
      (𝔼 x : Cube (Fin k), if Blocks.signedSum x = 0 then g x else 0) := by
    rw [← univ_product_univ,expect_product]
    apply expect_congr rfl
    intro x _
    by_cases h : Blocks.signedSum x = 0 <;> simp [h,g]
  rw [e,weighted g]
  by_cases h : Nonempty (Slice k)
  · apply mul_le_mul_of_nonneg_left _ (expect_nonneg fun x _ => by split <;> norm_num)
    have hh := lifted hk he b t s
    rw [← univ_product_univ,expect_product] at hh
    exact hh
  · have hz (x : Cube (Fin k)) : Blocks.signedSum x ≠ 0 := fun hx => h ⟨⟨x,hx⟩⟩
    simp [hz]

end Fourier.Balance
