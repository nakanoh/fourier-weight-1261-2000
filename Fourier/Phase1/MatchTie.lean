module
public import Fourier.Phase1.Match
public import Fourier.Phase1.TieMass

/-! Transfer from fixed sums to the two-block tie set. -/
@[expose] public section
noncomputable section
namespace Fourier.Match
open Books.AnalysisOfBooleanFunctions Fourier.Blocks Finset
open scoped BigOperators

theorem commute4 {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
    (f : ι → κ → α → β → ℝ) :
    (𝔼 i, 𝔼 j, 𝔼 s, 𝔼 t, f i j s t) = 𝔼 s, 𝔼 t, 𝔼 i, 𝔼 j, f i j s t := by
  have h := expect_comm (univ : Finset (ι × κ)) (univ : Finset (α × β))
    (fun p q => f p.1 p.2 q.1 q.2)
  simp only [← univ_product_univ, expect_product] at h
  exact h

variable {h k n : ℕ}

lemma perm_expect (p : Perm n) (g : Cube (Fin n) → ℝ) :
    (𝔼 x, g (x ∘ p.symm)) = 𝔼 x, g x := by
  apply Fintype.expect_equiv (p.arrowCongr (Equiv.refl _))
  intro x
  rfl

lemma perm_sum (p : Perm n) (x : Cube (Fin n)) :
    signedSum (x ∘ p.symm) = signedSum x :=
  Equiv.sum_comp p.symm (fun i => bit (x i))

theorem onTie_le_tied (b : Fin h → ℝ) (c : Fin k → ℝ) (t : Fin n → ℝ) (f : ℝ → ℝ)
    (hf : ∀ x : Cube (Fin h), ∀ y : Cube (Fin k),
      2*signedSum x + signedSum y = 0 →
      f (signedSum x) ≤ 𝔼 σ : Perm h, 𝔼 τ : Perm k, 𝔼 z,
        |form b (x ∘ σ.symm) + form c (y ∘ τ.symm) + form t z|) :
    onTie h k f ≤ tied b c t := by
  let g := fun x y => if 2*signedSum x + signedSum y = 0 then
      𝔼 z, |form b x + form c y + form t z| else 0
  let u := fun x y (σ : Perm h) (τ : Perm k) => g (x ∘ σ.symm) (y ∘ τ.symm)
  refine le_trans (b := 𝔼 x, 𝔼 y, 𝔼 σ, 𝔼 τ, u x y σ τ) ?_ ?_
  · apply expect_le_expect
    intro x _
    apply expect_le_expect
    intro y _
    simp only [u,g,perm_sum]
    by_cases he : 2*signedSum x + signedSum y = 0
    · simp only [he,ite_true]
      exact hf x y he
    · simp [he]
  rw [commute4 u]
  have hh (σ : Perm h) (τ : Perm k) : (𝔼 x, 𝔼 y, u x y σ τ) = tied b c t := by
    rw [perm_expect σ (fun x => 𝔼 y, g x (y ∘ τ.symm))]
    apply expect_congr rfl
    intro x _
    exact perm_expect τ (g x)
  simp only [hh,Fintype.expect_const,le_refl]

theorem onTie_jensen (h k : ℕ) (x y z w : ℝ → ℝ) :
    Real.sqrt ((onTie h k x)^2 + (onTie h k y)^2 +
      (onTie h k z)^2 + (onTie h k w)^2) ≤
      onTie h k (fun i => Real.sqrt ((x i)^2 + (y i)^2 + (z i)^2 + (w i)^2)) := by
  let u := fun (f : ℝ → ℝ) (a : Cube (Fin h)) (b : Cube (Fin k)) =>
    if 2*signedSum a + signedSum b = 0 then f (signedSum a) else 0
  refine (jensen_prod (u x) (u y) (u z) (u w)).trans_eq ?_
  apply expect_congr rfl
  intro a _
  apply expect_congr rfl
  intro b _
  by_cases e : 2*signedSum a + signedSum b = 0 <;> simp [u,e]

theorem tied_lower (b : Fin h → ℝ) (c : Fin k → ℝ) (t : Fin n → ℝ) :
    onTie h k (fun a => Real.sqrt (
      ((((h:ℝ) - |a|)/(h-1)) * Real.sqrt (cen b)/2)^2 +
      ((((k:ℝ) - 2*|a|)/(k-1)) * Real.sqrt (cen c)/2)^2 +
      (Real.sqrt ((∑ i,t i^2)/2))^2 +
      (|a| * (((∑ i,b i)/h - 2*(∑ i,c i)/k)/Real.sqrt 2))^2)) ≤ tied b c t := by
  apply onTie_le_tied
  intro x y he
  refine le_trans ?_ (matched b c t x y)
  apply Real.sqrt_le_sqrt
  have hy : signedSum y = -(2*signedSum x) := by linarith only [he]
  have hv : 0 ≤ (∑ i,t i^2)/2 := by positivity
  rw [ratio, ratio, hy, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    div_pow,div_pow,mul_pow,mul_pow,Real.sq_sqrt (cen_nonneg b), Real.sq_sqrt (cen_nonneg c),
    Real.sq_sqrt hv,mul_pow,sq_abs,div_pow,div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold V cen
  exact le_of_eq (by ring)

end Fourier.Match
