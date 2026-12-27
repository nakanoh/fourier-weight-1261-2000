module
public import Fourier.Phase1.Residual
public import Mathlib.Algebra.BigOperators.Fin

/-! Signed first moment on a fixed level of the cube. -/
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions
namespace Fourier.Blocks
variable {k n : ℕ}

def level (w : ℝ) (y : Cube (Fin k)) : ℝ := if 2*w + signedSum y = 0 then 1 else 0

theorem level_corr (hk : 0 < k) (w : ℝ) (i : Fin k) :
    corr (level w) i =
      (𝔼 y : Cube (Fin k), level w y) * (-2*w)/k := by
  let u := fun _ : Fin k => (1:ℝ)
  let G := fun v _ : ℝ => if 2*w+v = 0 then (1:ℝ) else 0
  have hu (x) : form u x = signedSum x := by simp [u,form,signedSum]
  have hg : (level w : Cube (Fin k) → ℝ) = (fun x => G (form u x) (form u x)) := by
    funext x
    simp only [G,hu,level]
  have hs : (∑ j, u j) = (k:ℝ) := by simp [u]
  have hkp : 0 < (k:ℝ) := by exact_mod_cast hk
  have ht : (𝔼 y, level w y * form u y) = (𝔼 y : Cube (Fin k), level w y) * (-2*w) := by
    rw [expect_mul]
    apply expect_congr rfl
    intro y _
    rw [hu,level]
    split
    · rename_i h
      rw [one_mul,one_mul]
      linarith only [h]
    · simp
  rw [hg] at ht ⊢
  apply same_corr u u G i u (by rw [hs]; exact hkp) (fun _ _ => ⟨rfl,rfl⟩)
  rw [hs,mul_div_cancel₀ _ hkp.ne',ht]

theorem tail_centered (t : Fin n → ℝ) : (𝔼 z, form t z) = 0 := by
  let f := fun _ : Cube (Fin n) => (1:ℝ)
  have ht (i : Fin n) : corr f i = 0 :=
    outside_corr (fun _ => 0) (fun _ => 0) (fun _ _ => 1) i rfl rfl
  have e := dual_identity f t
  simp only [ht, mul_zero, sum_const_zero] at e
  simpa [f] using e.symm

theorem level_abs (hk : 0 < k) (w s : ℝ) (c : Fin k → ℝ) (t : Fin n → ℝ) :
    (𝔼 y : Cube (Fin k), level w y) * |s-2*w*(∑ i,c i)/k| ≤
      𝔼 y, if 2*w + signedSum y = 0 then 𝔼 z, |s + form c y + form t z| else 0 := by
  have hp : 0 ≤ 𝔼 y : Cube (Fin k), level w y := by
    apply expect_nonneg
    intro y _
    unfold level
    split <;> norm_num
  have hform := dual_identity (level w) c
  simp only [level_corr hk, ← sum_mul] at hform
  have he : (𝔼 y : Cube (Fin k), level w y) * (s-2*w*(∑ i,c i)/k) =
      (𝔼 y, level w y * (s + form c y)) := by
    simp only [mul_add,expect_add_distrib,← expect_mul,← hform]
    ring
  rw [← abs_of_nonneg hp, ← abs_mul, he]
  apply le_trans (abs_expect_le _ _)
  apply expect_le_expect
  intro y _
  unfold level
  split
  · rw [one_mul]
    have h := abs_expect_le univ (fun z => s + form c y + form t z)
    rw [expect_add_distrib, Fintype.expect_const,tail_centered,add_zero] at h
    exact h
  · simp

theorem two_zero (b : Fin 2 → ℝ) (x : Cube (Fin 2)) (hx : signedSum x = 0) :
    (form b x)^2 = 2 * cen b := by
  simp [form,cen,signedSum,Fin.sum_univ_two] at hx ⊢
  rcases bit_cases (x 0) with h|h <;> rcases bit_cases (x 1) with h'|h' <;>
    rw [h,h'] at hx ⊢ <;> linarith only [hx]

theorem two_full (b : Fin 2 → ℝ) (x : Cube (Fin 2)) (hx : signedSum x ≠ 0) :
    form b x = signedSum x * (∑ i,b i)/2 := by
  simp [form,signedSum,Fin.sum_univ_two] at hx ⊢
  rcases bit_cases (x 0) with h|h <;> rcases bit_cases (x 1) with h'|h' <;>
    rw [h,h'] at hx ⊢ <;> first | ring1 | (exfalso; apply hx; norm_num)

end Fourier.Blocks
