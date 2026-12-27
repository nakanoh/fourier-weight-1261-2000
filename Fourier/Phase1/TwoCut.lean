module
public import Fourier.Phase1.Symmetry
public import Fourier.Phase1.TwoMoment

/-! For two light coordinates the tie value -signZero(X)/(2h+1) makes
the correlations parallel to the block vector. For equal weights zero works. -/
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions
namespace Fourier.Blocks
open Projection
variable {m : ℕ} {r : Row}

theorem parallel_dual (hm : r.h+r.k ≤ m) (hr : r ∈ rows)
    (G : ℝ → ℝ → ℝ) (hg : ∀ x y, 2*x+y ≠ 0 → G x y = signZero (2*x+y))
    (hh : (𝔼 x, G (form (H r m) x) (form (L r m) x) * form (H r m) x) =
      (r.h : ℝ) * (2 * ((r.F : ℝ) / r.d)))
    (a : Fin m → ℝ) :
    (𝔼 x, G (form (H r m) x) (form (L r m) x) * form a x) =
      pair a (vector r m) / r.d * F (vector r m) := by
  let g := fun x => G (form (H r m) x) (form (L r m) x)
  have ht : (𝔼 x, g x * form (vector r m) x) = (r.d : ℝ) * (r.F / (r.d : ℝ)) := by
    have hd := (Rat.cast_lt (K := ℝ)).mpr (row_parameters hr).2.2.2
    push_cast at hd
    rw [mul_div_cancel₀ _ ((sq_nonneg _).trans_lt hd).ne', ← vector_F hm hr]
    apply expect_congr rfl
    intro x _
    rw [split_form]
    unfold g
    by_cases h : 2 * form (H r m) x + form (L r m) x = 0
    · rw [h,mul_zero,abs_zero]
    rw [hg _ _ h, signZero, ite_eq_right h]
    split
    · rename_i hp
      rw [one_mul,abs_of_pos hp]
    · rename_i hp
      rw [neg_one_mul,abs_of_nonpos (le_of_not_gt hp)]
  rw [← dual_identity g, vector_F hm hr]
  have e (i : Fin m) : corr g i = vector r m i * (r.F / (r.d : ℝ)) :=
    parallel_corr hm hr G hh ht i
  simp only [e, ← mul_assoc, ← sum_mul, pair]
  ring

theorem two_slice (a : Fin m → ℝ) (hm : r.h+r.k ≤ m) (hr : r ∈ rows) (hk : r.k = 2) :
    SliceEstimate a r := by
  have hrow : rows.all (fun t => decide (t.k = 2 → t.scoreSq = 0)) = true := by
    decide +kernel
  have hzero : r.scoreSq = 0 := of_decide_eq_true (List.all_eq_true.mp hrow r hr) hk
  have hh := (block_dist r hm (fun x y => twoDual r x y * x)).trans (two_moment hr hk)
  have ep := parallel_dual hm hr (twoDual r) (fun x y h => ite_eq_right h) hh a
  unfold SliceEstimate
  simp only [hzero,Rat.cast_zero,Real.sqrt_zero,mul_zero,add_zero,← ep]
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro x _
  rw [split_form, twoDual]
  split
  · rename_i h
    rw [h]
    simp only [signZero, ite_true, zero_mul, zero_add]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_div,abs_neg,abs_of_pos (by positivity : (0:ℝ) < 2*r.h+1)]
    apply mul_le_of_le_one_left (abs_nonneg _)
    rw [div_le_iff₀ (by positivity),one_mul]
    split_ifs <;> norm_num
    positivity
  · simp

theorem equal_linear (a : Fin m → ℝ) (hm : r.h+r.k ≤ m) (hr : r ∈ rows)
    (hz : r.h = 0) :
    (𝔼 x, signZero (form (vector r m) x) * form a x) =
      pair a (vector r m) / r.d * F (vector r m) := by
  simp only [split_form]
  apply parallel_dual hm hr (fun x y => signZero (2*x+y)) (fun _ _ _ => rfl)
  have hh (x : Cube (Fin m)) : form (H r m) x = 0 := by simp [form, H, hz]
  simp [hh,hz]

theorem equal_iff (a : Fin m → ℝ) (hm : r.h+r.k ≤ m) (hr : r ∈ rows) (hz : r.h = 0) :
    SliceEstimate a r ↔
      Real.sqrt (1 - (pair a (vector r m))^2/r.d) * Real.sqrt r.scoreSq ≤
      𝔼 x, if form (vector r m) x = 0 then |form a x| else 0 := by
  simp only [SliceEstimate,equal_linear a hm hr hz, add_le_add_iff_left]

end Fourier.Blocks
