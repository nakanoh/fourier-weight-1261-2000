module
public import Fourier.Phase2.Verified
public import Fourier.Phase3.Regular
public import Fourier.Phase1.Normalize

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators
namespace Books.AnalysisOfBooleanFunctions

theorem regular_sign {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (g : Cube ι → ℝ)
    (hr' : 0 < ∑ i, a i ^ 2)
    (hb : ∀ i, |a i| ≤ 5/42 * Real.sqrt (∑ j, a j ^ 2))
    (he : ∀ x, g x * form a x = |form a x|) :
    1261 / 2000 < ∑ i, corr g i ^ 2 := by
  let r := Real.sqrt (∑ i, a i ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hr'
  let e := (Fintype.equivFin ι).symm
  let b := fun i => |a (e i)| / r
  let ρ := relabel a e
  have hf (x) : form b x = form a (ρ x) / r := by
    rw [show ρ = relabel a e from rfl, ← relabel_form, form, form, sum_div]
    exact sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _
  have hn : ∑ i, b i ^ 2 = 1 := by
    have hsq : r^2 = ∑ i, a i ^ 2 := Real.sq_sqrt hr'.le
    simp only [b, div_pow, sq_abs, ← sum_div]
    rw [e.sum_comp (fun i => a i ^ 2), ← hsq, div_self (pow_ne_zero 2 hr.ne')]
  have hlo := Fourier.Regular.regular_bound Fourier.Poly.verified b hn
    (fun i => div_nonneg (abs_nonneg _) hr.le) (fun i => (div_le_iff₀ hr).mpr (hb _))
  have hhi := F_le_sqrt b (g ∘ ρ) hn (fun x => by
    rw [hf, Function.comp_apply, ← mul_div_assoc, he, abs_div, abs_of_pos hr])
  rw [← relabel_weight a e g]
  exact (Real.sqrt_lt_sqrt_iff (by norm_num : (0:ℝ) ≤ 1261/2000)).mp (hlo.trans_le hhi)

/-- A dimension-independent subcase of the requested bound. Zero margins are allowed. -/
theorem affine_regular {n : ℕ} (f : Cube (Fin n) → ℝ) (c : ℝ) (a : Fin n → ℝ)
    (hf : ∀ x, f x = if 0 ≤ c + ∑ i, a i * (-1 : ℝ) ^ (x i).val then 1 else -1)
    (hc : |c| ≤ 5/42 * Real.sqrt (c^2 + ∑ i, a i^2))
    (ha : ∀ i, |a i| ≤ 5/42 * Real.sqrt (c^2 + ∑ j, a j^2)) :
    1261 / 2000 < fourierWeightLE 1 f := by
  let v : Option (Fin n) → ℝ := fun i => Option.elim i c a
  have hv : ∑ i, v i ^ 2 = c^2 + ∑ i, a i ^ 2 := by rw [Fintype.sum_option]; rfl
  rcases lt_or_eq_of_le (sum_nonneg (s := univ) (fun i _ => sq_nonneg (v i))) with hpos|hz
  · rw [← lift_weight]
    refine regular_sign v (liftSign f) hpos (fun i => ?_) (fun x => ?_)
    · rw [hv]
      cases i with
      | none => exact hc
      | some i => exact ha i
    · have hx : form v x = bit (x none) * (c + form a (twist x)) := by
        simp only [form, Fintype.sum_option, v, Option.elim, twist, bit_add]
        simp only [← mul_assoc, ← Finset.sum_mul]
        rcases bit_cases (x none) with r|r <;> rw [r] <;> ring
      have hsg : f (twist x) = if 0 ≤ c + form a (twist x) then 1 else -1 := hf _
      rw [hx, abs_mul, bit_abs, one_mul, liftSign, mul_mul_mul_comm, bit_mul, one_mul, hsg]
      split
      · rename_i h
        simp [abs_of_nonneg h]
      · rename_i h
        simp [abs_of_neg (lt_of_not_ge h)]
  · have hv0 := (sum_sq_eq_zero_iff univ v).mp hz.symm
    have hc0 : c = 0 := hv0 none (mem_univ _)
    have ha0 (i) : a i = 0 := hv0 (some i) (mem_univ _)
    have h1 (x) : f x = 1 := by simp [hf, hc0, ha0]
    rw [weight_eq]
    have hE : (𝔼 x, f x) = 1 := by simp only [h1, Fintype.expect_const]
    rw [hE]
    exact lt_of_lt_of_le (by norm_num : (1261:ℝ)/2000 < 1^2)
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))

end Books.AnalysisOfBooleanFunctions
