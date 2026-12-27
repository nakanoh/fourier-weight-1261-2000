module
public import Fourier.Phase1.Equal
public import Fourier.Phase1.OmitShift

/-! Justification of the reconstructed negative-one row, including root rounding. -/
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions
namespace Fourier.Blocks
open Real
variable {k n m : ℕ} {r : Row}

theorem one_shift (hb : BalancedBound) (hk : 6 ≤ k) (he : k%2=0)
    (b : Fin 1 → ℝ) (c : Fin k → ℝ) (t : Fin n → ℝ) :
    (mass 1 k : ℝ) * √((Omit.alpha k ^2 * cen c +
      ((k:ℝ)-2)/k*(contrast b c)^2 + ∑ i,t i^2)/2) ≤ tied b c t := by
  rw [← tie_mass _ _ he,onTie,expect_mul]
  apply expect_le_expect
  intro x _
  have hs : 2 * bit (x 0 + 1) = -(2*signedSum x) := by
    simp [signedSum,bit_add]
  have eq : (form b x + 2 * bit (x 0 + 1) * (∑ i,c i) / k)^2 = (contrast b c)^2 := by
    rw [hs]
    simp [form,signedSum,contrast]
    rcases bit_cases (x 0) with h|h <;> rw [h] <;> ring
  have h := Omit.shifted hb hk he c t (form b x) (x 0+1)
  rw [eq, hs] at h
  have p (y : Cube (Fin k)) : signedSum y = -(2*signedSum x) ↔
      2*signedSum x + signedSum y = 0 := by constructor <;> intro hp <;> linarith
  simp only [p] at h
  exact h

theorem one_heavy_tie (hb : BalancedBound) (hr : r ∈ rows) (he : r.e = -1)
    (a : Fin m → ℝ) (hm : r.h+r.k ≤ m) (ha : ∑ i,a i^2 = 1) : TieBound a r := by
  obtain ⟨hh,hk,hp,hmom⟩ := minus_one_data hr he
  have heven := (row_parameters hr).2.1
  refine ellipse_to_tie hr (Or.inr he) a hm ha ?_
  rw [hmom,factor,ite_eq_left he,hh]
  intro q b c t
  refine le_trans ?_ (one_shift hb hk heven b c t)
  rw [← sqrt_sq (mass_pos 1 r.k),← sqrt_mul (sq_nonneg _)]
  apply sqrt_le_sqrt
  rw [Real.sq_sqrt (sq_nonneg _),transverse,cen_one,zero_add]
  have h1 := mul_le_mul_of_nonneg_right (shift_radius hr he) (cen_nonneg c)
  have h2 := mul_le_mul_of_nonneg_right hp (sum_nonneg (s := univ) fun i _ => sq_nonneg (t i))
  linarith only [h1,h2]

end Fourier.Blocks
