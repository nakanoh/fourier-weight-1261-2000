module
public import Fourier.Phase2.Grid
public import Fourier.Phase2.Trig
import all Fourier.Phase2.Trig

/-! Directed rounding of the scaled Taylor remainder at an arbitrary grid tick. -/

namespace Fourier.Grid
open Fourier.Trig

private theorem round_up (a b d : ℕ) (x : ℝ) (hd : 0 < d)
    (he : x * d = ((a : ℝ) - b) * scale) :
    x ≤ (((a-b)*scale/d+1 : ℕ) : ℝ) := by
  have hsub : (a : ℝ) - b ≤ ((a-b : ℕ) : ℝ) := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show a ≤ a-b+b by omega)
  have hl : (a-b)*scale < ((a-b)*scale/d+1)*d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < d by exact_mod_cast hd)
  rw [he]
  apply (mul_le_mul_of_nonneg_right hsub (Nat.cast_nonneg (α := ℝ) scale)).trans
  exact_mod_cast hl.le

set_option maxHeartbeats 3000000 in
private theorem loss18_bound (t : ℕ) :
    (1 - cosSeries 9 (314159265360 / 100000000000 * t / 16000)) *
      10000000000 ≤ (loss18 (t * 314159265360) : ℝ) := by
  unfold loss18
  apply round_up _ _ _ _ (by unfold denom; positivity)
  norm_num [cosSeries, term, denom, scale]
  ring

set_option maxHeartbeats 3000000 in
private theorem loss12_bound (t : ℕ) :
    (1 - -cosSeries 6 (314159265358 / 100000000000 * t / 16000)) *
      10000000000 ≤ (loss12 (t * 314159265358) : ℝ) := by
  unfold loss12
  apply round_up _ _ _ _ (by unfold denom; positivity)
  norm_num [cosSeries, term, denom, scale]
  ring

/-- The same integer rounding rule applies to every folded frequency. -/
public theorem loss_real (n : ℕ) :
    (1 - Fourier.Trig.tickLower n) * 10000000000 ≤ (loss n : ℝ) := by
  unfold tickLower loss folded
  dsimp only
  split
  · exact loss18_bound _
  · exact loss12_bound _

end Fourier.Grid
