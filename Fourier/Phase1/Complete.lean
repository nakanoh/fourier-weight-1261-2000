module
public import Fourier.Reduction
public import Fourier.Phase1.OneHeavy
public import Fourier.Phase1.TwoHeavy
public import Fourier.Phase1.MatchRows
public import Fourier.Phase1.Balance

@[expose] public section
noncomputable section
namespace Fourier
open Books.AnalysisOfBooleanFunctions Blocks Cert

theorem balanced_bound : BalancedBound := Balance.balanced

theorem all_ties {m : ℕ} (a : Fin m → ℝ) (ha : ∑ i,a i^2 = 1)
    {r : Row} (hr : r ∈ rows) (hm : r.h+r.k ≤ m) : TieBound a r := by
  have types : rows.all (fun t =>
      decide (t.k = 2 ∨ t.e = -1 ∨ t.h = 0 ∨ 0 < t.e ∨ t.e = -2)) = true := by decide +kernel
  have ht : r.k = 2 ∨ r.e = -1 ∨ r.h = 0 ∨ 0 < r.e ∨ r.e = -2 :=
    of_decide_eq_true (List.all_eq_true.mp types r hr)
  rcases ht with h|h|h|h|h
  · exact (tie_iff a hm hr (heavy_moment hm hr)).mp (two_slice a hm hr h)
  · exact one_heavy_tie balanced_bound hr h a hm ha
  · exact zero_tie balanced_bound hr h a hm ha
  · refine ellipse_to_tie hr (.inl h) a hm ha ?_
    intro n b c t
    rw [factor,ite_eq_right (show r.e ≠ -1 by omega),mul_one]
    exact Match.positive b c t r hr rfl rfl h
  · exact two_heavy_tie balanced_bound hr h a hm ha

theorem slice_control : SliceControl := by
  intro m a hm ha _ _ _ _ _ _ r hr _ _
  exact all_ties a ha hr ((row_length hr).trans hm)

theorem reduce_to_products (hd : ProductControl) : Goal1261 :=
  reduce_to_two_estimates slice_control hd
end Fourier
