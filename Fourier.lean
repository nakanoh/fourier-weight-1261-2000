module
public import Fourier.Phase1.Complete
public import Fourier.Phase3.Complete

/-! The real Fourier weight bound for every affine threshold function. -/
public section
namespace Books.AnalysisOfBooleanFunctions

theorem goal1261 : Goal1261 :=
  Fourier.reduce_to_two_estimates Fourier.slice_control Fourier.product_control

theorem degree_1_weight_1261_2000 {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (hf : IsLTF f) :
    1261 / 2000 ≤ fourierWeightLE 1 f := goal1261 f hf

end Books.AnalysisOfBooleanFunctions
