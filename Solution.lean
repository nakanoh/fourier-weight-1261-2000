module

public import Fourier

/-! Proofs of the comparison statements from the verified library. -/
@[expose] public section

namespace Books.AnalysisOfBooleanFunctions

namespace Palomar

theorem goal1261 : Goal1261 := by
  exact Books.AnalysisOfBooleanFunctions.goal1261

theorem degree_1_weight_1261_2000 {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) (hf : IsLTF f) :
    1261 / 2000 ≤ fourierWeightLE 1 f := by
  exact Books.AnalysisOfBooleanFunctions.degree_1_weight_1261_2000 f hf

end Palomar
end Books.AnalysisOfBooleanFunctions
