module
public import Fourier.Phase1.TieMass

@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions
namespace Fourier.Blocks
open Projection

def BalancedBound : Prop :=
  ∀ {k n : ℕ}, 2 ≤ k → k%2 = 0 → ∀ (b : Fin k → ℝ) (t : Fin n → ℝ) (s : ℝ),
    (𝔼 x : Cube (Fin k), if signedSum x = 0 then (1:ℝ) else 0) *
      Real.sqrt (((k:ℝ)*(k-2)/(2*(k-1)^2)) * ((∑ i, b i^2) - (∑ i,b i)^2/k) +
        ((∑ i,t i^2)+s^2)/2) ≤
    𝔼 x : Cube (Fin k) × Cube (Fin n),
      if signedSum x.1 = 0 then |s + form b x.1 + form t x.2| else 0

end Fourier.Blocks
