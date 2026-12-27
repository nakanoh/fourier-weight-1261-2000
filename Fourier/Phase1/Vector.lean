module
public import Fourier.Phase1.BlocksReal
public import Fourier.Phase1.Normalize

@[expose] public section
noncomputable section
namespace Fourier.Blocks

/-- A block direction with h twos, k ones, and a zero tail. -/
def vector (r : Row) (m : ℕ) (i : Fin m) : ℝ :=
  if i.val < r.h then 2 else if i.val < r.h + r.k then 1 else 0

end Fourier.Blocks
