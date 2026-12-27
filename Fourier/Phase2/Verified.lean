module
public import Fourier.Phase2.Endpoints
public import Fourier.Phase2.LossReal
public import Fourier.Phase2.Minorant
public import Fourier.Phase2.Unpack

public section
namespace Fourier.Poly

/-- The seven uploaded minorants, for all real arguments. -/
theorem verified : Minorants :=
  minorants_of_checks Grid.loss_real Grid.unpack Grid.endpoints

theorem polynomial_bound (n : ℕ) (hn : n < 7) (y : ℝ) :
    series (Cert.coeffs n) 1 y ≤ |y| + 6 / 10000000 :=
  verified n hn y

end Fourier.Poly
