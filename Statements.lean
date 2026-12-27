module
import all Fourier

#print Books.AnalysisOfBooleanFunctions.fourierCoeff
#print Books.AnalysisOfBooleanFunctions.fourierWeightLE
#print Books.AnalysisOfBooleanFunctions.IsLTF
#print Books.AnalysisOfBooleanFunctions.Goal1261
#check Books.AnalysisOfBooleanFunctions.weight_eq
#check Fourier.Khintchine.affine_half
#check Books.AnalysisOfBooleanFunctions.affine_regular
#check Fourier.PairCut.reduce_pair
#check Fourier.Quad.prefix4
#check Fourier.Projection.project
#check Fourier.Blocks.rows_ok
#check Fourier.Blocks.block_threshold
#check Fourier.Blocks.vector_F
#check Fourier.Blocks.signed_block
#check Fourier.Blocks.two_cut
#check Fourier.Blocks.equal_iff
#check Fourier.Poly.polynomial_bound
#check Fourier.Nearest.bounded_label
#check Fourier.BoxBound.first_leaf
#check Fourier.Cert.size_certificate
#check Fourier.Cert.leaf_count
#check Fourier.Cert.certificate_tally
#check Fourier.Cert.histogram
#check Fourier.Cert.frequency_count
#check Fourier.Cert.arithmetic_ok
#print Fourier.Blocks.TieBound
#print Fourier.BoxBound.Remaining
#print Fourier.Cert.unverified
#print Fourier.SliceControl
#print Fourier.ProductControl
#check Fourier.reduce_to_two_estimates

#check Fourier.Balance.even_gap
#check Fourier.Balance.balanced
#check Fourier.Omit.omit_two
#check Fourier.Omit.shifted
#check Fourier.Blocks.shift_radius
#check Fourier.Blocks.one_heavy_tie
#check Fourier.Blocks.zero_tie
#check Fourier.Match.positive
#check Fourier.Blocks.two_heavy_tie
#check Fourier.all_ties
#check Fourier.slice_control
#check Fourier.Trig.prod_small
#check Fourier.BoxBound.sharp_product
#check Fourier.Sharp.sharp_box
#check Fourier.Sharp.bound_sound
#check Fourier.Trig.score_cauchy
#check Fourier.Cap.upper_sound
#check Fourier.Window.sound
#check Fourier.Radial.sound
#check Fourier.Batch.sweep_sound
#check Fourier.Batch.near_sound
#check Fourier.Batch.batch_sound
#check Fourier.Batch.gathered
#check Fourier.Batch.every_item
#check Fourier.Batch.gather_sound
#check Fourier.product_control
#check Books.AnalysisOfBooleanFunctions.goal1261
#check Books.AnalysisOfBooleanFunctions.degree_1_weight_1261_2000
#print Books.AnalysisOfBooleanFunctions.goal1261
#print Books.AnalysisOfBooleanFunctions.degree_1_weight_1261_2000
#print axioms Fourier.all_ties
#print axioms Fourier.slice_control
#print axioms Fourier.Batch.batch_sound
#print axioms Fourier.Batch.gathered
#print axioms Fourier.product_control
#print axioms Fourier.reduce_to_two_estimates
#print axioms Books.AnalysisOfBooleanFunctions.Goal1261
#print axioms Books.AnalysisOfBooleanFunctions.goal1261
#print axioms Books.AnalysisOfBooleanFunctions.degree_1_weight_1261_2000

open Books.AnalysisOfBooleanFunctions in
#check (degree_1_weight_1261_2000 :
  ∀ {n : ℕ} (f : (Fin n → ZMod 2) → ℝ), IsLTF f → (1261 : ℝ) / 2000 ≤ fourierWeightLE 1 f)

-- Type-check the result using only the real affine expression and the two moments.
open scoped BigOperators in
open Books.AnalysisOfBooleanFunctions in
#check (show ∀ (n : ℕ) (f : (Fin n → ZMod 2) → ℝ),
    (∃ (c : ℝ) (a : Fin n → ℝ), ∀ x, f x =
      if 0 ≤ c + ∑ i, a i * (-1) ^ (x i).val then 1 else -1) →
    (1261 : ℝ) / 2000 ≤ (𝔼 x, f x)^2 + ∑ i, (𝔼 x, f x * (-1 : ℝ) ^ (x i).val)^2 from by
  intro n f hf
  rw [← weight_eq f]
  exact goal1261 f hf)
