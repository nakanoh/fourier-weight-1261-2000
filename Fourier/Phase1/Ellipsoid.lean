module
public import Fourier.Phase1.BlockProjection
public import Fourier.Phase1.BlockMoment

/-! The ellipsoid branch of the threshold calculation. The distributional lower
bound on the tie set is an explicit hypothesis. No normalization by the length
of the residual is needed, so the scalar argument also covers a zero residual. -/
public section
open scoped BigOperators
open Books.AnalysisOfBooleanFunctions
namespace Fourier.Blocks
open Fourier.Projection

/-- Eliminate a linear bias from an ellipsoidal lower bound, in the original units.
The contrast component is x and the norm of the remaining components is y. -/
theorem ellipsoid_scalar {E R B L x y : ℝ} (he : 0 ≤ E)
    (hsep : E + B^2 < R) (hn : L^2 = x^2 + y^2) :
    L * Real.sqrt (E * (1 - B^2 / (R-E))) + B*x ≤
      Real.sqrt (E*y^2 + R*x^2) := by
  let S := Real.sqrt (E * (1 - B^2 / (R-E)))
  have hd : 0 < R-E := by linarith only [hsep, sq_nonneg B]
  have hk : 0 < R-E-B^2 := by linarith only [hsep]
  have hp : 0 ≤ 1 - B^2 / (R-E) :=
    sub_nonneg.mpr ((div_le_one hd).mpr (by linarith only [hsep]))
  have hs : S^2 * (R-E) * L^2 = E * (R-E-B^2) * (x^2 + y^2) := by
    rw [hn]
    congr 1
    unfold S
    rw [Real.sq_sqrt (mul_nonneg he hp), mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hd.ne']
  apply Real.le_sqrt_of_sq_le
  change (L*S+B*x)^2 ≤ _
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hk
  calc
    0 ≤ ((R-E-B^2)*x - S*L*B)^2 := sq_nonneg _
    _ = (R-E-B^2) * (E*y^2 + R*x^2 - (L*S+B*x)^2) := by linarith only [hs]

/-- Extract strict separation and the score formula from the checked rows. -/
theorem ellipsoid_parameters {r : Row} (hr : r ∈ rows) (he : 0 < r.e ∨ r.e = -1) :
    0 < r.h ∧ 0 < r.k ∧ 0 < (r.d : ℝ) ∧
    0 < (r.ellSq : ℝ) ∧ 0 ≤ (r.biasSq : ℝ) ∧
    (r.ellSq : ℝ) + r.biasSq < r.radiusSq ∧
    (r.scoreSq : ℝ) = (r.ellSq : ℝ) * (1 - r.biasSq / ((r.radiusSq : ℝ)-r.ellSq)) := by
  have h0 : r.e ≠ 0 := by omega
  have h2 : r.e ≠ -2 := by omega
  have h := row_branch hr
  unfold Row.branch at h
  have hh : r.h ≠ 0 := by
    intro hz
    rw [ite_eq_left hz] at h
    exact h0 (of_decide_eq_true h).1
  rw [ite_eq_right hh, ite_eq_right h0, ite_eq_right h2] at h
  unfold Row.ellCheck at h
  obtain ⟨hE, hs⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have hd := (Rat.cast_lt (K := ℝ)).mpr (row_parameters hr).2.2.2
  push_cast at hd
  have hd' := lt_of_le_of_lt (sq_nonneg _) hd
  refine ⟨Nat.pos_of_ne_zero hh, lt_of_lt_of_le (by decide) (row_parameters hr).1,
    hd', Rat.cast_pos.mpr hE, ?_, ?_, ?_⟩
  · unfold Row.biasSq
    push_cast
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (sq_nonneg _)) hd'.le
  · have h' := (Rat.cast_lt (K := ℝ)).mpr hs
    push_cast at h'
    exact h'
  · rw [Row.scoreSq, ite_eq_right hh, ite_eq_right h0, ite_eq_right h2]
    push_cast
    rfl

theorem ellipsoid_score {r : Row} (hr : r ∈ rows) (he : 0 < r.e ∨ r.e = -1)
    {L x y bias tie : ℝ} (hn : L^2 = x^2+y^2)
    (hb : bias ≤ Real.sqrt r.biasSq * |x|)
    (ht : Real.sqrt ((r.ellSq : ℝ)*y^2 + (r.radiusSq : ℝ)*x^2) ≤ tie) :
    L * Real.sqrt r.scoreSq + bias ≤ tie := by
  obtain ⟨_, _, _, hE, hB, hs, heq⟩ := ellipsoid_parameters hr he
  have hk : (r.ellSq : ℝ) + (Real.sqrt r.biasSq)^2 < r.radiusSq := by
    rw [Real.sq_sqrt hB]
    exact hs
  have h := ellipsoid_scalar (x := |x|) (y := y) (L := L) hE.le hk
    (by rw [sq_abs, hn])
  rw [sq_abs, Real.sq_sqrt hB, ← heq] at h
  exact (add_le_add_right hb _).trans (h.trans ht)

/-- Application to the actual block projection. The component decomposition,
the upper estimate on the signed loss, and the tie-set estimate remain inputs. -/
theorem slice_of_ellipsoid {m : ℕ} {r : Row} (a : Fin m → ℝ) (hr : r ∈ rows)
    (he : 0 < r.e ∨ r.e = -1) {x y : ℝ}
    (hn : 1 - (pair a (vector r m))^2 / r.d = x^2+y^2)
    (hb : pair a (vector r m) / r.d * F (vector r m) -
      (𝔼 s, signZero (form (vector r m) s) * form a s) ≤ Real.sqrt r.biasSq * |x|)
    (ht : Real.sqrt ((r.ellSq : ℝ)*y^2 + (r.radiusSq : ℝ)*x^2) ≤
      𝔼 s, if form (vector r m) s = 0 then |form a s| else 0) :
    SliceEstimate a r := by
  have h := ellipsoid_score (L := Real.sqrt (1 - (pair a (vector r m))^2 / r.d)) hr he
    (by rw [hn, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]) hb ht
  unfold SliceEstimate
  dsimp only
  linarith only [h]

/-- A direct bias bound in terms of the heavy and light block sums P and Q.
The equality for x² asserts that x is the contrast component. -/
theorem ellipsoid_bias {r : Row} (hr : r ∈ rows) (he : 0 < r.e ∨ r.e = -1)
    {P Q x : ℝ}
    (hx : x^2 * (r.h * r.k * (r.d : ℝ)) = (2*r.h*Q-r.k*P)^2) :
    (2*P+Q) / r.d * r.F - (P * heavy r.h r.k + Q * light r.h r.k) ≤
    Real.sqrt r.biasSq * |x| := by
  obtain ⟨hh,hk,hd,_,hb,_⟩ := ellipsoid_parameters hr he
  have h1 : (0 : ℝ) < r.h := by exact_mod_cast hh
  have h2 : (0 : ℝ) < r.k := by exact_mod_cast hk
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  rw [mul_pow, sq_abs, Real.sq_sqrt hb]
  have eq : (2*P+Q) / r.d * r.F - (P * heavy r.h r.k + Q * light r.h r.k) =
      (2*r.h*Q-r.k*P)*((heavy r.h r.k : ℝ)-2*light r.h r.k) / r.d := by
    unfold Row.F
    push_cast
    field_simp
    unfold Row.d
    push_cast
    ring
  rw [eq, div_pow, mul_pow, ← hx]
  unfold Row.biasSq
  push_cast
  exact le_of_eq (by field_simp)

/-- In the ellipsoid cases it suffices to supply the signed block correlations,
the residual decomposition and the distributional tie bound. -/
theorem slice_of_block_sums {m : ℕ} {r : Row} (a : Fin m → ℝ) (hr : r ∈ rows)
    (he : 0 < r.e ∨ r.e = -1) (hm : r.h+r.k ≤ m) {P Q x y : ℝ}
    (hs : pair a (vector r m) = 2*P+Q)
    (hc : (𝔼 s, signZero (form (vector r m) s) * form a s) =
      P * heavy r.h r.k + Q * light r.h r.k)
    (hx : x^2 * (r.h * r.k * (r.d : ℝ)) = (2*r.h*Q-r.k*P)^2)
    (hn : 1 - (2*P+Q)^2 / r.d = x^2+y^2)
    (ht : Real.sqrt ((r.ellSq : ℝ)*y^2 + (r.radiusSq : ℝ)*x^2) ≤
      𝔼 s, if form (vector r m) s = 0 then |form a s| else 0) :
    SliceEstimate a r := by
  refine slice_of_ellipsoid a hr he (by rw [hs]; exact hn) ?_ ht
  rw [hs, vector_F hm hr, hc]
  exact ellipsoid_bias hr he hx

end Fourier.Blocks
