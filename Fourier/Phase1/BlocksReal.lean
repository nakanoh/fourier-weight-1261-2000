module
public import Fourier.Phase1.BlocksData
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Real meaning of the 309 numerical inequalities. The theorem concerns the
explicit block expressions only. It does not identify them with bounds for a
general threshold function.

Interpretation to be justified in a later module:
* Let X be the sum of h heavy signs and Y the sum of k light signs. Then
  p = mass h k counts 2X+Y=0 and m = moment h k weights each such outcome by
  |X|. The desired correlation factors are heavy h k and light h k.
* For h=0 use the centered balanced-slice bound with squared constant
  k(k-2)/(2(k-1)^2). For k=2 the score used here is zero.
* For h=2, e=-2, separate X=0 and |X|=2 on the tie set. The former yields
  the balanced bound times mass 0 k / 2, the latter asks for a contrast
  coefficient at least gap / sqrt(h*k*d), already net of the bias.
* For e>0 the two squared radii are R=m²d/(2hk) and E=e/10^10. The checks
  include 2 sqrt(E) ≤ min(p,(hp-m)/(h-1),(kp-2m)/(k-1)), skipping the
  middle term if h=1. For e=-1 the implementation uses an alternative
  expression. Condition on two omitted light indices and a balanced
  (k-2)-slice. Split the shifted scalar between the mean direction with
  squared factor (k-2)/k and the centered omitted-pair direction with
  squared factor 2/k. This suggests the centered norm coefficient
  p * (sqrt((k-2)(k-4)) + 2 sqrt(k-2)/k) / (sqrt(2) * (k-1)).
  The rational E replaces sqrt(k-4) in its square by a lower approximation.
  Both ellipse cases need the bound sqrt(E*(1-t²)+R*t²) on the tie term,
  for a contrast coordinate t. The bias penalty is at most B*t with
  B² = biasSq. The scalar minimization step is proved in contrast_bound.
-/

@[expose] public section
namespace Fourier.Blocks

theorem fac_eq (n : ℕ) : fac n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fac, Nat.factorial_succ, ih]

theorem binom_eq (n i : ℕ) : binom n i = n.choose i := by
  unfold binom
  split
  next h =>
    rw [fac_eq, fac_eq, fac_eq]
    exact (Nat.choose_eq_factorial_div_factorial h).symm
  next h => exact (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le h)).symm

theorem series_eq (f : ℕ → ℕ) (n : ℕ) :
    series f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series, Finset.sum_range_succ, ih]

/-- The rational test only squares nonnegative quantities, or gives a
sufficient condition when the difference on the left can be negative. -/
theorem meets_sound (a b : ℚ) (h : meets a b = true) :
    Real.sqrt (1261 / 2000) ≤ (a : ℝ) + Real.sqrt (b : ℝ) := by
  unfold meets at h
  obtain ⟨ha, hb, hh⟩ := of_decide_eq_true h
  have ha' : 0 ≤ (a : ℝ) := Rat.cast_nonneg.mpr ha
  have hb' : 0 ≤ (b : ℝ) := Rat.cast_nonneg.mpr hb
  have hmul : 0 ≤ (2 : ℝ)*a*Real.sqrt b :=
    mul_nonneg (mul_nonneg zero_le_two ha') (Real.sqrt_nonneg _)
  apply (Real.sqrt_le_left (add_nonneg ha' (Real.sqrt_nonneg _))).mpr
  rcases hh with h₁ | h₂
  · have h₁' := (Rat.cast_le (K := ℝ)).mpr h₁
    push_cast at h₁'
    linarith only [h₁', hmul, Real.sq_sqrt hb']
  · have h₂' := (Rat.cast_le (K := ℝ)).mpr h₂
    push_cast at h₂'
    have hsq : (1261 / 2000 - (a : ℝ)^2 - b)^2 ≤ (2*a*Real.sqrt b)^2 := by
      rw [mul_pow, Real.sq_sqrt hb', mul_pow]
      linarith only [h₂']
    linarith only [le_of_sq_le_sq hsq hmul, Real.sq_sqrt hb']

theorem row_parameters {r : Row} (hr : r ∈ rows) :
    2 ≤ r.k ∧ r.k % 2 = 0 ∧ 0 < r.C ∧ r.C^2 < r.d := by
  have h := checked hr
  unfold Row.check at h
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

theorem row_branch {r : Row} (hr : r ∈ rows) : r.branch = true := by
  have h := checked hr
  unfold Row.check at h
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

/-- The explicit projection expression for each supplied row reaches the
target at that row's fixed threshold C. -/
theorem block_threshold {r : Row} (hr : r ∈ rows) :
    Real.sqrt (1261 / 2000) ≤
      (r.C : ℝ) * r.F / r.d +
      Real.sqrt (1 - (r.C : ℝ)^2 / r.d) * Real.sqrt (r.scoreSq : ℝ) := by
  have h := checked hr
  unfold Row.check at h
  have ht := meets_sound r.main r.restSq (Bool.and_eq_true_iff.mp h).2
  have hx := (Rat.cast_lt (K := ℝ)).mpr (row_parameters hr).2.2.2
  push_cast at hx
  have hd : 0 < (r.d : ℝ) := lt_of_le_of_lt (sq_nonneg _) hx
  have hn : 0 ≤ 1 - (r.C : ℝ)^2 / r.d := sub_nonneg.mpr ((div_le_one hd).mpr hx.le)
  unfold Row.main Row.restSq at ht
  push_cast at ht
  rw [Real.sqrt_mul hn] at ht
  exact ht

/-- Eliminate the contrast coordinate t by completion of the square.
Here R,E are the squared radii. -/
theorem contrast_bound {R E B t : ℝ} (he : 0 ≤ E) (hsep : E + B^2 < R) :
    Real.sqrt (E * (1 - B^2 / (R-E))) ≤
      Real.sqrt (E * (1 - t^2) + R*t^2) - B*t := by
  let S := Real.sqrt (E * (1 - B^2 / (R-E)))
  have hd : 0 < R-E := by linarith only [hsep, sq_nonneg B]
  have hk : 0 < R-E-B^2 := by linarith only [hsep]
  have hp : 0 ≤ 1 - B^2 / (R-E) := sub_nonneg.mpr ((div_le_one hd).mpr (by linarith))
  have hs : S^2 * (R-E) = E * (R-E-B^2) := by
    unfold S
    rw [Real.sq_sqrt (mul_nonneg he hp), mul_assoc, sub_mul, one_mul,
      div_mul_cancel₀ _ hd.ne']
  rw [le_sub_iff_add_le]
  apply Real.le_sqrt_of_sq_le
  change (S + B*t)^2 ≤ _
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hk
  calc
    0 ≤ ((R-E-B^2)*t - S*B)^2 := sq_nonneg _
    _ = (R-E-B^2) * (E * (1 - t^2) + R*t^2 - (S+B*t)^2) := by
      linarith only [hs]

end Fourier.Blocks
