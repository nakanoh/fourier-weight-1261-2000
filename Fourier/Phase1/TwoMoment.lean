module
public import Fourier.Phase1.BlockProjection
public import Fourier.Phase1.BlockMoment
public import Mathlib.Data.Rat.BigOperators

/-! The dual heavy-block moment for the supplied rows with two light signs. -/
@[expose] public section
namespace Fourier.Blocks

noncomputable def twoDual (r : Row) (x y : ℝ) : ℝ :=
  if 2*x+y = 0 then -Projection.signZero x / (2*r.h+1)
  else Projection.signZero (2*x+y)

private def ratSign (x : ℚ) : ℚ := if x = 0 then 0 else if 0 < x then 1 else -1

private def ratDual (r : Row) (x y : ℚ) : ℚ :=
  if 2*x+y = 0 then -ratSign x / (2*r.h+1) else ratSign (2*x+y)

private lemma cast_sign (x : ℚ) :
    ((ratSign x : ℚ) : ℝ) = Projection.signZero x := by
  by_cases h : x = 0
  · simp [ratSign, Projection.signZero, h]
  by_cases hp : 0 < x <;> simp [ratSign, Projection.signZero, h, hp]

private lemma cast_dual (r : Row) (x y : ℚ) :
    ((ratDual r x y : ℚ) : ℝ) = twoDual r x y := by
  have he : 2*(x : ℝ)+y = ((2*x+y : ℚ) : ℝ) := by push_cast; rfl
  unfold ratDual twoDual
  rw [he]
  by_cases h : 2*x+y = 0
  · rw [ite_eq_left h, ite_eq_left (by rw [h]; simp)]
    push_cast
    rw [cast_sign]
  · rw [ite_eq_right h, ite_eq_right (by exact mt Rat.cast_eq_zero.mp h)]
    exact cast_sign _

private def addRat (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => addRat f n + f n

private theorem addRat_eq (f : ℕ → ℚ) (n : ℕ) :
    addRat f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [addRat]
  | succ n ih => rw [addRat, Finset.sum_range_succ, ih]

private def weightedTwo (r : Row) : ℚ :=
  addRat (fun i => addRat (fun j =>
    (binom r.h i : ℚ) * (binom r.k j : ℚ) *
      (ratDual r (2*i - r.h) (2*j - r.k) * (2*i - r.h))) (r.k+1)) (r.h+1)
    / 2^(r.h+r.k)

private def checkTwo (r : Row) : Bool :=
  if r.k = 2 then decide (weightedTwo r = (r.h : ℚ) * (2 * (r.F / r.d))) else true

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem checked_two : rows.all checkTwo = true := by decide +kernel

theorem two_moment {r : Row} (hr : r ∈ rows) (hk : r.k = 2) :
    (∑ i ∈ Finset.range (r.h+1), ∑ j ∈ Finset.range (r.k+1),
      (binom r.h i : ℝ) * (binom r.k j : ℝ) *
        (twoDual r (2*i - r.h) (2*j - r.k) * (2*i - r.h))) / 2^(r.h+r.k) =
    (r.h : ℝ) * (2 * ((r.F : ℝ) / r.d)) := by
  have h := List.all_eq_true.mp checked_two r hr
  rw [checkTwo, ite_eq_left hk] at h
  have e := congrArg (fun z : ℚ => (z : ℝ)) (of_decide_eq_true h)
  unfold weightedTwo at e
  simp only [addRat_eq] at e
  push_cast at e
  simp only [cast_dual] at e
  push_cast at e
  exact e

end Fourier.Blocks
