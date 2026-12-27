module
public import Fourier.Phase1.TwoCut
public import Fourier.Phase1.Ellipsoid
public import Fourier.Phase1.HeavyMoment

/-! Isolating the contribution of the tie set. -/
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions
namespace Fourier.Blocks
open Projection
variable {m : ℕ} {r : Row}

def blockLinear (a : Fin m → ℝ) (r : Row) : ℝ :=
  pair a (H r m) * heavy r.h r.k + pair a (L r m) * light r.h r.k

theorem signed_formula (a : Fin m → ℝ) (hm : r.h+r.k ≤ m) (hr : r ∈ rows)
    (hh : (𝔼 x, signZero (form (vector r m) x) * form (H r m) x) =
      (r.h : ℝ) * heavy r.h r.k) :
    (𝔼 x, signZero (form (vector r m) x) * form a x) = blockLinear a r := by
  let G := fun x y => signZero (2*x+y)
  have ht : (𝔼 x, G (form (H r m) x) (form (L r m) x) * form (vector r m) x) =
      2 * r.h * (heavy r.h r.k : ℝ) + r.k * (light r.h r.k : ℝ) := by
    refine Eq.trans (b := F (vector r m)) ?_ ?_
    · apply expect_congr rfl
      intro x _
      rw [split_form]
      unfold G signZero
      split
      · rename_i h
        rw [h, mul_zero, abs_zero]
      split
      · rename_i hp
        rw [one_mul, abs_of_pos hp]
      · rename_i hp
        rw [neg_one_mul, abs_of_nonpos (le_of_not_gt hp)]
    · rw [vector_F hm hr, Row.F]
      push_cast
      rfl
  simp only [split_form] at hh ⊢
  rw [← dual_identity (fun x => G (form (H r m) x) (form (L r m) x))]
  unfold blockLinear pair
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [group_corr hm hr G hh ht i]
  unfold H L
  split_ifs <;> first | ring1 | omega

def TieBound (a : Fin m → ℝ) (r : Row) : Prop :=
  pair a (vector r m) / r.d * (r.F : ℝ) - blockLinear a r +
    Real.sqrt (1 - (pair a (vector r m))^2 / r.d) * Real.sqrt r.scoreSq ≤
    𝔼 x, if form (vector r m) x = 0 then |form a x| else 0

theorem tie_iff (a : Fin m → ℝ) (hm : r.h+r.k ≤ m) (hr : r ∈ rows)
    (hh : (𝔼 x, signZero (form (vector r m) x) * form (H r m) x) =
      (r.h : ℝ) * heavy r.h r.k) :
    SliceEstimate a r ↔ TieBound a r := by
  simp only [SliceEstimate, TieBound, signed_formula a hm hr hh, vector_F hm hr]
  constructor <;> intro h <;> linarith only [h]

theorem slice_of_ties (a : Fin m → ℝ) (hm : r.h+r.k ≤ m) (hr : r ∈ rows)
    (h : r.k ≠ 2 → TieBound a r) : SliceEstimate a r := by
  by_cases hk : r.k = 2
  · exact two_slice a hm hr hk
  · exact (tie_iff a hm hr (heavy_moment hm hr)).mpr (h hk)

theorem signed_block (a : Fin m → ℝ) (hm : r.h+r.k ≤ m) (hr : r ∈ rows) :
    (𝔼 x, signZero (form (vector r m) x) * form a x) = blockLinear a r :=
  signed_formula a hm hr (heavy_moment hm hr)

theorem two_cut {a : Fin m → ℝ} {g : Cube (Fin m) → ℝ} (h : Bad a g)
    (hr : r ∈ rows) (hk : r.k = 2) :
    Cert.Prefix a r.h + Cert.Prefix a (r.h+r.k) < (r.C : ℝ) :=
  block_cut h hr (vector_F ((row_length hr).trans h.dim) hr)
    (two_slice a ((row_length hr).trans h.dim) hr hk)

end Fourier.Blocks
