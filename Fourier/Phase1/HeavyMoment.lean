module
public import Fourier.Phase1.Symmetry
public import Mathlib.Data.Rat.BigOperators

/-! Direct calculation of the first moment on the heavy block for the
ordinary sign function taking the value zero at a tie. -/
@[expose] public section
namespace Fourier.Blocks
open Books.AnalysisOfBooleanFunctions
open scoped BigOperators

private def addInt (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => addInt f n + f n

private theorem addInt_eq (f : ℕ → ℤ) (n : ℕ) :
    addInt f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [addInt]
  | succ n ih => rw [addInt, Finset.sum_range_succ, ih]

private def signEntry (h k i j : ℕ) : ℤ :=
  if 4*i+2*j = 2*h+k then 0 else if 2*h+k < 4*i+2*j then 1 else -1

private theorem cast_entry (h k i j : ℕ) :
    (signEntry h k i j : ℝ) =
      Projection.signZero (2 * (2*i-h) + (2*j-k)) := by
  have h₁ : (2 * (2*i-h) + (2*j-k) : ℝ) = 0 ↔ 4*i+2*j = 2*h+k := by
    rw [show (2 * (2*i-h) + (2*j-k) : ℝ) =
      ((4*i+2*j : ℕ) : ℝ) - ((2*h+k : ℕ) : ℝ) by push_cast; ring, sub_eq_zero]
    exact Nat.cast_inj
  have h₂ : (0 : ℝ) < 2 * (2*i-h) + (2*j-k) ↔ 2*h+k < 4*i+2*j := by
    rw [show (2 * (2*i-h) + (2*j-k) : ℝ) =
      ((4*i+2*j : ℕ) : ℝ) - ((2*h+k : ℕ) : ℝ) by push_cast; ring, sub_pos]
    exact Nat.cast_lt
  unfold signEntry Projection.signZero
  simp only [h₁, h₂]
  split_ifs <;> norm_num

private def signedTotal (r : Row) : ℤ :=
  addInt (fun i => (binom r.h i : ℤ) * (2*i - r.h) *
    addInt (fun j => (binom r.k j : ℤ) * signEntry r.h r.k i j) (r.k+1)) (r.h+1)

private def checkHeavy (r : Row) : Bool :=
  decide ((signedTotal r : ℚ) / 2^(r.h+r.k) = (r.h : ℚ) * heavy r.h r.k)

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
private theorem hm000 : rows000.all checkHeavy = true := by decide +kernel
private theorem hm012 : rows012.all checkHeavy = true := by decide +kernel
private theorem hm024 : rows024.all checkHeavy = true := by decide +kernel
private theorem hm036 : rows036.all checkHeavy = true := by decide +kernel
private theorem hm048 : rows048.all checkHeavy = true := by decide +kernel
private theorem hm060 : rows060.all checkHeavy = true := by decide +kernel
private theorem hm072 : rows072.all checkHeavy = true := by decide +kernel
private theorem hm084 : rows084.all checkHeavy = true := by decide +kernel
private theorem hm096 : rows096.all checkHeavy = true := by decide +kernel
private theorem hm108 : rows108.all checkHeavy = true := by decide +kernel
private theorem hm120 : rows120.all checkHeavy = true := by decide +kernel
private theorem hm132 : rows132.all checkHeavy = true := by decide +kernel
private theorem hm144 : rows144.all checkHeavy = true := by decide +kernel
private theorem hm156 : rows156.all checkHeavy = true := by decide +kernel
private theorem hm168 : rows168.all checkHeavy = true := by decide +kernel
private theorem hm180 : rows180.all checkHeavy = true := by decide +kernel
private theorem hm192 : rows192.all checkHeavy = true := by decide +kernel
private theorem hm204 : rows204.all checkHeavy = true := by decide +kernel
private theorem hm216 : rows216.all checkHeavy = true := by decide +kernel
private theorem hm228 : rows228.all checkHeavy = true := by decide +kernel
private theorem hm240 : rows240.all checkHeavy = true := by decide +kernel
private theorem hm252 : rows252.all checkHeavy = true := by decide +kernel
private theorem hm264 : rows264.all checkHeavy = true := by decide +kernel
private theorem hm276 : rows276.all checkHeavy = true := by decide +kernel
private theorem hm288 : rows288.all checkHeavy = true := by decide +kernel
private theorem hm300 : rows300.all checkHeavy = true := by decide +kernel

private theorem heavy_ok : rows.all checkHeavy = true := by
  simp only [rows, List.all_append, Bool.and_true,
    hm000, hm012, hm024, hm036, hm048, hm060, hm072,
    hm084, hm096, hm108, hm120, hm132, hm144, hm156,
    hm168, hm180, hm192, hm204, hm216, hm228, hm240,
    hm252, hm264, hm276, hm288, hm300]

theorem heavy_moment {m : ℕ} {r : Row} (hm : r.h+r.k ≤ m) (hr : r ∈ rows) :
    (𝔼 x, Projection.signZero (form (vector r m) x) * form (H r m) x) =
      (r.h : ℝ) * heavy r.h r.k := by
  have h := List.all_eq_true.mp heavy_ok r hr
  unfold checkHeavy at h
  have e := congrArg (fun z : ℚ => (z : ℝ)) (of_decide_eq_true h)
  unfold signedTotal at e
  simp only [addInt_eq] at e
  push_cast at e
  simp only [split_form]
  rw [block_dist r hm (fun x y => Projection.signZero (2*x+y)*x), ← e]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [cast_entry]
  ring

end Fourier.Blocks
