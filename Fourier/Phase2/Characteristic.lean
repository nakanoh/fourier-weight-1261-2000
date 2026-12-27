module
public import Fourier.Phase1.Cube
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Fourier.Phase3.Arithmetic

@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
open Books.AnalysisOfBooleanFunctions
namespace Fourier.Poly
variable {m : ℕ}

/-- Evaluate the real characteristic function by successively flipping independent signs. -/
theorem characteristic (a : Fin m → ℝ) (z : ℝ) :
    (𝔼 x, Real.cos (z * form a x)) = ∏ i, Real.cos (z * a i) := by
  let S (s : Finset (Fin m)) (x : Cube (Fin m)) := ∑ i ∈ s, a i * bit (x i)
  suffices h : ∀ s, (𝔼 x, Real.cos (z * S s x)) = ∏ i ∈ s, Real.cos (z * a i) from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [S]
  | @insert i s hi ih =>
    let flip := Equiv.addRight (Pi.single i (1 : ZMod 2) : Cube (Fin m))
    have rest (x) : S s (flip x) = S s x := by
      apply sum_congr rfl
      intro j hj
      have hji : j ≠ i := by rintro rfl; exact hi hj
      simp [flip, hji]
    let v (x) := Real.cos (z * S (insert i s) x)
    have hx (x) : v x + v (flip x) =
        2 * (Real.cos (z * a i) * Real.cos (z * S s x)) := by
      have ins (y) : S (insert i s) y = a i * bit (y i) + S s y := sum_insert hi
      have swap : bit (flip x i) = -bit (x i) := by simp [flip, bit_add]
      simp only [v, ins, rest, swap, mul_add, mul_neg, Real.cos_add, Real.cos_neg,
        Real.sin_neg]
      rcases bit_cases (x i) with h|h <;> simp [h, Real.cos_neg, Real.sin_neg] <;> ring
    have he : (𝔼 x, v (flip x)) = 𝔼 x, v x :=
      Fintype.expect_equiv flip _ v (fun _ => rfl)
    have hadd : (𝔼 x, (v x + v (flip x))) =
        𝔼 x, 2 * (Real.cos (z * a i) * Real.cos (z * S s x)) :=
      expect_congr rfl (fun x _ => hx x)
    rw [expect_add_distrib, he, ← mul_expect, ← mul_expect, ih] at hadd
    rw [prod_insert hi]
    change (𝔼 x, v x) = _
    linarith

def freq (j : ℕ) : ℝ := Real.pi * (j : ℝ) / 5

def series : List ℕ → ℕ → ℝ → ℝ
  | [], _, _ => 0
  | c :: cs, j, y => (c : ℝ) / 1000000000 * (1 - Real.cos (freq j * y)) +
      series cs (j+1) y

def Minorants : Prop :=
  ∀ n : ℕ, n < 7 → ∀ y : ℝ, series (Cert.coeffs n) 1 y ≤ |y| + 6/10000000

/-- Each proposed digit is an individual lower bound on one minus a true product. -/
def ValidDigits (a : Fin m → ℝ) : List ℕ → ℕ → ℕ → Prop
  | [], _, _ => True
  | _ :: cs, j, v =>
    ((v % Cert.base : ℕ) : ℝ) ≤
      100000000 * (1 - ∏ i, Real.cos (freq j * a i)) ∧
    ValidDigits a cs (j+1) (v / Cert.base)

theorem dot_sound (a : Fin m → ℝ) (cs : List ℕ) (j v : ℕ)
    (h : ValidDigits a cs j v) :
    (Cert.dot cs v : ℝ) ≤ 100000000000000000 * 𝔼 x, series cs j (form a x) := by
  induction cs generalizing j v with
  | nil => simp [Cert.dot, series]
  | cons c cs ih =>
    rw [ValidDigits] at h
    have h₁ := mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg (α := ℝ) c)
    have h₂ := ih (j+1) (v / Cert.base) h.2
    simp only [Cert.dot, Nat.cast_add, Nat.cast_mul, series, expect_add_distrib,
      ← mul_expect, expect_sub_distrib, Fintype.expect_const, characteristic]
    linarith only [h₁,h₂]

theorem F_large (hG : Minorants) (a : Fin m → ℝ) (n v : ℕ)
    (h : ValidDigits a (Cert.coeffs n) 1 v) (hc : Cert.enough n v = true) :
    Real.sqrt (1261 / 2000) < F a := by
  simp only [Cert.enough, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
  have he : (𝔼 x, series (Cert.coeffs n) 1 (form a x)) ≤ 𝔼 x, (|form a x| + 6/10000000) :=
    expect_le_expect (fun x _ => hG n hc.1 _)
  rw [expect_add_distrib, Fintype.expect_const] at he
  have hs : Real.sqrt (1261 / 2000) < 794041 / 1000000 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hh : (79404160000000000 : ℝ) ≤ Cert.dot (Cert.coeffs n) v := by exact_mod_cast hc.2
  apply hs.trans_le
  unfold F
  linarith only [dot_sound a _ _ _ h, he, hh]

end Fourier.Poly
