module
public import Fourier.Phase1.Pair

/-!
# Four-coordinate absolute moment estimate

Three successive conditional averages leave eight shifted sums on the
remaining independent signs. Keep both lower bounds on each balanced shift.
Use only a signed coordinate estimate on the other five shifts.
-/
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions
namespace Fourier.Quad
open Fourier.PairCut

variable {n : ℕ}

def q (a : Fin (n+4) → ℝ) : ℝ :=
  a (0 : Fin (n+2)).succ.succ + a (0 : Fin (n+1)).succ.succ.succ

def r (a : Fin (n+4) → ℝ) : ℝ :=
  a 0 - a (0 : Fin (n+3)).succ

def s (a : Fin (n+4) → ℝ) : ℝ :=
  a (0 : Fin (n+2)).succ.succ - a (0 : Fin (n+1)).succ.succ.succ

def tailSq (a : Fin (n+4) → ℝ) : ℝ := ∑ i : Fin n, a i.succ.succ.succ.succ ^ 2

def z (t y : ℝ) : ℝ := max |y| (Real.sqrt ((t + y ^ 2) / 2))

def attach (u : ℝ) (b : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons u b

theorem attach_tail (a : Fin (n+1) → ℝ) : attach (a 0) (Fin.tail a) = a :=
  Fin.cons_self_tail a

theorem split_F (u v : ℝ) (b : Fin n → ℝ) :
    F (attach u (attach v b)) = (F (attach (u+v) b) + F (attach (v-u) b)) / 2 := by
  let a := attach u (attach v b)
  have he : F a = (F (withHead a (top a)) + F (withHead a (diff a))) / 2 := by
    have hs (x) : form a (same x) = form (withHead a (top a)) x := by
      rw [same_form, withHead_form, add_comm]
    unfold F
    rw [split_mean]
    simp only [hs, opposite_form]
  simpa only [a, top, diff, attach, withHead, Fin.cons_zero, Fin.cons_succ] using he

theorem attach_abs (b : Fin n → ℝ) (y : ℝ) : |y| ≤ F (attach y b) := by
  have h : F (fun i => -attach y b i) = F (attach y b) := by
    simp only [F, form, neg_mul, sum_neg_distrib, abs_neg]
  have hu := F_ge_coordinate (attach y b) 0
  have hv := F_ge_coordinate (fun i => -attach y b i) 0
  rw [h] at hv
  simp only [attach, Fin.cons_zero] at hu hv
  exact abs_le.mpr ⟨neg_le.mp hv, hu⟩

theorem attach_z (b : Fin n → ℝ) (y : ℝ) :
    z (∑ i, b i ^ 2) y ≤ F (attach y b) := by
  apply max_le (attach_abs b y)
  have h := Fourier.Khintchine.lower (attach y b)
  rw [Fin.sum_univ_succ] at h
  simpa only [attach, Fin.cons_zero, Fin.cons_succ, add_comm (y^2)] using h

theorem attach_z_neg (b : Fin n → ℝ) (y : ℝ) :
    z (∑ i, b i ^ 2) y ≤ F (attach (-y) b) := by
  simpa only [z, abs_neg, neg_sq] using attach_z b (-y)

theorem lower_explicit (A B C D : ℝ) (b : Fin n → ℝ) :
    (A+B + (C+D)) * 3 / 8 +
      (z (∑ i, b i ^ 2) (A+B - (C+D)) + z (∑ i, b i ^ 2) (A-B + (C-D)) +
        z (∑ i, b i ^ 2) (A-B - (C-D))) / 8 ≤
    F (attach A (attach B (attach C (attach D b)))) := by
  have h₁ : z (∑ i, b i ^ 2) (A+B - (C+D)) ≤ F (attach (C-(A+B)+D) b) := by
    rw [show C-(A+B)+D = -(A+B - (C+D)) by ring]
    exact attach_z_neg b _
  have h₂ : z (∑ i, b i ^ 2) (A-B + (C-D)) ≤ F (attach (D-(C-(B-A))) b) := by
    rw [show D-(C-(B-A)) = -(A-B + (C-D)) by ring]
    exact attach_z_neg b _
  have h₃ : z (∑ i, b i ^ 2) (A-B - (C-D)) ≤ F (attach (D-(B-A+C)) b) := by
    rw [show D-(B-A+C) = A-B - (C-D) by ring]
    exact attach_z b _
  have hp (y : ℝ) : y ≤ F (attach y b) := (le_abs_self y).trans (attach_abs b y)
  have hn (y : ℝ) : -y ≤ F (attach y b) := (neg_le_abs y).trans (attach_abs b y)
  rw [split_F, split_F, split_F, split_F, split_F, split_F, split_F]
  linarith only [h₁, h₂, h₃, hp (A+B+C+D), hn (D-(A+B+C)),
    hp (D-(C-(A+B))), hp (B-A+C+D), hp (C-(B-A)+D)]

/-- Four-coordinate bound. No sign, monotonicity or normalization assumption. -/
theorem lower (a : Fin (n+4) → ℝ) :
    (PairCut.top a + q a) * 3 / 8 +
      (z (tailSq a) (PairCut.top a - q a) + z (tailSq a) (r a + s a) +
        z (tailSq a) (r a - s a)) / 8 ≤ F a := by
  let A := a 0
  let B := a (0 : Fin (n+3)).succ
  let C := a (0 : Fin (n+2)).succ.succ
  let D := a (0 : Fin (n+1)).succ.succ.succ
  let b := Fin.tail (Fin.tail (Fin.tail (Fin.tail a)))
  have he : attach A (attach B (attach C (attach D b))) = a := by
    change attach (a 0) (attach (Fin.tail a 0) (attach (Fin.tail (Fin.tail a) 0)
      (attach (Fin.tail (Fin.tail (Fin.tail a)) 0) (Fin.tail (Fin.tail (Fin.tail (Fin.tail a))))))) = a
    rw [attach_tail, attach_tail, attach_tail, attach_tail]
  have h := lower_explicit A B C D b
  rw [he] at h
  exact h

end Fourier.Quad
