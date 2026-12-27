module
/-
The three problem definitions are adapted from Google DeepMind's
FormalConjectures/Books/AnalysisOfBooleanFunctions/Degree1Weight.lean.
Copyright 2026 The Formal Conjectures Authors. Apache-2.0.
-/
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open scoped BigOperators
open scoped Classical
open Finset

namespace Books.AnalysisOfBooleanFunctions
variable {n : ℕ}

abbrev Cube (ι : Type) := ι → ZMod 2

def fourierCoeff (f : Cube (Fin n) → ℝ) (S : Finset (Fin n)) : ℝ :=
  𝔼 x, f x * ∏ i ∈ S, (-1) ^ (x i).val

def fourierWeightLE (k : ℕ) (f : Cube (Fin n) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n) with S.card ≤ k, fourierCoeff f S ^ 2

def IsLTF (f : Cube (Fin n) → ℝ) : Prop :=
  ∃ (a₀ : ℝ) (a : Fin n → ℝ), ∀ x, f x = if 0 ≤ a₀ + ∑ i, a i * (-1) ^ (x i).val then 1 else -1

def Goal1261 : Prop :=
  ∀ {n : ℕ} (f : Cube (Fin n) → ℝ), IsLTF f → 1261 / 2000 ≤ fourierWeightLE 1 f

theorem weight_eq (f : Cube (Fin n) → ℝ) :
    fourierWeightLE 1 f = (𝔼 x, f x) ^ 2 +
      ∑ i, (𝔼 x, f x * (-1 : ℝ) ^ (x i).val) ^ 2 := by
  have decomp : (univ.filter fun S : Finset (Fin n) => S.card ≤ 1) =
      insert ∅ (univ.image fun i : Fin n => ({i} : Finset (Fin n))) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
    rw [Nat.le_one_iff_eq_zero_or_eq_one, card_eq_zero, card_eq_one]
    simp [eq_comm]
  unfold fourierWeightLE
  rw [decomp, sum_insert (by simp), sum_image (by intro i _ j _ h; simpa using h)]
  simp [fourierCoeff]

def bit (b : ZMod 2) : ℝ := (-1 : ℝ) ^ b.val

@[simp] theorem bit_zero : bit 0 = 1 := by simp [bit]
@[simp] theorem bit_one : bit 1 = -1 := by
  simp [bit, show (1 : ZMod 2).val = 1 from rfl]

theorem bit_cases (b : ZMod 2) : bit b = 1 ∨ bit b = -1 := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) b with rfl | rfl <;> simp

@[simp] theorem bit_abs (b : ZMod 2) : |bit b| = 1 := by
  rcases bit_cases b with h|h <;> simp [h]

@[simp] theorem bit_mul (b : ZMod 2) : bit b * bit b = 1 := by
  rcases bit_cases b with h|h <;> simp [h]

theorem bit_add (b c : ZMod 2) : bit (b+c) = bit b * bit c := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h b with rfl|rfl <;> rcases h c with rfl|rfl <;>
    simp [show (1:ZMod 2) + 1 = 0 from rfl]

variable {ι : Type} [Fintype ι]
def form (a : ι → ℝ) (x : Cube ι) : ℝ := ∑ i, a i * bit (x i)
variable [DecidableEq ι]
def F (a : ι → ℝ) : ℝ := 𝔼 x, |form a x|
def corr (g : Cube ι → ℝ) (i : ι) : ℝ := 𝔼 x, g x * bit (x i)

theorem dual_identity (g : Cube ι → ℝ) (a : ι → ℝ) :
    ∑ i, a i * corr g i = 𝔼 x, g x * form a x := by
  simp only [corr, form, mul_expect, mul_sum, expect_sum_comm]
  apply sum_congr rfl
  intro i _
  apply expect_congr rfl
  intro x _
  ring

theorem dual_bound (g : Cube ι → ℝ) (hg : ∀ x, |g x| = 1) (a : ι → ℝ) :
    ∑ i, a i * corr g i ≤ F a := by
  rw [dual_identity]
  apply expect_le_expect
  intro x _
  simpa only [abs_mul, hg, one_mul] using le_abs_self (g x * form a x)

theorem F_ge_coordinate (a : ι → ℝ) (i : ι) : a i ≤ F a := by
  classical
  let flip := Equiv.addRight (Pi.single i (1 : ZMod 2) : Cube ι)
  have hf (x : Cube ι) : form a x - form a (flip x) = 2 * (a i * bit (x i)) := by
    unfold form
    rw [← sum_sub_distrib, sum_eq_single i]
    · simp [flip, bit_add]; ring
    · intro j _ hj
      simp [flip, hj]
    · simp
  have he : (𝔼 x, |form a (flip x)|) = F a :=
    Fintype.expect_equiv flip _ (fun x => |form a x|) fun _ => rfl
  have h : (𝔼 _x : Cube ι, 2 * a i) ≤ 𝔼 x, (|form a x| + |form a (flip x)|) := by
    apply expect_le_expect
    intro x _
    have hb := abs_sub (form a x) (form a (flip x))
    rw [hf, abs_mul, abs_mul, bit_abs, mul_one, abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
    linarith [le_abs_self (a i)]
  rw [Fintype.expect_const, expect_add_distrib, he] at h
  change 2 * a i ≤ F a + F a at h
  linarith

theorem F_le_sqrt (a : ι → ℝ) (g : Cube ι → ℝ)
    (hn : ∑ i, a i ^ 2 = 1) (he : ∀ x, g x * form a x = |form a x|) :
    F a ≤ Real.sqrt (∑ i, corr g i ^ 2) := by
  have hh := sum_mul_sq_le_sq_mul_sq univ a (corr g)
  rw [hn, one_mul, dual_identity] at hh
  simp only [he] at hh
  exact (le_abs_self (F a)).trans
    (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hh)

end Books.AnalysisOfBooleanFunctions
