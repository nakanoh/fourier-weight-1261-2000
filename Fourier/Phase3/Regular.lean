module

public import Fourier.Phase2.Exp
public import Fourier.Phase2.Characteristic
public import Fourier.Phase2.Nearest

/-!
# Coefficients at most 5/42

For harmonic j in the degree 40 row, every coefficient is small enough
for the uniform distance estimate with slope min(j,42-j)/5. The resulting
forty products have rational upper bounds independent of the dimension.
-/

@[expose] public section
namespace Fourier.Regular
open Finset Real Books.AnalysisOfBooleanFunctions

def width (j : ℕ) := min j (42 - j)
def num (j : ℕ) := (3141592 * width j) ^ 2
def den : ℕ := 2 * 5000000 ^ 2
def estimate (j : ℕ) := Fixed.upper (num j) den 18
def rounded (j : ℕ) := estimate j * 100000000 / Fixed.scale + 1
def digit (j : ℕ) := 100000000 - rounded j

def pack (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => digit j + Cert.base * pack (j+1) n

theorem enough_regular : Cert.enough 3 (pack 1 40) = true := by decide +kernel

theorem digit_lt (j : ℕ) : digit j < Cert.base :=
  Nat.lt_succ_of_le (Nat.sub_le 100000000 (rounded j))

theorem rounded_upper (j : ℕ) :
    100000000 * exp (-(num j : ℝ) / den) ≤ (rounded j : ℝ) := by
  have he := Fixed.exp_upper (num j) den 18 (by decide)
  change exp (-(num j : ℝ) / den) ≤ (estimate j : ℝ) / Fixed.scale at he
  have hr := Fixed.up_div (estimate j * 100000000) Fixed.scale (by decide)
  refine le_trans (mul_le_mul_of_nonneg_left he (by norm_num)) (le_trans ?_ hr)
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem exponent_le (j : ℕ) :
    -(π ^ 2 / 2) * (((width j : ℝ) / 5) ^ 2 * 1) ≤ -(num j : ℝ) / den := by
  have hp : (3141592 : ℝ) / 1000000 ≤ π := by linarith only [Trig.pi_interval.1]
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3141592 / 1000000) hp 2
  unfold num den
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (width j : ℝ))]

noncomputable section
variable {m : ℕ}

theorem product_le (a : Fin m → ℝ) (hn : ∑ i, a i ^ 2 = 1)
    (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ 5 / 42) (j : ℕ) (hj : j ≤ 40) :
    ∏ i, cos (Poly.freq j * a i) ≤ exp (-(num j : ℝ) / den) := by
  have hz : (width j : ℝ) ≤ j := by exact_mod_cast Nat.min_le_left j (42 - j)
  have hw : (width j : ℝ) + j ≤ 42 := by
    exact_mod_cast (show width j + j ≤ 42 by unfold width; omega)
  have he := Nearest.prod_tail univ a (z := (j : ℝ) / 5) (T := 5 / 42)
    (τ := (width j : ℝ) / 5) (R := 1) (fun i _ => ha i) (fun i _ => hu i)
    (by positivity) (by linarith only [hz]) (by linarith only [hw]) hn.ge
  have hf (i : Fin m) : Poly.freq j * a i = π * ((j : ℝ) / 5 * a i) := by
    unfold Poly.freq
    ring
  simp only [hf]
  exact (le_abs_self _).trans (he.trans (exp_le_exp.mpr (exponent_le j)))

theorem digit_sound (a : Fin m → ℝ) (hn : ∑ i, a i ^ 2 = 1)
    (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ 5 / 42) (j : ℕ) (hj : j ≤ 40) :
    (digit j : ℝ) ≤ 100000000 * (1 - ∏ i, cos (Poly.freq j * a i)) := by
  have hp := product_le a hn ha hu j hj
  unfold digit
  by_cases h : rounded j ≤ 100000000
  · rw [Nat.cast_sub h, Nat.cast_ofNat]
    linarith only [hp, rounded_upper j]
  · have h₁ : exp (-(num j : ℝ) / den) ≤ 1 :=
      exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
    linarith only [h₁, hp]

theorem valid (a : Fin m → ℝ) (hn : ∑ i, a i ^ 2 = 1)
    (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ 5 / 42)
    (cs : List ℕ) (j : ℕ) (hj : j + cs.length ≤ 41) :
    Poly.ValidDigits a cs j (pack j cs.length) := by
  induction cs generalizing j with
  | nil => trivial
  | cons c cs ih =>
    rw [List.length_cons] at hj
    rw [Poly.ValidDigits, List.length_cons, pack, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (digit_lt j), Nat.add_mul_div_left _ _ (by decide : 0 < Cert.base),
      Nat.div_eq_of_lt (digit_lt j), Nat.zero_add]
    exact ⟨digit_sound a hn ha hu j (by omega), ih (j+1) (by omega)⟩

theorem regular_bound (hG : Fourier.Poly.Minorants) {m : ℕ} (a : Fin m → ℝ)
    (hn : ∑ i, a i ^ 2 = 1) (ha : ∀ i, 0 ≤ a i) (hu : ∀ i, a i ≤ 5 / 42) :
    Real.sqrt (1261 / 2000) < F a := by
  apply Poly.F_large hG a 3 (pack 1 40) _ enough_regular
  exact valid a hn ha hu (Cert.coeffs 3) 1 (by decide +kernel)

end
end Fourier.Regular
