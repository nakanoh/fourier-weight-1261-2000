module
public import Fourier.Phase1.Residual
public import Fourier.Phase1.Omit

@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions
namespace Fourier.Blocks
open Real
variable {k n m : ℕ} {r : Row}

theorem mass_pos (h k : ℕ) : 0 ≤ (mass h k : ℝ) := by
  unfold mass
  rw [Rat.cast_div, Rat.cast_natCast]
  push_cast
  positivity

theorem minus_one_data (hr : r ∈ rows) (he : r.e = -1) :
    r.h = 1 ∧ 6 ≤ r.k ∧ 2*(r.ellSq : ℝ) ≤ (mass 1 r.k : ℝ)^2 ∧
    (moment r.h r.k : ℝ) = (mass 1 r.k : ℝ) := by
  have hs : rows.all (fun t => decide (t.e = -1 → t.h = 1 ∧ 6 ≤ t.k ∧
      2*t.ellSq ≤ (mass 1 t.k)^2 ∧ moment t.h t.k = mass 1 t.k)) = true := by
    decide +kernel
  obtain ⟨hh,hk,hp,hq⟩ := of_decide_eq_true (List.all_eq_true.mp hs r hr) he
  have hp' := (Rat.cast_le (K := ℝ)).mpr hp
  push_cast at hp'
  exact ⟨hh,hk,hp',by rw [hq]⟩

theorem approx_root (hk : 6 ≤ k) :
    ((Nat.sqrt ((k-4)*1000000) : ℝ) / 1000) ≤ √((k:ℝ)-4) := by
  apply Real.le_sqrt_of_sq_le
  have hh := Nat.sqrt_le ((k-4)*1000000)
  rw [← sq] at hh
  have h : (Nat.sqrt ((k-4)*1000000):ℝ)^2 ≤ ((k-4 : ℕ):ℝ)*1000000 := by exact_mod_cast hh
  rw [Nat.cast_sub (show 4 ≤ k by omega), Nat.cast_ofNat] at h
  linarith only [h]

theorem shift_radius (hr : r ∈ rows) (he : r.e = -1) :
    (r.ellSq : ℝ) ≤ (mass 1 r.k : ℝ)^2 * Omit.alpha r.k ^ 2 / 2 := by
  obtain ⟨hh,hk,_⟩ := minus_one_data hr he
  have h6 : (6:ℝ) ≤ r.k := by exact_mod_cast hk
  have h2 : 0 ≤ (r.k:ℝ)-2 := by linarith
  have h4 : 0 ≤ (r.k:ℝ)-4 := by linarith
  have hx : 0 < (r.k:ℝ) := by linarith
  have h1 : 0 < (r.k:ℝ)-1 := by linarith
  rw [Row.ellSq,ite_eq_left he,hh]
  push_cast
  let z := (Nat.sqrt ((r.k-4)*1000000) : ℝ)/1000
  let k := (r.k:ℝ)
  have h : z ≤ √(k-4) := approx_root hk
  have e : Omit.alpha r.k^2 =
      (k-2)*(k-4+4/k^2+4*√(k-4)/k)/(k-1)^2 := by
    rw [Omit.alpha, sqrt_mul h2,div_pow]
    unfold k
    rw [show √((r.k:ℝ)-2)*√((r.k:ℝ)-4)+2*√((r.k:ℝ)-2)/r.k =
        √((r.k:ℝ)-2)*(√((r.k:ℝ)-4)+2/r.k) by ring, mul_pow, Real.sq_sqrt h2,
        add_sq, Real.sq_sqrt h4]
    ring
  rw [e]
  change (mass 1 r.k : ℝ)^2 * (k-2) * (k-4+4/k^2+4*z/k)/(2*(k-1)^2) ≤ _
  calc
    _ ≤ (mass 1 r.k : ℝ)^2 * (k-2) * (k-4+4/k^2+4*√(k-4)/k)/(2*(k-1)^2) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) hx.le) _)
        (mul_nonneg (sq_nonneg _) h2)) (by positivity)
    _ = _ := by unfold k; field_simp
end Fourier.Blocks
