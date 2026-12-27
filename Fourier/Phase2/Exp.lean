module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace Fourier.Fixed
open Real

def scale : ℕ := 10000000000000000

def sqUp (q : ℕ) : ℕ := q*q/scale + 1

def repeatSq (q : ℕ) : ℕ → ℕ
  | 0 => q
  | n+1 => sqUp (repeatSq q n)

def upper (u v n : ℕ) : ℕ :=
  repeatSq (scale * (v * 2^n) / (v * 2^n + u) + 1) n

theorem up_div (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b ≤ ((a/b+1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)]
  have h : a < (a / b + 1)*b := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a/b) b]
    exact (Nat.mod_add_div a b).symm.trans_lt (by
      rw [Nat.add_comm]
      exact Nat.add_lt_add_left (Nat.mod_lt _ hb) _)
  exact_mod_cast h.le

theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]

theorem sqUp_bound (q : ℕ) : ((q : ℝ) / scale)^2 ≤ (sqUp q : ℝ) / scale := by
  rw [div_pow, sq (scale : ℝ), ← div_div]
  apply div_le_div_of_nonneg_right _ scale_pos.le
  simpa only [Nat.cast_mul,sq,sqUp] using up_div (q*q) scale (by decide)

theorem repeated {x : ℝ} (q : ℕ) (hq : exp x ≤ (q : ℝ) / scale) (n : ℕ) :
    exp (x * 2^n) ≤ (repeatSq q n : ℝ) / scale := by
  induction n with
  | zero => simpa only [pow_zero, mul_one, repeatSq] using hq
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, mul_two, exp_add, ← sq, repeatSq]
    exact (pow_le_pow_left₀ (exp_pos _).le ih 2).trans (sqUp_bound _)

theorem exp_upper (u v n : ℕ) (hv : 0 < v) :
    exp (-(u : ℝ)/v) ≤ (upper u v n : ℝ) / scale := by
  let d := v*2^n
  have hd : 0 < d := by unfold d; positivity
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h : exp (-((u : ℝ)/d)) ≤ ((scale*d/(d+u)+1 : ℕ) : ℝ) / scale := by
    rw [exp_neg, inv_eq_one_div]
    have hp := add_one_le_exp ((u : ℝ)/d)
    refine le_trans (one_div_le_one_div_of_le (by positivity) hp) ?_
    apply (le_div_iff₀ scale_pos).mpr
    refine le_trans ?_ (up_div (scale*d) (d+u) (by omega))
    push_cast
    have hh : (0:ℝ) < d+u := by positivity
    field_simp
    exact le_of_eq (by ring)
  have e : -((u : ℝ)/d) * 2^n = -(u : ℝ) / v := by
    unfold d
    push_cast
    field_simp
  rw [← e]
  exact repeated _ h n

end Fourier.Fixed
