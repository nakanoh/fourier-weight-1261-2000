module
public import Fourier.Phase2.Nearest

/-! Exclude all squared label lengths outside a certified interval using
the radial part of the distance to a unit coefficient vector. -/
@[expose] public section
namespace Fourier.Radial
open Cert Nearest Finset Real

def far (j R d : ℕ) : Bool :=
  let u := (j*j + 25*d) * 10000000000
  decide (25*R ≤ u) && decide (100*j*j*d*10000000000^2 ≤ (u-25*R)^2)

def check (j R dl du : ℕ) : Bool :=
  (dl == 0 || (decide (25*(dl-1) ≤ j*j) && far j R (dl-1))) &&
  decide (j*j ≤ 25*(du+1)) && far j R (du+1)

theorem far_sound (j R d : ℕ) (hf : far j R d = true) :
    (R:ℝ)/10000000000 ≤ ((j:ℝ)/5 - √(d:ℝ))^2 := by
  let u := (j*j + 25*d) * 10000000000
  simp only [far, Bool.and_eq_true, decide_eq_true_eq] at hf
  have h : 25*R ≤ u := hf.1
  have hpos : 0 ≤ (u:ℝ) - 25 * R := sub_nonneg.mpr (by exact_mod_cast h)
  have hs : (100:ℝ)*j*j*d*10000000000^2 ≤ (((u-25*R:ℕ):ℝ))^2 := by
    exact_mod_cast hf.2
  rw [Nat.cast_sub h,Nat.cast_mul 25 R,Nat.cast_ofNat] at hs
  have hroot : 10*(j:ℝ)*√(d:ℝ)*10000000000 ≤ (u:ℝ) - 25 * R := by
    apply le_of_sq_le_sq _ hpos
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [hs]
  unfold u at hroot
  push_cast at hroot
  rw [sub_sq,Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith only [hroot]

theorem interval (j R dl du d : ℕ) (hc : check j R dl du = true)
    (hb : ((j:ℝ)/5 - √(d:ℝ))^2 < (R:ℝ)/10000000000) :
    dl ≤ d ∧ d ≤ du := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  constructor
  · by_contra! hd
    obtain ⟨he,hf⟩ := hc.1.1.resolve_left (by omega)
    have h : 25*((dl-1:ℕ):ℝ) ≤ (j:ℝ)*j := by exact_mod_cast he
    have hp : √((dl-1:ℕ):ℝ) ≤ (j:ℝ)/5 :=
      (Real.sqrt_le_left (by positivity)).mpr (by linarith only [h])
    have hm : √(d:ℝ) ≤ √((dl-1:ℕ):ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show d ≤ dl-1 by omega))
    exact hb.not_ge ((far_sound j R _ hf).trans
      (pow_le_pow_left₀ (sub_nonneg.mpr hp) (sub_le_sub_left hm _) 2))
  · by_contra! hd
    have h : (j:ℝ)*j ≤ 25*((du+1:ℕ):ℝ) := by exact_mod_cast hc.1.2
    have hp : (j:ℝ)/5 ≤ √((du+1:ℕ):ℝ) :=
      Real.le_sqrt_of_sq_le (by linarith only [h])
    have hm : √((du+1:ℕ):ℝ) ≤ √(d:ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show du+1 ≤ d by omega))
    have hf := far_sound j R _ hc.2
    rw [← neg_sq,neg_sub] at hb
    rw [← neg_sq,neg_sub] at hf
    exact hb.not_ge (hf.trans
      (pow_le_pow_left₀ (sub_nonneg.mpr hp) (sub_le_sub_right hm _) 2))

theorem sound {m : ℕ} (a : Fin m → ℝ) (hn : ∑ i,a i^2=1)
    (h k j R dl du : ℕ) (hk : h+k ≤ m) (hc : check j R dl du = true)
    (hbad : ((j:ℝ)/5)^2 + ((4*h+k : ℕ) : ℝ) -
       2*((j:ℝ)/5)*(Prefix a h + Prefix a (h+k)) < (R:ℝ)/10000000000) :
    dl ≤ 4*h+k ∧ 4*h+k ≤ du := by
  have he := sum_mul_sq_le_sq_mul_sq univ a (fun i => (label h k i:ℝ))
  rw [hn,one_mul,label_sq h k hk,label_score] at he
  have hh := Real.le_sqrt_of_sq_le he
  apply interval j R dl du _ hc
  refine lt_of_le_of_lt ?_ hbad
  rw [sub_sq,Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2*((j:ℝ)/5))]

end Fourier.Radial
