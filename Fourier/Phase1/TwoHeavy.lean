module
public import Fourier.Phase1.TwoHeavyMean
public import Fourier.Phase1.Equal

/-!
# Two heavy coordinates

The heavy sum vanishes with probability one half. There the light signs
balance, and the tail and the heavy difference contribute to the centered
norm. On either extreme level the signed conditional mean controls the
contrast, leaving enough after subtracting the bias.
-/
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions Real
namespace Fourier.Blocks
variable {k n m : ℕ} {r : Row}

theorem two_lower (hb : BalancedBound) (hk : 2 ≤ k) (he : k%2=0)
    (b : Fin 2 → ℝ) (c : Fin k → ℝ) (t : Fin n → ℝ) :
    (mass 0 k : ℝ)/2 * √(bal k * transverse b c t) +
      (moment 2 k : ℝ) * |contrast b c| ≤ tied b c t := by
  let D := (mass 0 k : ℝ) * √(bal k * transverse b c t)
  have hm : (𝔼 x : Cube (Fin 2), if signedSum x = 0 then (1:ℝ) else 0) = 1/2 := by
    rw [balanced_mass _ (by decide), show mass 0 2 = (1:ℚ)/2 by decide +kernel]
    norm_num
  have eg : (mass 0 k : ℝ)/2 * √(bal k * transverse b c t) =
      (𝔼 x : Cube (Fin 2), if signedSum x = 0 then (1:ℝ) else 0)*D := by
    rw [hm]
    unfold D
    ring
  rw [eg,← tie_moment 2 k he, onTie,expect_mul,expect_mul,← expect_add_distrib]
  apply expect_le_expect
  intro x _
  by_cases hx : signedSum x = 0
  · have hv : 2 * bal k * cen b ≤ (form b x)^2 := by
      rw [two_zero b x hx]
      apply mul_le_mul_of_nonneg_right _ (cen_nonneg b)
      linarith only [(bal_range hk).2]
    simpa [hx,D,transverse] using balanced_shift hb hk he c t (form b x) (cen b) hv
  · rw [ite_eq_right hx,zero_mul,zero_add]
    have e : form b x - 2*signedSum x*(∑ i,c i)/k = signedSum x * contrast b c := by
      rw [two_full b x hx,contrast]
      push_cast
      ring
    have h := level_abs (by omega : 0 < k) (signedSum x) (form b x) c t
    rw [e,abs_mul,expect_mul] at h
    rw [expect_mul]
    simpa only [level,ite_mul,one_mul,zero_mul,mul_assoc] using h

theorem two_data (hr : r ∈ rows) (he : r.e = -2) :
    r.h = 2 ∧ 0 ≤ (r.gap : ℝ) ∧ 0 ≤ (r.scoreSq : ℝ) ∧
    (r.scoreSq : ℝ) ≤ ((mass 0 r.k : ℝ)/2)^2 * bal r.k ∧
    (r.scoreSq : ℝ) ≤ (r.gap : ℝ)^2/((r.h:ℝ)*r.k*r.d) := by
  have hv := row_branch hr
  unfold Row.branch at hv
  have hh : r.h ≠ 0 := by
    intro hz
    rw [ite_eq_left hz] at hv
    have := (of_decide_eq_true hv).1
    omega
  rw [ite_eq_right hh,ite_eq_right (by omega : r.e ≠ 0),ite_eq_left he] at hv
  obtain ⟨hh2,hk,_,hg⟩ := of_decide_eq_true hv
  have hsc : (r.scoreSq : ℝ) = min (((mass 0 r.k : ℝ)/2)^2 * bal r.k)
      ((r.gap : ℝ)^2/((r.h:ℝ)*r.k*r.d)) := by
    rw [Row.scoreSq,ite_eq_right hh,ite_eq_right (by omega : r.e ≠ 0),ite_eq_left he,
      Rat.cast_min,balancedSq,bal]
    push_cast
    congr 1
    ring
  rw [hsc]
  have hd := dpos hr
  have hb := (bal_range (by omega : 2 ≤ r.k)).1
  exact ⟨hh2,Rat.cast_nonneg.mpr hg,le_min (mul_nonneg (sq_nonneg _) hb)
    (by positivity),min_le_left _ _,min_le_right _ _⟩

theorem gap_cast (r : Row) :
    (r.gap : ℝ) = (moment r.h r.k : ℝ)*r.d -
      (r.h : ℝ)*r.k*|(heavy r.h r.k : ℝ)-2*light r.h r.k| := by
  have eq (v : ℚ) : Rat.abs v = |v| := by
    unfold Rat.abs
    split
    · rename_i h
      rw [abs_of_nonneg h]
    · rename_i h
      rw [abs_of_neg (lt_of_not_ge h)]
  rw [Row.gap,eq]
  push_cast
  rfl

theorem gap_bias (hr : r ∈ rows) (hh : 0 < r.h) (P Q : ℝ) :
    (2*P+Q) / r.d * (r.F : ℝ) - (P*heavy r.h r.k + Q*light r.h r.k) +
      (r.gap : ℝ)/r.d*|P/r.h-2*Q/r.k| ≤
      (moment r.h r.k : ℝ)*|P/r.h-2*Q/r.k| := by
  have hd := dpos hr
  have h1 : (0:ℝ) < r.h := by exact_mod_cast hh
  have h2 : (0:ℝ) < r.k := by
    exact_mod_cast (show 0 < r.k by have := (row_parameters hr).1; omega)
  let u := P/r.h-2*Q/r.k
  let v := (heavy r.h r.k : ℝ)-2*light r.h r.k
  have e : (2*P+Q) / r.d * (r.F : ℝ) - (P*heavy r.h r.k + Q*light r.h r.k) =
      ((r.h:ℝ)*r.k/r.d)*(-(u*v)) := by
    unfold Row.F u v
    push_cast
    field_simp
    rw [dval]
    ring
  have hu : -(u*v) ≤ |u| * |v| := by rw [← abs_mul]; exact neg_le_abs _
  rw [e,gap_cast]
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ ((r.h:ℝ)*r.k/r.d))) _) ?_
  change _ + ((moment r.h r.k : ℝ)*r.d - (r.h : ℝ)*r.k*|v|)/r.d * |u| ≤ _ * |u|
  apply le_of_eq
  field_simp
  ring

theorem gap_score (hr : r ∈ rows) (he : r.e = -2)
    (u v : ℝ) (hv : 0 ≤ v) :
    √((r.h:ℝ)*r.k/r.d*u^2+v) * √(r.scoreSq : ℝ) ≤
      (mass 0 r.k : ℝ)/2 * √(bal r.k * v) + (r.gap : ℝ)/r.d*|u| := by
  obtain ⟨hh,hg,h0,h1,h2⟩ := two_data hr he
  have hd := dpos hr
  have hp := mass_pos 0 r.k
  have hb := (bal_range (row_parameters hr).1).1
  have hhh : (0:ℝ) < r.h := by rw [hh]; norm_num
  have hkk : (0:ℝ) < r.k := by
    exact_mod_cast (show 0 < r.k by have := (row_parameters hr).1; omega)
  have c : (r.scoreSq : ℝ)*((r.h:ℝ)*r.k/r.d*u^2) ≤ ((r.gap : ℝ)/r.d*|u|)^2 := by
    refine le_trans (mul_le_mul_of_nonneg_right h2 (by positivity)) ?_
    rw [mul_pow,sq_abs]
    exact le_of_eq (by field_simp)
  have z : (r.scoreSq : ℝ)*v ≤ ((mass 0 r.k : ℝ)/2 * √(bal r.k * v))^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 hv
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt h0,add_sq]
  have hy : 0 ≤ 2*((mass 0 r.k : ℝ)/2 * √(bal r.k * v)) * ((r.gap : ℝ)/r.d*|u|) :=
    by positivity
  linarith only [c,z,hy]

theorem two_heavy_tie {r : Row} {m : ℕ} (hb : BalancedBound) (hr : r ∈ rows)
    (he : r.e = -2) (a : Fin m → ℝ) (hm : r.h+r.k ≤ m) (ha : ∑ i, a i^2 = 1) :
    TieBound a r := by
  obtain ⟨q,b,c,t,hn,hp,hq,hs,ht⟩ := split_slice hm a
  rw [ha] at hn
  obtain ⟨hh,_⟩ := two_data hr he
  have hh0 : 0 < r.h := by omega
  have hh1 : (0:ℝ) < r.h := by exact_mod_cast hh0
  obtain ⟨hk,hk2,_⟩ := row_parameters hr
  have hk1 : (0:ℝ) < r.k := by exact_mod_cast (by omega : 0 < r.k)
  have hres : 1-(2*(∑ i,b i)+(∑ i,c i))^2/(r.d:ℝ) =
      (r.h:ℝ)*r.k/r.d*(contrast b c)^2 + transverse b c t :=
    residual hh1 hk1 (dval r) hn
  have hlower : (mass 0 r.k : ℝ)/2 * √(bal r.k * transverse b c t) +
      (moment r.h r.k : ℝ) * |contrast b c| ≤ tied b c t := by
    generalize r.h = h at hh b ⊢
    subst h
    exact two_lower hb hk hk2 b c t
  have hg := gap_bias hr hh0 (∑ i,b i) (∑ i,c i)
  have hsc := gap_score hr he (contrast b c) (transverse b c t) (transverse_nonneg b c t)
  rw [TieBound,hs,ht,blockLinear,hp,hq,hres]
  unfold contrast at hlower hsc ⊢
  linarith only [hlower,hg,hsc]

end Fourier.Blocks
