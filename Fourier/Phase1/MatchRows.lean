module
public import Fourier.Phase1.MatchTie

/-! The tie lower estimate for all 186 positive-exponent rows. -/
@[expose] public section
noncomputable section
namespace Fourier.Match
open Books.AnalysisOfBooleanFunctions Fourier.Blocks Finset
open scoped BigOperators
variable {h k n : ℕ}

lemma tie_linear (h k : ℕ) (hk : k%2=0) (A B : ℝ) :
    onTie h k (fun x => A - B * |x|) = A * mass h k - B * moment h k := by
  rw [← tie_mass h k hk, ← tie_moment h k hk]
  simp only [onTie,mul_expect,← expect_sub_distrib]
  apply expect_congr rfl
  intro x _
  apply expect_congr rfl
  intro y _
  split <;> ring

lemma tie_shift (h k : ℕ) (hk : k%2=0) (A : ℝ) :
    onTie h k (fun x => |x| * A) = (moment h k : ℝ) * A := by
  simpa only [zero_mul, zero_sub, neg_mul, neg_neg, mul_comm A] using tie_linear h k hk 0 (-A)

lemma tie_const (h k : ℕ) (hk : k%2=0) (A : ℝ) :
    onTie h k (fun _ => A) = (mass h k : ℝ) * A := by
  simpa [mul_comm A] using tie_linear h k hk A 0

lemma tie_center (h k : ℕ) (hk : k%2=0) (d l V : ℝ) :
    onTie h k (fun x => ((d-l*|x|)/(d-1))*Real.sqrt V/2) =
      ((d*mass h k-l*moment h k)/(d-1))*Real.sqrt V/2 := by
  have e : (fun x : ℝ => ((d-l*|x|)/(d-1))*Real.sqrt V/2) =
      fun x => d/(d-1)*Real.sqrt V/2 - (l/(d-1)*Real.sqrt V/2)*|x| := by
    funext x; ring
  rw [e,tie_linear _ _ hk]
  ring

theorem aggregated (b : Fin h → ℝ) (c : Fin k → ℝ) (t : Fin n → ℝ) (hk : k%2=0) :
    Real.sqrt (
      (((h:ℝ)*mass h k - moment h k)/(h-1))^2 * cen b/4 +
      (((k:ℝ)*mass h k - 2*moment h k)/(k-1))^2 * cen c/4 +
      (mass h k : ℝ)^2 * (∑ i,t i^2)/2 +
      (moment h k : ℝ)^2/2 * ((∑ i,b i)/h - 2*(∑ i,c i)/k)^2) ≤ tied b c t := by
  have hj := onTie_jensen h k
    (fun a => (((h:ℝ)-1*|a|)/(h-1))*Real.sqrt (cen b)/2)
    (fun a => (((k:ℝ)-2*|a|)/(k-1))*Real.sqrt (cen c)/2)
    (fun _ => Real.sqrt ((∑ i,t i^2)/2))
    (fun a => |a| * (((∑ i,b i)/h - 2*(∑ i,c i)/k)/Real.sqrt 2))
  rw [tie_center _ _ hk, tie_center _ _ hk, tie_const _ _ hk,tie_shift _ _ hk] at hj
  simp only [one_mul] at hj
  refine le_trans ?_ (hj.trans (tied_lower b c t))
  apply Real.sqrt_le_sqrt
  have hv : 0 ≤ (∑ i,t i^2)/2 := by positivity
  simp only [div_pow, mul_pow, Real.sq_sqrt (cen_nonneg b), Real.sq_sqrt (cen_nonneg c),
    Real.sq_sqrt hv,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact le_of_eq (by ring)

theorem row_limits (r : Row) (hr : r ∈ rows) (he : 0 < r.e) :
    0 < r.h ∧ 4 * (r.ellSq : ℝ) ≤ (mass r.h r.k : ℝ)^2 ∧
    (r.h = 1 ∨ 4*(r.ellSq : ℝ)*(r.h - 1 : ℝ)^2 ≤
      ((r.h : ℝ)*mass r.h r.k - moment r.h r.k)^2) ∧
    4*(r.ellSq : ℝ)*(r.k - 1 : ℝ)^2 ≤ ((r.k : ℝ)*mass r.h r.k - 2*moment r.h r.k)^2 := by
  have h := row_branch hr
  unfold Row.branch at h
  have h0 : r.h ≠ 0 := by
    intro hz
    rw [ite_eq_left hz] at h
    exact he.ne (of_decide_eq_true h).1.symm
  rw [ite_eq_right h0, ite_eq_right he.ne', ite_eq_right (by omega : r.e ≠ -2)] at h
  unfold Row.ellCheck at h
  have hp := (Bool.and_eq_true_iff.mp h).2
  rw [ite_eq_right (by omega : r.e ≠ -1)] at hp
  obtain ⟨_,hp,hq,_,hs⟩ := of_decide_eq_true hp
  have ht := (Rat.cast_le (K := ℝ)).mpr hp
  have hu := (Rat.cast_le (K := ℝ)).mpr hs
  push_cast at ht hu
  refine ⟨Nat.pos_of_ne_zero h0,ht,?_,hu⟩
  rcases hq with hh|hh
  · exact Or.inl hh
  have hv := (Rat.cast_le (K := ℝ)).mpr hh.2
  push_cast at hv
  exact Or.inr hv

lemma row_center {E u v d : ℝ} (hv : 0 ≤ v) (hd : 1 < d)
    (hu : 4*E*(d-1)^2 ≤ u^2) : E*v ≤ (u/(d-1))^2 * v/4 := by
  rw [div_pow,div_mul_eq_mul_div, div_div,le_div_iff₀ (by have := sub_pos.mpr hd; positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu hv]

theorem positive (b : Fin h → ℝ) (c : Fin k → ℝ) (t : Fin n → ℝ)
    (r : Row) (hr : r ∈ rows) (hh : r.h = h) (hk : r.k = k) (he : 0 < r.e) :
    Real.sqrt ((r.ellSq : ℝ) * (cen b + cen c + ∑ i, t i^2) +
      ((moment h k : ℝ)^2/2) * ((∑ i,b i)/h - 2*(∑ i,c i)/k)^2) ≤ tied b c t := by
  obtain ⟨hhp,hp,hq,hs⟩ := row_limits r hr he
  obtain ⟨hkp,hke,_⟩ := row_parameters hr
  rw [hh,hk] at hp hq hs
  rw [hh] at hhp
  rw [hk] at hkp hke
  clear hh hk
  refine le_trans ?_ (aggregated b c t hke)
  apply Real.sqrt_le_sqrt
  rw [mul_add,mul_add]
  apply add_le_add_left
  apply add_le_add
  · apply add_le_add
    · rcases hq with h1 | h1
      · subst h
        rw [cen_one,mul_zero,mul_zero,zero_div]
      · by_cases e : h = 1
        · subst h
          rw [cen_one,mul_zero,mul_zero,zero_div]
        exact row_center (cen_nonneg b) (by exact_mod_cast (show 1 < h by omega)) h1
    · exact row_center (cen_nonneg c) (by exact_mod_cast (show 1 < k by omega)) hs
  · have ht : 0 ≤ ∑ i,t i^2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [mul_le_mul_of_nonneg_right hp ht,
      mul_nonneg (sq_nonneg (mass h k : ℝ)) ht]

end Fourier.Match
