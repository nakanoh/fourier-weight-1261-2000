module
public import Fourier.Phase1.ShiftRadius

@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions
namespace Fourier.Blocks
open Real
variable {k n m : ℕ} {r : Row}

def bal (k : ℕ) := (k:ℝ)*(k-2)/(2*(k-1)^2)

theorem bal_range (hk : 2 ≤ k) : 0 ≤ bal k ∧ bal k ≤ 1/2 := by
  have hh : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h2 : 0 ≤ (k:ℝ)-2 := by linarith
  have h1 : 0 < (k:ℝ)-1 := by linarith
  unfold bal
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    linarith

theorem balanced_shift (hb : BalancedBound) (hk : 2 ≤ k) (he : k%2=0)
    (c : Fin k → ℝ) (t : Fin n → ℝ) (s V : ℝ) (hv : 2*bal k*V ≤ s^2) :
    (mass 0 k : ℝ)*√(bal k * (V + cen c + ∑ i, t i^2)) ≤
    𝔼 y, if signedSum y = 0 then 𝔼 z, |s + form c y + form t z| else 0 := by
  have hm := hb hk he c t s
  rw [balanced_mass _ he,← univ_product_univ,expect_product] at hm
  refine le_trans ?_ (le_trans hm ?_)
  · apply mul_le_mul_of_nonneg_left _ (mass_pos _ _)
    apply sqrt_le_sqrt
    have hl := mul_le_mul_of_nonneg_right (bal_range hk).2
      (sum_nonneg (s := univ) fun i _ => sq_nonneg (t i))
    change _ ≤ bal k * cen c + _
    linarith only [hv,hl]
  · apply expect_le_expect
    intro y _
    by_cases h : signedSum y = 0 <;> simp [h]

theorem zero_bound (hb : BalancedBound) (hk : 2 ≤ k) (he : k%2=0)
    (b : Fin 0 → ℝ) (c : Fin k → ℝ) (t : Fin n → ℝ) :
    (mass 0 k : ℝ)*√(bal k * (cen c + ∑ i, t i^2)) ≤ tied b c t := by
  have hg := balanced_shift hb hk he c t 0 0 (by simp)
  simpa [tied, signedSum, form] using hg

theorem zero_tie (hb : BalancedBound) (hr : r ∈ rows) (hz : r.h = 0)
    (a : Fin m → ℝ) (hm : r.h+r.k ≤ m) (ha : ∑ i, a i^2 = 1) : TieBound a r := by
  apply (tie_iff a hm hr (heavy_moment hm hr)).mp
  apply (equal_iff a hm hr hz).mpr
  obtain ⟨q,b,c,t,hn,_,_,hs,ht⟩ := split_slice hm a
  obtain ⟨hk,he,_⟩ := row_parameters hr
  have hsc : (r.scoreSq : ℝ) = (mass 0 r.k : ℝ)^2 * bal r.k := by
    rw [Row.scoreSq,ite_eq_left hz,balancedSq,bal]
    push_cast
    ring
  rw [ht,hs,dval,hsc]
  rw [ha] at hn
  generalize r.h = h at hz b hn ⊢
  subst h
  simp only [Finset.univ_eq_empty, sum_empty,zero_add,mul_zero,Nat.cast_zero] at hn ⊢
  have eg : 1 - (∑ i,c i)^2/(r.k:ℝ) = cen c + ∑ i,t i^2 := by
    unfold cen
    linarith only [hn]
  rw [eg,sqrt_mul (sq_nonneg _),sqrt_sq (mass_pos _ _)]
  refine le_trans (le_of_eq ?_) (zero_bound hb hk he b c t)
  rw [sqrt_mul (bal_range hk).1]
  ring
end Fourier.Blocks
