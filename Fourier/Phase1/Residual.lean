module
public import Fourier.Phase1.BalancedCut

/-! Contrast and centered coordinates of a unit vector. -/
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions
namespace Fourier.Blocks
open Projection Real
variable {m n h k : ℕ} {r : Row}

def transverse (b : Fin h → ℝ) (c : Fin k → ℝ) (t : Fin n → ℝ) :=
  cen b + cen c + ∑ i, t i^2

def contrast (b : Fin h → ℝ) (c : Fin k → ℝ) :=
  (∑ i, b i)/h - 2*(∑ i, c i)/k

def factor (r : Row) : ℝ := if r.e = -1 then ((r.k:ℝ)-2)/r.k else 1

theorem transverse_nonneg (b : Fin h → ℝ) (c : Fin k → ℝ) (t : Fin n → ℝ) :
    0 ≤ transverse b c t :=
  add_nonneg (add_nonneg (cen_nonneg _) (cen_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _)

theorem residual {P Q h k d U V T : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hd : d = 4*h+k) (hn : 1 = U+V+T) :
    1 - (2*P+Q)^2/d = h*k/d*(P/h-2*Q/k)^2 + ((U-P^2/h)+(V-Q^2/k)+T) := by
  subst d
  calc
    _ = U+V+T - (2*P+Q)^2/(4*h+k) := by rw [← hn]
    _ = _ := by field_simp; ring

theorem dval (r : Row) : (r.d : ℝ) = 4*r.h+r.k := by
  unfold Row.d
  push_cast
  rfl

theorem dpos (hr : r ∈ rows) : 0 < (r.d : ℝ) := by
  have he := (Rat.cast_lt (K := ℝ)).mpr (row_parameters hr).2.2.2
  push_cast at he
  exact (sq_nonneg _).trans_lt he

theorem radius_id (hr : r ∈ rows) (hh : 0 < r.h) (u : ℝ) :
    (r.radiusSq : ℝ) * ((r.h:ℝ)*r.k/r.d*u^2) =
      (moment r.h r.k : ℝ)^2/2 * factor r * u^2 := by
  have h₁ : (0:ℝ) < r.h := by exact_mod_cast hh
  have h₂ : (0:ℝ) < r.k := by exact_mod_cast (show 0 < r.k by have := (row_parameters hr).1; omega)
  have hd := dpos hr
  unfold Row.radiusSq factor
  split_ifs <;> push_cast <;> field_simp

theorem ellipse_to_tie (hr : r ∈ rows) (he : 0 < r.e ∨ r.e = -1)
    (a : Fin m → ℝ) (hm : r.h+r.k ≤ m) (ha : ∑ i, a i^2 = 1)
    (hbound : ∀ {q : ℕ} (b : Fin r.h → ℝ) (c : Fin r.k → ℝ) (t : Fin q → ℝ),
      √((r.ellSq : ℝ)*transverse b c t + (moment r.h r.k : ℝ)^2/2 * factor r *
        (contrast b c)^2) ≤ tied b c t) : TieBound a r := by
  obtain ⟨q,b,c,t,hn,hp,hq,hs,ht⟩ := split_slice hm a
  rw [ha] at hn
  obtain ⟨hh,hk,hd,_⟩ := ellipsoid_parameters hr he
  have h₁ : (0:ℝ) < r.h := by exact_mod_cast hh
  have h₂ : (0:ℝ) < r.k := by exact_mod_cast hk
  let u := contrast b c
  let v := transverse b c t
  let x := √((r.h:ℝ)*r.k/r.d) * u
  have hx : x^2 = (r.h:ℝ)*r.k/r.d*u^2 := by
    unfold x
    rw [mul_pow,sq_sqrt (by positivity)]
  have hy : (√v)^2 = v := sq_sqrt (transverse_nonneg b c t)
  apply (tie_iff a hm hr (heavy_moment hm hr)).mp
  refine slice_of_block_sums a hr he hm hs ?_ (x := x) (y := √v) ?_ ?_ ?_
  · rw [signed_block a hm hr,blockLinear,hp,hq]
  · rw [hx]
    unfold u contrast
    field_simp
    ring
  · rw [hy,hx]
    exact residual h₁ h₂ (dval r) hn
  · rw [ht,hx,hy,radius_id hr hh]
    exact hbound b c t

end Fourier.Blocks
