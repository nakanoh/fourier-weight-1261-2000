module
public import Fourier.Phase2.Weights
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.NatFactorial
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
Real-variable estimates for the characteristic function of a signed sum.
All products and sums use finite index sets. Frequencies and coordinates use
units of π, except in the first two auxiliary results.
-/
@[expose] public section
noncomputable section
open Real Set
namespace Fourier.Trig

lemma mul_cos_le_sin {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π) : x * cos x ≤ sin x := by
  have hm : MonotoneOn (fun t : ℝ => sin t - t * cos t) (Icc 0 π) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 π)
    · fun_prop
    · fun_prop
    intro t ht
    have ht' : t ∈ Icc 0 π := interior_subset ht
    rw [((hasDerivAt_sin t).fun_sub ((hasDerivAt_id' t).fun_mul (hasDerivAt_cos t))).deriv]
    linarith [mul_nonneg ht'.1 (sin_nonneg_of_nonneg_of_le_pi ht'.1 ht'.2)]
  have h := hm (left_mem_Icc.mpr pi_pos.le) (show x ∈ Icc 0 π from ⟨hx,hx'⟩) hx
  simp only [sin_zero, zero_mul, sub_self, sub_nonneg] at h
  exact h

/-- After the Gaussian factor is taken out, the residual is decreasing. -/
theorem corrected_antitone :
    AntitoneOn (fun x : ℝ => cos x * exp (x ^ 2 / 2)) (Icc 0 (π / 2)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (π / 2))
  · fun_prop
  · fun_prop
  intro t ht
  have ht' : t ∈ Icc 0 (π / 2) := interior_subset ht
  have h₁ := mul_cos_le_sin ht'.1 (by linarith [ht'.2, pi_pos])
  rw [((hasDerivAt_cos t).fun_mul (((hasDerivAt_id' t).fun_pow 2).div_const 2).exp).deriv]
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) (exp_pos (t^2/2)).le]

theorem cos_le_gaussian_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π / 2) :
    cos y ≤ cos x * exp ((x ^ 2 - y ^ 2) / 2) := by
  have h := corrected_antitone ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy
  apply (mul_le_mul_iff_left₀ (exp_pos (y ^ 2 / 2))).mp
  rw [mul_assoc, ← exp_add, show (x ^ 2 - y ^ 2) / 2 + y ^ 2 / 2 = x ^ 2 / 2 by ring]
  exact h

lemma angle_mem {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1 / 2) :
    π * u ∈ Icc 0 (π / 2) :=
  ⟨mul_nonneg pi_pos.le hu, by
    simpa only [mul_one_div] using
      mul_le_mul_of_nonneg_left hv pi_pos.le⟩

lemma abs_cos_shift (t : ℝ) (k : ℕ) (ht : |t - k| ≤ 1 / 2) :
    |cos (π * t)| = cos (π * |t - k|) := by
  have ha := angle_mem (abs_nonneg _) ht
  have hb := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ha.1, pi_pos]) ha.2
  rw [← abs_of_nonneg hb, show π * |t - k| = |π * (t - k)| by rw [abs_mul, abs_pi], cos_abs,
    show π * (t - k) = π * t - k * π by ring, cos_sub_nat_mul_pi, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- A nonzero lower bound on distance to the integers may be retained as a cosine. -/
theorem abs_cos_le_of_nearest {t r : ℝ} {k : ℕ} (ht : |t - k| ≤ 1 / 2)
    (hr : 0 ≤ r) (hb : r ≤ |t - k|) :
    |cos (π * t)| ≤ cos (π * r) * exp (-(π ^ 2 / 2) * ((t - k) ^ 2 - r ^ 2)) := by
  rw [abs_cos_shift t k ht]
  have ha := angle_mem (abs_nonneg _) ht
  have h := cos_le_gaussian_of_le (mul_nonneg pi_pos.le hr)
    (mul_le_mul_of_nonneg_left hb pi_pos.le) ha.2
  rw [mul_pow π |t - k|, sq_abs] at h
  rw [show -(π ^ 2 / 2) * ((t - k) ^ 2 - r ^ 2) =
      ((π * r) ^ 2 - π ^ 2 * (t - k) ^ 2) / 2 by ring]
  exact h

theorem abs_cos_le_gaussian {t : ℝ} {k : ℕ} (ht : |t - k| ≤ 1 / 2) :
    |cos (π * t)| ≤ exp (-(π ^ 2 / 2) * (t - k) ^ 2) := by
  simpa using abs_cos_le_of_nearest ht (le_refl 0) (abs_nonneg _)

variable {ι : Type*} (s : Finset ι)

/-- A family of lower bounds on the distances may be used simultaneously. -/
theorem prod_corrected {t r : ι → ℝ} {k : ι → ℕ}
    (ht : ∀ i ∈ s, |t i - k i| ≤ 1 / 2)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hb : ∀ i ∈ s, r i ≤ |t i - k i|) :
    |∏ i ∈ s, cos (π * t i)| ≤ (∏ i ∈ s, cos (π * r i)) *
      exp (-(π ^ 2 / 2) * ((∑ i ∈ s, (t i - k i) ^ 2) - ∑ i ∈ s, r i ^ 2)) := by
  rw [Finset.abs_prod, ← Finset.sum_sub_distrib, Finset.mul_sum, exp_sum,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi =>
    abs_cos_le_of_nearest (ht i hi) (hr i hi) (hb i hi)

/-- Small-frequency bound using lower endpoints and normalization. -/
theorem prod_small {a l : ι → ℝ} {z : ℝ} (hz : 0 ≤ z)
    (hn : ∑ i ∈ s, a i ^ 2 = 1)
    (ha : ∀ i ∈ s, z * a i ≤ 1 / 2)
    (hl : ∀ i ∈ s, 0 ≤ l i) (hb : ∀ i ∈ s, l i ≤ a i) :
    |∏ i ∈ s, cos (π * (z * a i))| ≤ (∏ i ∈ s, cos (π * (z * l i))) *
      exp (-(π ^ 2 / 2) * (z ^ 2 * (1 - ∑ i ∈ s, l i ^ 2))) := by
  have hz' (i : ι) (hi : i ∈ s) : 0 ≤ z * a i :=
    mul_nonneg hz ((hl i hi).trans (hb i hi))
  have h := prod_corrected s (t := fun i => z * a i) (r := fun i => z * l i)
    (k := fun _ => 0) (by
      intro i hi
      simpa only [Nat.cast_zero, sub_zero, abs_of_nonneg (hz' i hi)] using ha i hi)
    (fun i hi => mul_nonneg hz (hl i hi)) (by
      intro i hi
      simpa only [Nat.cast_zero, sub_zero, abs_of_nonneg (hz' i hi)] using
        mul_le_mul_of_nonneg_left (hb i hi) hz)
  simp only [Nat.cast_zero, sub_zero, mul_pow, ← Finset.mul_sum, hn, mul_sub, mul_one] at h ⊢
  exact h

/-- The nearest-integer Gaussian bound, with an arbitrary certified distance. -/
theorem prod_gaussian {t : ι → ℝ} {k : ι → ℕ} {D : ℝ}
    (ht : ∀ i ∈ s, |t i - k i| ≤ 1 / 2)
    (hD : D ≤ ∑ i ∈ s, (t i - k i) ^ 2) :
    |∏ i ∈ s, cos (π * t i)| ≤ exp (-(π ^ 2 / 2) * D) := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ i ∈ s, exp (-(π ^ 2 / 2) * (t i - k i) ^ 2) :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi =>
        abs_cos_le_gaussian (ht i hi)
    _ ≤ _ := by
      rw [← exp_sum, ← Finset.mul_sum, exp_le_exp]
      exact mul_le_mul_of_nonpos_left hD (neg_nonpos.mpr (by positivity))

/-- Estimate the head with bounds valid throughout its box. -/
theorem prod_box {a r l u : ι → ℝ} {k : ι → ℕ} {z : ℝ}
    (ht : ∀ i ∈ s, |z * a i - k i| ≤ 1 / 2)
    (ha : ∀ i ∈ s, a i ∈ Icc (l i) (u i))
    (hr : ∀ i ∈ s, 0 ≤ r i)
    (hb : ∀ i ∈ s, ∀ x ∈ Icc (l i) (u i), ∀ j : ℕ, r i ≤ |z * x - j|) :
    |∏ i ∈ s, cos (π * (z * a i))| ≤ ∏ i ∈ s, cos (π * r i) := by
  rw [Finset.abs_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro i hi
  rw [abs_cos_shift _ _ (ht i hi)]
  have ha' := angle_mem (abs_nonneg _) (ht i hi)
  exact cos_le_cos_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (hr i hi))
    (by linarith [ha'.2, pi_pos]) (mul_le_mul_of_nonneg_left (hb i hi _ (ha i hi) _) pi_pos.le)

/-- Odd total parity of a nearest integer vector gives a nonpositive product. -/
theorem prod_nonpos_of_odd {t : ι → ℝ} {k : ι → ℕ}
    (ht : ∀ i ∈ s, |t i - k i| ≤ 1 / 2) (hp : Odd (∑ i ∈ s, k i)) :
    (∏ i ∈ s, cos (π * t i)) ≤ 0 := by
  have h : 0 ≤ ∏ i ∈ s, cos (π * t i - k i * π) := by
    apply Finset.prod_nonneg
    intro i hi
    have hm := abs_le.mp (ht i hi)
    apply cos_nonneg_of_neg_pi_div_two_le_of_le
    · linarith [mul_le_mul_of_nonneg_left hm.1 pi_pos.le]
    · linarith [mul_le_mul_of_nonneg_left hm.2 pi_pos.le]
  simp only [cos_sub_nat_mul_pi, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hp.neg_one_pow, neg_one_mul, neg_nonneg] at h
  exact h

/-- Expansion against a proposed integer vector. -/
theorem distance_formula {a : ι → ℝ} (k : ι → ℕ) (z : ℝ)
    (hn : ∑ i ∈ s, a i ^ 2 = 1) :
    (∑ i ∈ s, (z * a i - k i) ^ 2) = z ^ 2 + (∑ i ∈ s, (k i : ℝ) ^ 2)
       - 2 * z * ∑ i ∈ s, a i * k i := by
  calc
    _ = ∑ i ∈ s, (z ^ 2 * a i ^ 2 + (k i : ℝ) ^ 2 - 2 * z * (a i * k i)) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hn, mul_one]

/-- An upper bound on the dot product immediately yields a Gaussian estimate. -/
theorem prod_of_score {a : ι → ℝ} {k : ι → ℕ} {z C : ℝ}
    (hz : 0 ≤ z) (hn : ∑ i ∈ s, a i ^ 2 = 1)
    (ht : ∀ i ∈ s, |z * a i - k i| ≤ 1 / 2)
    (hC : (∑ i ∈ s, a i * k i) ≤ C) :
    |∏ i ∈ s, cos (π * (z * a i))| ≤
      exp (-(π ^ 2 / 2) * (z ^ 2 + (∑ i ∈ s, (k i : ℝ) ^ 2) - 2 * z * C)) := by
  apply prod_gaussian s ht
  rw [distance_formula s k z hn]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hC (by positivity)) _

/-- A uniform estimate once the integer norm is at least the largest frequency. -/
theorem prod_large {a : ι → ℝ} {k : ι → ℕ} {z B : ℝ}
    (hz : 0 ≤ z) (hB : z ≤ B) (hn : ∑ i ∈ s, a i ^ 2 = 1)
    (ht : ∀ i ∈ s, |z * a i - k i| ≤ 1 / 2)
    (hd : B ^ 2 ≤ ∑ i ∈ s, (k i : ℝ) ^ 2) :
    |∏ i ∈ s, cos (π * (z * a i))| ≤ exp (-(π ^ 2 / 2) * (B - z) ^ 2) := by
  apply prod_gaussian s ht
  rw [distance_formula s k z hn]
  let c := ∑ i ∈ s, a i * k i
  let d := ∑ i ∈ s, (k i : ℝ) ^ 2
  have hc : c ^ 2 ≤ d := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s a (fun i => (k i : ℝ))
    rwa [hn, one_mul] at h
  change (B - z) ^ 2 ≤ z ^ 2 + d - 2 * z * c
  rcases le_total c B with hcb | hbc
  · nlinarith only [mul_le_mul_of_nonneg_left hcb hz, show B ^ 2 ≤ d from hd]
  · nlinarith only [hc, mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hB),
      sq_nonneg (c-B)]

/-! ### Grid interpolation for the cosine polynomials -/



/-- Global Taylor upper bound with quadratic remainder, obtained from
the fact that the derivative of cos(t) - t²/2 is antitone. -/
theorem cos_tangent (x y : ℝ) :
    cos y ≤ cos x - sin x * (y - x) + (y - x) ^ 2 / 2 := by
  have hm : Monotone (fun t : ℝ => sin t + t) := by
    apply monotone_of_deriv_nonneg
    · fun_prop
    intro t
    rw [((hasDerivAt_sin t).fun_add (hasDerivAt_id' t)).deriv]
    linarith [neg_one_le_cos t]
  let f := fun t : ℝ => cos t - t ^ 2 / 2
  have hd (t : ℝ) : deriv f t = -sin t - t := by
    unfold f
    rw [((hasDerivAt_cos t).fun_sub (((hasDerivAt_id' t).fun_pow 2).div_const 2)).deriv]
    ring
  have hf : Differentiable ℝ f := by unfold f; fun_prop
  rcases le_total x y with h | h
  · have hc : Convex ℝ (Icc x y) := convex_Icc x y
    have h₁ : ∀ t ∈ interior (Icc x y), deriv f t ≤ -sin x - x := by
      intro t ht
      have ht' : t ∈ Icc x y := interior_subset ht
      rw [hd]
      linarith [show sin x + x ≤ sin t + t from hm ht'.1]
    have h₂ := hc.image_sub_le_mul_sub_of_deriv_le hf.continuous.continuousOn
      hf.differentiableOn h₁ x ⟨le_rfl,h⟩ y ⟨h,le_rfl⟩ h
    unfold f at h₂
    linarith only [h₂]
  · have hc : Convex ℝ (Icc y x) := convex_Icc y x
    have h₁ : ∀ t ∈ interior (Icc y x), -sin x - x ≤ deriv f t := by
      intro t ht
      have ht' : t ∈ Icc y x := interior_subset ht
      rw [hd]
      linarith [show sin t + t ≤ sin x + x from hm ht'.2]
    have h₂ := hc.mul_sub_le_image_sub_of_le_deriv hf.continuous.continuousOn
      hf.differentiableOn h₁ y ⟨le_rfl,h⟩ x ⟨h,le_rfl⟩ h
    unfold f at h₂
    linarith only [h₂]

variable (c ω : ι → ℝ)

def poly (y : ℝ) : ℝ := ∑ i ∈ s, c i * (1 - cos (ω i * y))

def slope (x : ℝ) : ℝ := ∑ i ∈ s, c i * sin (ω i * x) * ω i

theorem poly_tangent (hc : ∀ i ∈ s, 0 ≤ c i) (x y : ℝ) :
    poly s c ω x + slope s c ω x * (y - x) -
      (∑ i ∈ s, c i * ω i ^ 2) * ((y - x) ^ 2 / 2) ≤ poly s c ω y := by
  unfold poly slope
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  linarith only [mul_le_mul_of_nonneg_left (cos_tangent (ω i * x) (ω i * y)) (hc i hi)]

theorem cell (hc : ∀ i ∈ s, 0 ≤ c i) (hM : (∑ i ∈ s, c i * ω i ^ 2) ≤ 40)
    {a b x : ℝ} (hx : x ∈ Icc a b) (hw : b - a = 1 / 3200)
    (ha : poly s c ω a ≤ a + 1 / 10000000)
    (hb : poly s c ω b ≤ b + 1 / 10000000) :
    poly s c ω x ≤ x + 6 / 10000000 := by
  have hbound (t : ℝ) (ht : poly s c ω t ≤ t + 1 / 10000000) :
      poly s c ω x - x - 1 / 10000000 ≤
      (1 - slope s c ω x) * (t-x) + 20 * (t-x)^2 := by
    linarith only [ht, poly_tangent s c ω hc x t,
      mul_le_mul_of_nonneg_right hM (sq_nonneg (t-x))]
  have h1 := mul_le_mul_of_nonneg_left (hbound a ha) (sub_nonneg.mpr hx.2)
  have h2 := mul_le_mul_of_nonneg_left (hbound b hb) (sub_nonneg.mpr hx.1)
  have h3 : poly s c ω x - x - 1 / 10000000 ≤ 20 * (b-x) * (x-a) := by
    apply (mul_le_mul_iff_right₀ (show 0 < b - a by linarith only [hw])).mp
    linarith only [h1, h2]
  have h4 := congrArg (fun t : ℝ => t ^ 2) hw
  change (b-a)^2 = (1/3200 : ℝ)^2 at h4
  linarith only [h3, h4, sq_nonneg (a+b-2*x)]

/-- The moment condition uses only π ≤ 4. -/
theorem moment (j : ι → ℕ) (h : (∑ i ∈ s, c i * (j i : ℝ)^2) ≤ 62) :
    (∑ i ∈ s, c i * (π * j i / 5)^2) ≤ 40 := by
  have hπ : π^2 / 25 ≤ 16/25 := by nlinarith [pi_le_four, pi_pos]
  calc
    _ = (∑ i ∈ s, c i * (j i : ℝ)^2) * (π ^ 2 / 25) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ 62 * (π ^ 2 / 25) := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by linarith only [hπ]

/-- Every real argument is covered by the 16,001 grid points plus the tail. -/
theorem of_grid (hc : ∀ i ∈ s, 0 ≤ c i) (hM : (∑ i ∈ s, c i * ω i ^ 2) ≤ 40)
    (hs : 2 * (∑ i ∈ s, c i) ≤ 5)
    (hg : ∀ m : ℕ, m ≤ 16000 →
      poly s c ω (m / 3200) ≤ (m : ℝ) / 3200 + 1 / 10000000) (y : ℝ) :
    poly s c ω y ≤ |y| + 6 / 10000000 := by
  rcases le_or_gt 5 |y| with h | h
  · have h' : poly s c ω y ≤ 2 * (∑ i ∈ s, c i) := by
      unfold poly
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      linarith only [mul_le_mul_of_nonneg_left (neg_one_le_cos (ω i * y)) (hc i hi)]
    linarith only [h', hs, h]
  have he : poly s c ω y = poly s c ω |y| := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
    · simp [abs_of_nonpos hy, poly]
  rw [he]
  let m := ⌊3200 * |y|⌋₊
  have hn : 0 ≤ 3200 * |y| := by positivity
  have hm : m < 16000 := (Nat.floor_lt hn).mpr (by norm_num; linarith)
  refine cell s c ω hc hM ?_ ?_ (hg m hm.le) (hg (m+1) hm)
  · have hm₁ : (m : ℝ) ≤ 3200 * |y| := Nat.floor_le hn
    have hm₂ : 3200 * |y| < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [Nat.cast_add, Nat.cast_one]
    exact ⟨by linarith, by linarith⟩
  · rw [Nat.cast_add, Nat.cast_one]
    ring

/-- The true nearest integer may be chosen without any existence hypothesis.
In the small-coordinate branch its value belongs to {0,1,2}. -/
theorem nearest {t : ℝ} (ht : 0 ≤ t) :
    |t - (⌊t + 1 / 2⌋₊ : ℝ)| ≤ 1 / 2 ∧
    (t < 5 / 2 → ⌊t + 1 / 2⌋₊ ≤ 2) := by
  have hp : 0 ≤ t + 1 / 2 := by linarith
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith [Nat.floor_le hp]
  · linarith [Nat.lt_floor_add_one (t + 1 / 2)]
  · intro ht'
    apply Nat.lt_succ_iff.mp
    change ⌊t + 1 / 2⌋₊ < 3
    exact (Nat.floor_lt hp).mpr (by norm_num; linarith)

/-- A refinement of Cauchy by the distance to a multiple of the integer vector.
Each nonzero residual bound improves the ordinary estimate with r = 1/√d.
The inequality works at every positive rational r, so no square root
approximation is needed in a witness. -/
theorem score_cauchy {a δ : ι → ℝ} {k : ι → ℕ} {r : ℝ}
    (hn : ∑ i ∈ s, a i ^ 2 = 1) (hr : 0 < r)
    (hδ : ∀ i ∈ s, (δ i)^2 ≤ (a i - r * (k i : ℝ))^2) :
    (∑ i ∈ s, a i * k i) ≤
      (1 + r ^ 2 * (∑ i ∈ s, (k i : ℝ)^2) - ∑ i ∈ s, (δ i)^2) / (2 * r) := by
  have h := Finset.sum_le_sum hδ
  have he : (∑ i ∈ s, (a i - r * (k i : ℝ))^2) =
      1 + r ^ 2 * (∑ i ∈ s, (k i : ℝ)^2) - 2 * r * (∑ i ∈ s, a i * k i) := by
    calc
      _ = ∑ i ∈ s, (a i^2 + r ^ 2 * (k i : ℝ)^2 - 2 * r * (a i * k i)) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hn]
  rw [he] at h
  apply (le_div_iff₀ (by positivity : 0 < 2 * r)).mpr
  linarith only [h]

/-- Combine a distance-based box estimate on the head and a Gaussian tail. -/
theorem prod_box_tail [DecidableEq ι] (tail : Finset ι) (hd : Disjoint s tail)
    {a r l u : ι → ℝ} {k : ι → ℕ} {z T : ℝ}
    (ht : ∀ i ∈ s, |z * a i - k i| ≤ 1 / 2)
    (ha : ∀ i ∈ s, a i ∈ Icc (l i) (u i))
    (hr : ∀ i ∈ s, 0 ≤ r i)
    (hb : ∀ i ∈ s, ∀ x ∈ Icc (l i) (u i), ∀ j : ℕ, r i ≤ |z * x - j|)
    (hsmall : ∀ i ∈ tail, |z * a i| ≤ 1 / 2)
    (hmass : T ≤ ∑ i ∈ tail, a i ^ 2) :
    |∏ i ∈ s ∪ tail, cos (π * (z * a i))| ≤
      (∏ i ∈ s, cos (π * r i)) * exp (-(π ^ 2 / 2) * (z ^ 2 * T)) := by
  rw [Finset.prod_union hd, abs_mul]
  have hh := prod_box s ht ha hr hb
  apply mul_le_mul hh _ (abs_nonneg _) ((abs_nonneg _).trans hh)
  apply prod_gaussian tail (k := fun _ => 0)
  · simpa using hsmall
  · simpa only [Nat.cast_zero, sub_zero, mul_pow, ← Finset.mul_sum] using
      mul_le_mul_of_nonneg_left hmass (sq_nonneg z)

/-! ### Certified Taylor bounds -/

/-- The divided power x^n/n!. -/
def term (n : ℕ) (x : ℝ) := x ^ n / (n.factorial : ℝ)

lemma term_deriv (n : ℕ) (x : ℝ) : HasDerivAt (term (n+1)) (term n x) x := by
  have h := (hasDerivAt_pow (n + 1) x).div_const ((n+1).factorial : ℝ)
  have hp : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ hp] at h
  unfold term
  rw [Nat.factorial_succ, Nat.cast_mul]
  exact h

def cosSeries : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun x => cosSeries n x - (-1) ^ n * term (2 * n + 2) x

def sinSeries : ℕ → ℝ → ℝ
  | 0 => fun x => x
  | n+1 => fun x => sinSeries n x - (-1) ^ n * term (2 * n + 3) x

lemma sinSeries_deriv (n : ℕ) (x : ℝ) : HasDerivAt (sinSeries n) (cosSeries n x) x := by
  induction n with
  | zero => exact hasDerivAt_id' x
  | succ n ih =>
    exact ih.fun_sub ((term_deriv (2*n+2) x).const_mul ((-1 : ℝ) ^ n))

lemma cosSeries_deriv (n : ℕ) (x : ℝ) : HasDerivAt (cosSeries (n+1)) (-sinSeries n x) x := by
  induction n with
  | zero =>
    have h := (hasDerivAt_const x (1 : ℝ)).fun_sub
      ((term_deriv 1 x).const_mul ((-1 : ℝ) ^ 0))
    have he : (0 : ℝ) - (-1)^0 * term 1 x = -x := by simp [term]
    rw [he] at h
    exact h
  | succ n ih =>
    have h := ih.fun_sub ((term_deriv (2*n+3) x).const_mul ((-1 : ℝ) ^ (n+1)))
    rw [show -sinSeries n x - (-1)^(n+1) * term (2*n+3) x = -sinSeries (n+1) x by
      rw [sinSeries, pow_succ]; ring] at h
    rw [cosSeries, show 2 * (n + 1) + 2 = 2 * n + 3 + 1 by omega]
    exact h

lemma cosSeries_zero (n : ℕ) : cosSeries n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cosSeries, ih, term]

lemma sinSeries_zero (n : ℕ) : sinSeries n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sinSeries, ih, term]

lemma nonneg_primitive {f g : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, 0 ≤ x → 0 ≤ g x) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hf : Differentiable ℝ f := fun t => (hd t).differentiableAt
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hf.continuous.continuousOn hf.differentiableOn
    intro y hy
    rw [(hd y).deriv]
    exact hg y (interior_subset hy)
  have h := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx
  rwa [hz] at h

/-- Alternating Taylor bounds without a restriction on the radius. -/
theorem signed_cos_error (n : ℕ) : ∀ x : ℝ, 0 ≤ x →
    0 ≤ (-1 : ℝ)^n * (cosSeries n x - cos x) := by
  induction n with
  | zero =>
    intro x _
    simpa [cosSeries, sub_nonneg] using (cos_le_one x)
  | succ n ih =>
    have hs : ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1 : ℝ)^n * (sinSeries n x - sin x) := by
      apply nonneg_primitive (g := fun x => (-1 : ℝ)^n * (cosSeries n x - cos x))
      · simp [sinSeries_zero]
      · intro x
        exact ((sinSeries_deriv n x).fun_sub (hasDerivAt_sin x)).const_mul _
      · exact ih
    apply nonneg_primitive (g := fun x => (-1 : ℝ)^n * (sinSeries n x - sin x))
    · simp [cosSeries_zero]
    · intro x
      have h := ((cosSeries_deriv n x).fun_sub (hasDerivAt_cos x)).const_mul
        ((-1 : ℝ) ^ (n+1))
      rw [show (-1 : ℝ) ^ (n+1) * (-sinSeries n x - -sin x) =
        (-1 : ℝ)^n * (sinSeries n x - sin x) by rw [pow_succ]; ring] at h
      exact h
    · exact hs

theorem taylor_18_12 (x : ℝ) : cosSeries 9 |x| ≤ cos x ∧ cos x ≤ cosSeries 6 |x| := by
  have hl := signed_cos_error 9 |x| (abs_nonneg _)
  have hu := signed_cos_error 6 |x| (abs_nonneg _)
  rw [cos_abs] at hl hu
  norm_num at hl hu
  constructor <;> linarith

set_option maxHeartbeats 2000000 in
/-- The Taylor bounds also give a rational enclosure of π by locating
the first zero of cosine. -/
theorem pi_interval :
    314159265358 / 100000000000 ≤ π ∧ π ≤ 314159265360 / 100000000000 := by
  have h₁ : 0 < cosSeries 9 (157079632679 / 100000000000) := by
    norm_num [cosSeries, term]
  have h₂ : cosSeries 8 (157079632680 / 100000000000) < 0 := by
    norm_num [cosSeries, term]
  have h₃ := signed_cos_error 9 (157079632679 / 100000000000) (by norm_num)
  have h₄ := signed_cos_error 8 (157079632680 / 100000000000) (by norm_num)
  norm_num only [show (-1 : ℝ) ^ 9 = -1 by norm_num,
    show (-1 : ℝ) ^ 8 = 1 by norm_num, neg_one_mul, one_mul] at h₃ h₄
  constructor
  · by_contra! h
    have he := cos_nonpos_of_pi_div_two_le_of_le (x := 157079632679 / 100000000000)
      (by linarith only [h]) (by linarith only [two_le_pi])
    linarith only [he, h₁, h₃]
  · by_contra! h
    have he := cos_nonneg_of_neg_pi_div_two_le_of_le (x := 157079632680 / 100000000000)
      (by linarith only [pi_pos]) (by linarith only [h])
    linarith only [he, h₂, h₄]

def folded (n : ℕ) := min (n % 32000) (32000 - n % 32000)

theorem fold_cos (n : ℕ) : cos (π * n / 16000) = cos (π * folded n / 16000) := by
  have hm : (n % 32000 : ℕ) < 32000 := Nat.mod_lt _ (by decide)
  have he : ((n % 32000 : ℕ) : ℝ) + 32000 * ((n / 32000 : ℕ) : ℝ) = n := by
    exact_mod_cast Nat.mod_add_div n 32000
  rw [show π * n / 16000 = π * ((n % 32000 : ℕ) : ℝ) / 16000 +
       ((n / 32000 : ℕ) : ℝ) * (2 * π) by
        linarith only [congrArg (fun t => π * t) he], cos_add_nat_mul_two_pi]
  unfold folded
  rcases le_total (n % 32000) (32000 - n % 32000) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.cast_sub hm.le]
    rw [show π * ((32000 : ℕ) - ((n % 32000 : ℕ) : ℝ)) / 16000 =
       2 * π - π * ((n % 32000 : ℕ) : ℝ) / 16000 by norm_num; ring, cos_two_pi_sub]

/-- Rational lower bound used at an integral grid tick. -/
def tickLower (n : ℕ) : ℝ :=
  if folded n ≤ 8000 then
    cosSeries 9 (314159265360 / 100000000000 * folded n / 16000)
  else
    -cosSeries 6 (314159265358 / 100000000000 * ((16000 - folded n : ℕ) : ℝ) / 16000)

theorem tickLower_le (n : ℕ) : tickLower n ≤ cos (π * n / 16000) := by
  rw [fold_cos]
  have hw : folded n ≤ 16000 := by unfold folded; omega
  unfold tickLower
  split
  next h =>
    have hu : (folded n : ℝ) ≤ 8000 := by exact_mod_cast h
    have hpos : 0 ≤ (314159265360 / 100000000000 : ℝ) * folded n / 16000 := by positivity
    have h₁ := (taylor_18_12 (314159265360 / 100000000000 * folded n / 16000)).1
    rw [abs_of_nonneg hpos] at h₁
    refine h₁.trans (cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_)
    · linarith only [two_le_pi, hu]
    · linarith only [mul_le_mul_of_nonneg_right pi_interval.2
        (Nat.cast_nonneg (α := ℝ) (folded n))]
  next h =>
    let m := 16000 - folded n
    have hu : m ≤ 8000 := by unfold m; omega
    have hu' : (m : ℝ) ≤ 8000 := by exact_mod_cast hu
    have he : π * (m : ℝ) / 16000 = π - π * folded n / 16000 := by
      unfold m
      rw [Nat.cast_sub hw]
      norm_num
      ring
    have hpos : 0 ≤ (314159265358 / 100000000000 : ℝ) * m / 16000 := by positivity
    have h₁ := (taylor_18_12 (314159265358 / 100000000000 * m / 16000)).2
    rw [abs_of_nonneg hpos] at h₁
    have h₂ := cos_le_cos_of_nonneg_of_le_pi hpos
      (show π * (m : ℝ) / 16000 ≤ π by
        linarith only [pi_pos, mul_le_mul_of_nonneg_left hu' pi_pos.le])
      (by linarith only [mul_le_mul_of_nonneg_right pi_interval.1 (Nat.cast_nonneg (α := ℝ) m)])
    rw [he, cos_pi_sub] at h₂
    change -cosSeries 6 (314159265358 / 100000000000 * m / 16000) ≤ _
    linarith only [h₁, h₂]

theorem of_ticks (j : ι → ℕ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hM : (∑ i ∈ s, c i * (j i : ℝ)^2) ≤ 62)
    (hs : 2 * (∑ i ∈ s, c i) ≤ 5)
    (hg : ∀ m : ℕ, m ≤ 16000 →
      (∑ i ∈ s, c i * (1 - tickLower (j i * m))) ≤ (m : ℝ) / 3200 + 1 / 10000000)
    (y : ℝ) :
    poly s c (fun i => π * j i / 5) y ≤ |y| + 6 / 10000000 := by
  refine of_grid s c _ hc (moment s c j hM) hs ?_ y
  intro m hm
  refine le_trans ?_ (hg m hm)
  unfold poly
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hc i hi)
  apply sub_le_sub_left
  rw [show π * j i / 5 * (m / 3200) = π * ((j i * m : ℕ) : ℝ) / 16000 by
    rw [Nat.cast_mul]; ring]
  exact tickLower_le _

/-! ### Interface to the coefficient rows of the supplied certificate -/


lemma sum_raw (cs : List ℕ) :
    (∑ i : Fin cs.length, cs.get i) = cs.sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    change (∑ i : Fin (cs.length + 1), (c :: cs).get i) = c + cs.sum
    rw [Fin.sum_univ_succ]
    exact congrArg (c + ·) ih

lemma moment_raw (cs : List ℕ) (j : ℕ) :
    (∑ i : Fin cs.length, cs.get i * (i.val + j) ^ 2) = Fourier.Poly.moment cs j := by
  induction cs generalizing j with
  | nil => simp [Fourier.Poly.moment]
  | cons c cs ih =>
    change (∑ i : Fin (cs.length + 1), (c :: cs).get i * (i.val + j)^2) = _
    rw [Fin.sum_univ_succ, Fourier.Poly.moment, ← ih (j+1)]
    simp only [List.get_cons_zero, Fin.val_zero, zero_add, List.get_cons_succ', Fin.val_succ]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      rw [add_right_comm i.val 1 j, add_assoc]

def coeff (cs : List ℕ) (i : Fin cs.length) : ℝ := (cs.get i : ℝ) / 1000000000

def ticksOK (cs : List ℕ) : Prop :=
  ∀ m : ℕ, m ≤ 16000 →
    (∑ i : Fin cs.length, coeff cs i * (1 - tickLower ((i.val+1) * m))) ≤
      (m : ℝ) / 3200 + 1 / 10000000

/-- This theorem leaves precisely the finite endpoint inequalities for each row. -/
theorem of_weight_row (cs : List ℕ) (hcs : cs ∈ Fourier.Poly.weights)
    (hg : ticksOK cs) (y : ℝ) :
    poly Finset.univ (coeff cs) (fun i => π * ((i.val + 1 : ℕ) : ℝ) / 5) y ≤
      |y| + 6 / 10000000 := by
  refine of_ticks Finset.univ (coeff cs) (fun i => i.val + 1) ?_ ?_ ?_ hg y
  · intro i _
    unfold coeff
    positivity
  · have h : Fourier.Poly.moment cs 1 ≤ 62000000000 :=
      of_decide_eq_true (List.all_eq_true.mp Fourier.Poly.quadratic_moments cs hcs)
    rw [← moment_raw cs 1] at h
    unfold coeff
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000000)).mpr
    rw [show (62 : ℝ) * 1000000000 = 62000000000 by norm_num]
    exact_mod_cast h
  · have h : cs.sum ≤ 2500000000 :=
      of_decide_eq_true (List.all_eq_true.mp Fourier.Poly.total_mass cs hcs)
    rw [← sum_raw cs] at h
    unfold coeff
    rw [← Finset.sum_div]
    have hs : (∑ i : Fin cs.length, (cs.get i : ℝ)) ≤ 2500000000 := by exact_mod_cast h
    linarith only [hs]

end Fourier.Trig
