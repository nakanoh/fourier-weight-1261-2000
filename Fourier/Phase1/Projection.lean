module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Projection onto a block direction

The vector `b` is the vector of first moments of the sign function. Its
component along `ν` is at most `Fν`. A lower bound on `a · b` with a tie
contribution `S` can therefore be projected at any smaller score `C`.
The argument uses the unnormalized residual to avoid dividing by its length.
-/

@[expose] public section
noncomputable section

namespace Fourier.Projection

variable {ι : Type*} [Fintype ι]

def pair (x y : ι → ℝ) : ℝ := ∑ i, x i * y i

theorem pair_comm (x y : ι → ℝ) : pair x y = pair y x := by
  simp only [pair, mul_comm]

theorem pair_linear (s t : ℝ) (x y z : ι → ℝ) :
    pair (fun i => s * x i + t * y i) z = s * pair x z + t * pair y z := by
  simp only [pair, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

theorem pair_norm (s t : ℝ) (x y : ι → ℝ) :
    pair (fun i => s * x i + t * y i) (fun i => s * x i + t * y i) =
      s ^ 2 * pair x x + 2 * s * t * pair x y + t ^ 2 * pair y y := by
  rw [pair_linear, pair_comm x, pair_comm y, pair_linear, pair_linear, pair_comm y x]
  ring

theorem pair_cauchy (x y : ι → ℝ) : pair x y ≤ √(pair x x) * √(pair y y) := by
  simpa only [pair, sq] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y

/-- `A` is the score against the integer block, `d` its squared length.
The strict gap is needed to infer a residual bound from a support inequality. -/
theorem project (a ν b : ι → ℝ) {A d C Fν S : ℝ}
    (ha : pair a a = 1) (hd : 0 < d) (hν : pair ν ν = d)
    (hA : pair a ν = A) (hgap : A ^ 2 < d)
    (hC : 0 ≤ C) (hCA : C ≤ A) (hcap : pair ν b ≤ Fν)
    (hlower : A / d * Fν + √(1 - A ^ 2 / d) * S ≤ pair a b) :
    C / d * Fν + √(1 - C ^ 2 / d) * S ≤ √(pair b b) := by
  let t := √(1 - A ^ 2 / d)
  let u := √(1 - C ^ 2 / d)
  have ht : 0 < 1 - A ^ 2 / d := sub_pos.mpr ((div_lt_one hd).mpr hgap)
  have htu : 1 - A ^ 2 / d ≤ 1 - C ^ 2 / d :=
    sub_le_sub_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hC hCA 2) hd.le) _
  have htpos : 0 < t := Real.sqrt_pos.mpr ht
  have hule : t ≤ u := Real.sqrt_le_sqrt htu
  have hu : 0 < u := htpos.trans_le hule
  have ht2 : t ^ 2 = 1 - A ^ 2 / d := Real.sq_sqrt ht.le
  have hu2 : u ^ 2 = 1 - C ^ 2 / d := Real.sq_sqrt (ht.le.trans htu)
  let r := fun i => 1 * a i + (-(A / d)) * ν i
  have hrν : pair r ν = 0 := by
    unfold r
    rw [pair_linear, hA, hν]
    field_simp
    ring
  have hrr : pair r r = t ^ 2 := by
    unfold r
    rw [pair_norm, ha, hA, hν, ht2]
    field_simp
    ring
  let v := fun i => u * r i + (t * (C / d)) * ν i
  have hv : pair v v = t ^ 2 := by
    unfold v
    rw [pair_norm, hrr, hrν, hν, hu2]
    field_simp
    ring
  have hcorr : t * (C / d) ≤ u * (A / d) :=
    mul_le_mul hule (div_le_div_of_nonneg_right hCA hd.le)
      (div_nonneg hC hd.le) hu.le
  apply le_of_mul_le_mul_left _ htpos
  refine le_trans (b := pair v b) ?_ ?_
  · unfold v
    rw [pair_linear]
    unfold r
    rw [pair_linear]
    change A / d * Fν + t * S ≤ pair a b at hlower
    change t * (C / d * Fν + u * S) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hlower hu.le,
      mul_nonneg (sub_nonneg.mpr hcorr) (sub_nonneg.mpr hcap)]
  · have h := pair_cauchy v b
    rw [hv, Real.sqrt_sq htpos.le] at h
    exact h


theorem pair_nonneg (x : ι → ℝ) : 0 ≤ pair x x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- If a signed event of mass `α` has first moments `U`, each fourth
moment in the direction of `U` is bounded above by three times its
variance squared. Here `H` is the second moment restricted to the event.
The two inequalities follow by applying Cauchy-Schwarz on the event. -/
theorem event_norm {m H α : ℝ} (hm : 0 ≤ m) (hα : 0 ≤ α)
    (hfirst : m ^ 2 ≤ α * H) (hsecond : H ^ 2 ≤ α * (3 * m ^ 2)) :
    m ≤ 16 / 5 * α ^ 2 + 15 / 64 * α := by
  rcases hm.eq_or_lt with hm0 | hmpos
  · rw [← hm0]
    positivity
  have hh : (m ^ 2) ^ 2 ≤ (α * H) ^ 2 := pow_le_pow_left₀ (sq_nonneg m) hfirst 2
  have h4 : m ^ 2 * m ^ 2 ≤ m ^ 2 * (3 * α ^ 3) := by
    linarith only [hh, mul_le_mul_of_nonneg_left hsecond (sq_nonneg α)]
  have h2 := le_of_mul_le_mul_left h4 (pow_pos hmpos 2)
  apply (sq_le_sq₀ hm (by positivity : (0 : ℝ) ≤ 16 / 5 * α ^ 2 + 15 / 64 * α)).mp
  linarith only [h2, sq_nonneg (16 / 5 * α ^ 2 - 15 / 64 * α)]

/-- The two-coordinate cut in the inductive argument.

Here `p` is the sum of the largest two coefficients, `σ` the length of
the residual, and `r` its unit vector. `T` records the first moments on
opposite signs (the difference coordinate has a factor `√2`), `U` those
of the large-tail event on equal signs. `hind` is the lower-dimensional
weight bound, `htie` is the lower absolute moment bound and `hevent`
is the fourth-moment estimate of `event_norm`. -/
theorem two_cut (r T U : ι → ℝ) {p σ α W : ℝ}
    (hσ : 0 < σ) (hσ2 : σ ^ 2 = 1 - p ^ 2 / 2) (hr : pair r r = 1)
    (hα : 0 ≤ α) (hind : 1261 / 2000 ≤ pair T T)
    (htie : 707 / 1000 ≤ pair r T)
    (htail : p * α ≤ σ * pair r U)
    (hevent : pair U U ≤ 16 / 5 * α ^ 2 + 15 / 64 * α)
    (hW : (1 - α) ^ 2 / 2 + pair (fun i => T i + U i) (fun i => T i + U i) / 4 ≤ W)
    (hsmall : W < 1261 / 2000) :
    p < 591 / 500 := by
  by_contra! hp
  have hpσ : 43 / 20 * σ ≤ p := by
    apply (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ 43 / 20 * σ)
        (by linarith only [hp] : 0 ≤ p)).mp
    linarith only [hσ2, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 591 / 500) hp 2]
  have hU : 43 / 20 * α ≤ pair r U := by
    apply le_of_mul_le_mul_left _ hσ
    linarith only [htail, mul_le_mul_of_nonneg_right hpσ hα]
  let V := fun i => 1 * T i + 4 * U i
  have hs : 707 / 1000 + 43 / 5 * α ≤ √(pair V V) := by
    have h := pair_cauchy V r
    rw [hr, Real.sqrt_one, mul_one] at h
    apply le_trans _ h
    unfold V
    rw [pair_linear, pair_comm T, pair_comm U]
    linarith only [htie, hU]
  have hs2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 707 / 1000 + 43 / 5 * α) hs 2
  rw [Real.sq_sqrt (pair_nonneg V)] at hs2
  unfold V at hs2
  rw [pair_norm] at hs2
  have hsum := pair_norm 1 1 T U
  simp only [one_mul] at hsum
  linarith only [hs2, hsum, hind, hevent, hW, hsmall, sq_nonneg (α - 66521 / 871200)]


/-- Chord bound for the three tied sign patterns on four coordinates.
`τ` is the normalized tail length and `y` the absolute normalized shift.
`z` is a lower certificate for the shifted first absolute moment, expressed
in units of 0.7071 times the residual length. -/
theorem chord {τ y z : ℝ}
    (ht : 0 ≤ τ) (ht1 : τ ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 5 / 3)
    (hz : 7 / 5 * y ≤ z) (hk : y ^ 2 + τ ^ 2 ≤ z ^ 2) :
    3 * y ^ 2 ≤ 4 * (1 + τ) * (z - τ) := by
  rcases le_total τ y with h|h
  · linarith only [mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ 28 - 15 * y by linarith only [hy1]),
      mul_nonneg ht (show 0 ≤ 8 + 13 * y - 20 * τ by linarith only [h, ht1]),
      mul_le_mul_of_nonneg_left hz (show 0 ≤ 1 + τ by linarith only [ht])]
  · rcases le_total z (3 / 2 * τ) with hzt|hzt
    · have hzt' : τ ≤ z := by
        apply (sq_le_sq₀ ht (by linarith only [hy, hz] : 0 ≤ z)).mp
        linarith only [hk, sq_nonneg y]
      linarith only [hk, mul_nonneg (sub_nonneg.mpr hzt')
        (show 0 ≤ 4 * (1 + τ) - 3 * (z + τ) by linarith only [hzt, ht1])]
    · linarith only [pow_le_pow_left₀ hy h 2,
        mul_nonneg ht (sub_nonneg.mpr ht1), ht,
        mul_le_mul_of_nonneg_left hzt (show 0 ≤ 1 + τ by linarith only [ht])]

theorem three_ties {τ y₁ y₂ y₃ z₁ z₂ z₃ : ℝ}
    (ht : 0 ≤ τ)
    (hn : y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = 4 * (1 - τ ^ 2))
    (h₁ : 3 * y₁ ^ 2 ≤ 4 * (1 + τ) * (z₁ - τ))
    (h₂ : 3 * y₂ ^ 2 ≤ 4 * (1 + τ) * (z₂ - τ))
    (h₃ : 3 * y₃ ^ 2 ≤ 4 * (1 + τ) * (z₃ - τ)) :
    3 ≤ z₁ + z₂ + z₃ := by
  apply le_of_mul_le_mul_left _ (show 0 < 1 + τ by linarith only [ht])
  linarith only [hn, h₁, h₂, h₃]

/-- If the first tied shift dominates, project instead along the two
successive pair sums. `P` and `Q` are the corresponding sums of first
moments. The residual contribution `R` is measured in a unit direction
orthogonal to both pairs. -/
theorem dominant_cut {p q δ P Q R W : ℝ}
    (hp : p < 591 / 500) (hlarge : 921 / 500 ≤ p + q)
    (hδ : 0 < δ) (hdom : 3 * δ ≤ p - q)
    (hP : P ≤ 1) (hPQ : P + Q ≤ 3 / 2)
    (hs : p / 2 + q / 4 + 7 / 40 * δ ≤ p / 2 * P + q / 2 * Q + δ * R)
    (hw : P ^ 2 / 2 + Q ^ 2 / 2 + R ^ 2 ≤ W) :
    1261 / 2000 ≤ W := by
  have hpq : 0 ≤ p / 2 - q / 2 - 10 / 7 * δ := by linarith only [hdom, hδ]
  have hq : 0 ≤ q / 2 - 10 / 7 * δ := by linarith only [hdom, hp, hlarge, hδ]
  have h : 1 / 2 + 1 / 8 + (7 / 40 : ℝ) ^ 2 ≤ P / 2 + Q / 4 + 7 / 40 * R := by
    apply le_of_mul_le_mul_left _ hδ
    linarith only [hs, mul_le_mul_of_nonneg_left hP hpq, mul_le_mul_of_nonneg_left hPQ hq]
  linarith only [h, hw, sq_nonneg (P - 1), sq_nonneg (Q - 1 / 2), sq_nonneg (R - 7 / 40)]

/-- In the complementary case all three absolute shifts are small enough
for the chord bound. -/
theorem shift_le {p q δ σ y : ℝ}
    (hσ : 0 < σ) (hn : σ ^ 2 = δ ^ 2 + (p - q) ^ 2 / 4)
    (hy : σ * y ≤ p - q) (hpq : q ≤ p) (hdom : p - q ≤ 3 * δ) :
    y ≤ 5 / 3 := by
  apply le_of_mul_le_mul_left _ hσ
  refine le_trans hy ?_
  apply (sq_le_sq₀ (sub_nonneg.mpr hpq) (by positivity : (0:ℝ) ≤ σ * (5 / 3))).mp
  linarith only [hn, pow_le_pow_left₀ (sub_nonneg.mpr hpq) hdom 2, sq_nonneg δ]

/-- The numerical part of the four-coordinate cut with a lower bound
on the contribution of the three tie patterns. -/
theorem four_cut (a ν b : ι → ℝ) {A z₁ z₂ z₃ : ℝ}
    (ha : pair a a = 1) (hν : pair ν ν = 4)
    (hA : pair a ν = A) (hgap : A ^ 2 < 4)
    (hcap : pair ν b ≤ 3 / 2)
    (htie : 3 ≤ z₁ + z₂ + z₃)
    (hlower : A / 4 * (3 / 2) + √(1 - A ^ 2 / 4) *
      (7071 / 10000 / 8 * (z₁ + z₂ + z₃)) ≤ pair a b)
    (hsmall : pair b b < 1261 / 2000) :
    A < 921 / 500 := by
  by_contra! hlarge
  have hproj := project a ν b ha (by norm_num : (0:ℝ) < 4) hν hA hgap
    (by norm_num : (0:ℝ) ≤ 921 / 500) hlarge hcap hlower
  have ht : (38956 : ℝ) / 100000 ≤ √(1 - (921 / 500) ^ 2 / 4) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  have hs : (7071 : ℝ) / 10000 / 8 * 3 ≤ 7071 / 10000 / 8 * (z₁ + z₂ + z₃) :=
    mul_le_mul_of_nonneg_left htie (by norm_num)
  have hb : √(pair b b) ≤ (794041 : ℝ) / 1000000 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, hsmall.le.trans (by norm_num)⟩
  linarith only [hproj, hb, mul_le_mul ht hs (by norm_num) (Real.sqrt_nonneg _)]


/-- A single sign assignment on which the block ties but the actual form
does not tie suffices for the strict gap used in the projection. -/
theorem strict_gap (a ν x : ι → ℝ) {A d : ℝ}
    (ha : pair a a = 1) (hd : 0 < d) (hν : pair ν ν = d)
    (hA : pair a ν = A) (hx : pair a x ≠ 0) (htie : pair ν x = 0) :
    A ^ 2 < d := by
  let r := fun i => 1 * a i + (-(A / d)) * ν i
  have hrr : pair r r = 1 - A ^ 2 / d := by
    unfold r
    rw [pair_norm, ha, hA, hν]
    field_simp
    ring
  have hrx : pair r x = pair a x := by
    unfold r
    rw [pair_linear, htie]
    ring
  have hc : pair r x ^ 2 ≤ pair r r * pair x x := by
    simpa only [pair, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ r x
  have hpos : 0 < pair r r := by
    by_contra! hle
    rw [hrx] at hc
    exact (sq_pos_of_ne_zero hx).not_ge
      (hc.trans (mul_nonpos_of_nonpos_of_nonneg hle (pair_nonneg x)))
  rw [hrr] at hpos
  exact (div_lt_one hd).mp (sub_pos.mp hpos)

open scoped BigOperators
open Finset
variable {Ω : Type*} [Fintype Ω]

/-- The first moments of a scalar function against a family of coordinates. -/
def moments (X : Ω → ι → ℝ) (f : Ω → ℝ) (i : ι) : ℝ := 𝔼 x, f x * X x i

theorem pair_moments (a : ι → ℝ) (X : Ω → ι → ℝ) (f : Ω → ℝ) :
    pair a (moments X f) = 𝔼 x, f x * pair a (X x) := by
  simp only [moments, pair, mul_expect, mul_sum, expect_sum_comm]
  apply sum_congr rfl
  intro i _
  apply expect_congr rfl
  intro x _
  ring

/-- Transfer the fourth-moment bound to the first moments of any signed
event taking values in `{-1,0,1}`. -/
theorem event_moments (X : Ω → ι → ℝ) (f : Ω → ℝ) (U : ι → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1 ∨ f x = -1)
    (hU : moments X f = U)
    (hfour : (𝔼 x, pair U (X x) ^ 4) ≤ 3 * pair U U ^ 2) :
    pair U U ≤ 16 / 5 * (𝔼 x, f x ^ 2) ^ 2 + 15 / 64 * 𝔼 x, f x ^ 2 := by
  let L := fun x => pair U (X x)
  have hα : 0 ≤ 𝔼 x, f x ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have hf₁ (x : Ω) : f x * (f x ^ 2 * L x) = f x * L x := by
    rcases hf x with h|h|h <;> simp [h]
  have hf₂ (x : Ω) : (f x ^ 2 * L x) ^ 2 = f x ^ 2 * L x ^ 2 := by
    rcases hf x with h|h|h <;> simp [h]
  have hf₃ (x : Ω) : (f x ^ 2) ^ 2 = f x ^ 2 := by
    rcases hf x with h|h|h <;> simp [h]
  have h₁ := expect_mul_sq_le_sq_mul_sq univ f (fun x => f x ^ 2 * L x)
  have h₂ := expect_mul_sq_le_sq_mul_sq univ (fun x => f x ^ 2) (fun x => L x ^ 2)
  have he : (𝔼 x, f x * L x) = pair U U := by
    simpa only [hU, L] using (pair_moments U X f).symm
  simp only [hf₁, hf₂, he] at h₁
  simp only [hf₃, show ∀ x, (L x ^ 2) ^ 2 = L x ^ 4 from fun x => by ring] at h₂
  exact event_norm (pair_nonneg U) hα h₁ (h₂.trans (mul_le_mul_of_nonneg_left hfour hα))

def signZero (v : ℝ) : ℝ := if v = 0 then 0 else if 0 < v then 1 else -1

theorem support_at_tie (v y : ℝ) :
    signZero v * y + (if v = 0 then |y| else 0) ≤ |y| := by
  by_cases h : v = 0
  · simp [signZero, h]
  by_cases hp : 0 < v
  · simpa only [signZero, h, hp, ite_true, ite_false, one_mul, add_zero] using le_abs_self y
  · simpa only [signZero, h, hp, ite_true, ite_false, neg_one_mul, add_zero, abs_neg] using le_abs_self (-y)

/-- Projection with an explicit average over the tie set. The defect
`B` permits the block sign moments to have an orthogonal component. For
equal nonzero block coefficients the usual symmetric bound has `B = 0`. -/
theorem project_moments (a ν : ι → ℝ) (X : Ω → ι → ℝ) (f : Ω → ℝ)
    {A d C S B : ℝ} (ha : pair a a = 1) (hd : 0 < d) (hν : pair ν ν = d)
    (hA : pair a ν = A) (hC : 0 ≤ C) (hCA : C ≤ A)
    (hf : ∀ x, |f x| = 1) (hsign : ∀ x, f x * pair a (X x) = |pair a (X x)|)
    (hwit : ∃ x, pair a (X x) ≠ 0 ∧ pair ν (X x) = 0)
    (hdir : A / d * (𝔼 x, |pair ν (X x)|) ≤
      pair a (moments X (fun x => signZero (pair ν (X x)))) + B)
    (htie : √(1 - A ^ 2 / d) * S + B ≤
      𝔼 x, if pair ν (X x) = 0 then |pair a (X x)| else 0) :
    C / d * (𝔼 x, |pair ν (X x)|) + √(1 - C ^ 2 / d) * S ≤
      √(pair (moments X f) (moments X f)) := by
  obtain ⟨x, hx, ht⟩ := hwit
  apply project a ν (moments X f) ha hd hν hA (strict_gap a ν (X x) ha hd hν hA hx ht) hC hCA
  · rw [pair_moments]
    apply expect_le_expect
    intro y _
    simpa only [abs_mul, hf, one_mul] using le_abs_self (f y * pair ν (X y))
  · rw [pair_moments] at hdir ⊢
    have h : (𝔼 y, (signZero (pair ν (X y)) * pair a (X y) +
        (if pair ν (X y) = 0 then |pair a (X y)| else 0))) ≤
        𝔼 y, f y * pair a (X y) := by
      apply expect_le_expect
      intro y _
      rw [hsign]
      exact support_at_tie _ _
    rw [expect_add_distrib] at h
    linarith only [hdir, htie, h]

/-- Average a scalar identity with its image under a permutation. -/
theorem flip_average [Nonempty Ω] (e : Ω ≃ Ω) (f : Ω → ℝ) (a : ℝ)
    (h : ∀ x, f x + f (e x) = 2 * a) : (𝔼 x, f x) = a := by
  have h₁ : (𝔼 x, f (e x)) = 𝔼 x, f x :=
    Fintype.expect_equiv e _ f fun _ => rfl
  have h₂ : (𝔼 x, (f x + f (e x))) = 2 * a := by
    simp only [h, Fintype.expect_const]
  rw [expect_add_distrib, h₁] at h₂
  linarith only [h₂]

/-- Fourth moment under independent sign flips. The hypothesis exhibits
a permutation reversing exactly one coordinate for each index. -/
theorem fourth_moment [Nonempty Ω] (X : Ω → ι → ℝ) (a : ι → ℝ)
    (hbit : ∀ x i, X x i = 1 ∨ X x i = -1)
    (hflip : ∀ i, ∃ e : Ω ≃ Ω, ∀ x, X (e x) i = -X x i ∧
      ∀ j, j ≠ i → X (e x) j = X x j) :
    (𝔼 x, pair a (X x) ^ 4) ≤ 3 * pair a a ^ 2 := by
  let L := fun x => pair a (X x)
  have hrev (i : ι) : ∃ e : Ω ≃ Ω, ∀ x, X (e x) i = -X x i ∧
      L (e x) = L x - 2 * a i * X x i := by
    obtain ⟨e, he⟩ := hflip i
    refine ⟨e, fun x => ⟨(he x).1, ?_⟩⟩
    apply eq_sub_iff_add_eq.mpr
    have hdiff : L x - L (e x) = 2 * a i * X x i := by
      unfold L pair
      rw [← sum_sub_distrib, sum_eq_single i]
      · rw [(he x).1]
        ring
      · intro j _ hj
        rw [(he x).2 j hj, sub_self]
      · simp
    linarith only [hdiff]
  have hfirst : moments X L = a := by
    funext i
    obtain ⟨e, he⟩ := hrev i
    apply flip_average e (fun x => L x * X x i)
    intro x
    rw [(he x).1, (he x).2]
    rcases hbit x i with h|h <;> rw [h] <;> ring
  have hsecond : (𝔼 x, L x ^ 2) = pair a a := by
    simp only [sq]
    exact (pair_moments a X L).symm.trans (congrArg (pair a) hfirst)
  have hcubic (i : ι) : moments X (fun x => L x ^ 3) i =
      3 * a i * pair a a - 2 * a i ^ 3 := by
    obtain ⟨e, he⟩ := hrev i
    have h : (𝔼 x, (L x ^ 3 * X x i - 3 * a i * L x ^ 2)) = -2 * a i ^ 3 := by
      apply flip_average e
      intro x
      rw [(he x).1, (he x).2]
      rcases hbit x i with h|h <;> rw [h] <;> ring
    rw [expect_sub_distrib, ← mul_expect, hsecond] at h
    unfold moments
    linarith only [h]
  have hm : (𝔼 x, pair a (X x) ^ 4) = pair a (moments X (fun x => L x ^ 3)) := by
    rw [pair_moments]
    apply expect_congr rfl
    intro x _
    unfold L
    ring
  rw [hm, sq, ← mul_assoc]
  change (∑ i, a i * moments X (fun x => L x ^ 3) i) ≤
    3 * pair a a * (∑ i, a i * a i)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [hcubic]
  linarith only [sq_nonneg (a i ^ 2)]

end Fourier.Projection
