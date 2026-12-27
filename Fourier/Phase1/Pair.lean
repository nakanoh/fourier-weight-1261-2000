module
public import Fourier.Phase1.Normalize
public import Fourier.Phase1.Khintchine
public import Fourier.Phase1.Projection
public import Fourier.Phase3.RealTree
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The first two coefficients

For equal initial signs the exceptional event is detected by averaging
over both choices of the common sign. For opposite signs we obtain a
strict threshold function on one fewer coordinate. The only external
bounds used are a lower-dimensional induction hypothesis and a lower
estimate for the absolute first moment.
-/
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions Fourier.Projection Fourier.Cert
namespace Fourier.PairCut
variable {n : ℕ}

def same (x : Cube (Fin (n+1))) : Cube (Fin (n+2)) :=
  Fin.cons (x 0) x

def opposite (x : Cube (Fin (n+1))) : Cube (Fin (n+2)) :=
  Fin.cons (x 0 + 1) x

def tailForm (a : Fin (n+2) → ℝ) (x : Cube (Fin (n+1))) : ℝ :=
  ∑ i : Fin n, a i.succ.succ * bit (x i.succ)

def top (a : Fin (n+2) → ℝ) : ℝ := a 0 + a (0 : Fin (n+1)).succ

def diff (a : Fin (n+2) → ℝ) : ℝ := a (0 : Fin (n+1)).succ - a 0

def withHead (a : Fin (n+2) → ℝ) (t : ℝ) : Fin (n+1) → ℝ :=
  Fin.cons t (fun i => a i.succ.succ)

theorem same_form (a : Fin (n+2) → ℝ) (x : Cube (Fin (n+1))) :
    form a (same x) = tailForm a x + top a * bit (x 0) := by
  unfold form
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [same, Fin.cons_succ, Fin.cons_zero, tailForm, top]
  ring

theorem withHead_form (a : Fin (n+2) → ℝ) (t : ℝ) (x : Cube (Fin (n+1))) :
    form (withHead a t) x = t * bit (x 0) + tailForm a x := by
  unfold form
  rw [Fin.sum_univ_succ]
  simp only [withHead, Fin.cons_zero, Fin.cons_succ, tailForm]

theorem opposite_form (a : Fin (n+2) → ℝ) (x : Cube (Fin (n+1))) :
    form a (opposite x) = form (withHead a (diff a)) x := by
  rw [withHead_form]
  unfold form
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [opposite, Fin.cons_succ, Fin.cons_zero, tailForm, diff, bit_add, bit_one]
  ring

theorem bit_average (f : ZMod 2 → ℝ) (t : ZMod 2) :
    (𝔼 b, f b) = (f t + f (t+1)) / 2 := by
  apply flip_average (Equiv.addRight 1)
  intro b
  change f b + f (b+1) = _
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h b with rfl|rfl <;> rcases h t with rfl|rfl <;>
    simp only [zero_add, show (1:ZMod 2) + 1 = 0 from rfl] <;> ring

theorem split_mean (f : Cube (Fin (n+2)) → ℝ) :
    (𝔼 x, f x) = ((𝔼 x, f (same x)) + (𝔼 x, f (opposite x))) / 2 := by
  let e : Cube (Fin (n+1)) × ZMod 2 ≃ Cube (Fin (n+2)) :=
    (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => ZMod 2))
  have he := Fintype.expect_equiv e (fun x => f (e x)) f fun _ => rfl
  rw [← he, ← univ_product_univ, expect_product, ← expect_add_distrib, expect_div]
  apply expect_congr rfl
  intro x _
  exact bit_average (fun b => f (e (x,b))) (x 0)

theorem corr_first (g : Cube (Fin (n+2)) → ℝ) :
    corr g 0 = (corr (g ∘ same) 0 - corr (g ∘ opposite) 0) / 2 := by
  unfold corr
  rw [split_mean]
  simp only [same, opposite, Fin.cons_zero, Function.comp_apply, bit_add, bit_one,
    mul_one, mul_neg, expect_neg_distrib, sub_eq_add_neg]

theorem corr_next (g : Cube (Fin (n+2)) → ℝ) (i : Fin (n+1)) :
    corr g i.succ = (corr (g ∘ same) i + corr (g ∘ opposite) i) / 2 := by
  unfold corr
  rw [split_mean]
  simp only [same, opposite, Fin.cons_succ, Function.comp_apply]

def flip (n : ℕ) : Equiv.Perm (Cube (Fin (n+1))) :=
  Equiv.addRight (Pi.single 0 (1 : ZMod 2))

theorem flip_bit (x : Cube (Fin (n+1))) : bit (flip n x 0) = -bit (x 0) := by
  simp [flip, bit_add]

theorem flip_succ (x : Cube (Fin (n+1))) (i : Fin n) :
    flip n x i.succ = x i.succ := by
  simp [flip]

theorem flip_tail (a : Fin (n+2) → ℝ) (x : Cube (Fin (n+1))) :
    tailForm a (flip n x) = tailForm a x := by
  simp only [tailForm, flip_succ]

def event (G : Cube (Fin (n+1)) → ℝ) (x : Cube (Fin (n+1))) : ℝ :=
  (G x + G (flip n x)) / 2

def mass (G : Cube (Fin (n+1)) → ℝ) : ℝ := 𝔼 x, event G x ^ 2

theorem event_values (G : Cube (Fin (n+1)) → ℝ) (h : ∀ x, |G x| = 1)
    (x : Cube (Fin (n+1))) :
    event G x = 0 ∨ event G x = 1 ∨ event G x = -1 := by
  unfold event
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (h x) with hx|hx <;>
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (h (flip n x)) with hy|hy <;>
    norm_num [hx,hy]

theorem event_corr (G : Cube (Fin (n+1)) → ℝ) (i : Fin (n+1)) :
    corr (event G) i = (corr G i + corr (G ∘ flip n) i) / 2 := by
  unfold corr
  rw [← expect_add_distrib, expect_div]
  apply expect_congr rfl
  intro x _
  simp only [event, Function.comp_apply]
  ring

theorem flip_corr (G : Cube (Fin (n+1)) → ℝ) :
    corr (G ∘ flip n) 0 = -corr G 0 := by
  unfold corr
  rw [← expect_neg_distrib]
  apply Fintype.expect_equiv (flip n)
  intro x
  simp [flip_bit]

theorem event_zero (G : Cube (Fin (n+1)) → ℝ) : corr (event G) 0 = 0 := by
  rw [event_corr, flip_corr]
  ring

theorem event_succ (G : Cube (Fin (n+1)) → ℝ) (i : Fin n) :
    corr (event G) i.succ = corr G i.succ := by
  have h : corr (G ∘ flip n) i.succ = corr G i.succ := by
    apply Fintype.expect_equiv (flip n)
    intro x
    simp [flip_succ]
  rw [event_corr, h]
  ring

theorem threshold_pair {A B s p L : ℝ}
    (hp : 0 < p) (hA : |A| = 1) (hB : |B| = 1) (hs : s = 1 ∨ s = -1)
    (h₁ : 0 ≤ A * (L + p*s)) (h₂ : 0 ≤ B * (L + p*(-s))) :
    (A*s - B*s) / 2 = 1 - ((A+B)/2)^2 ∧
      p * ((A+B)/2)^2 ≤ (A+B)/2 * L := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hA with rfl|rfl <;>
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hB with rfl|rfl <;>
    rcases hs with rfl|rfl <;> constructor <;> linarith only [hp,h₁,h₂]

theorem event_properties (a : Fin (n+2) → ℝ) (G : Cube (Fin (n+1)) → ℝ)
    (hp : 0 < top a) (hg : ∀ x, |G x| = 1)
    (he : ∀ x, G x * form a (same x) = |form a (same x)|)
    (x : Cube (Fin (n+1))) :
    (G x * bit (x 0) - G (flip n x) * bit (x 0)) / 2 = 1 - event G x ^ 2 ∧
      top a * event G x ^ 2 ≤ event G x * tailForm a x := by
  have h (y) : 0 ≤ G y * (tailForm a y + top a * bit (y 0)) := by
    rw [← same_form, he]
    exact abs_nonneg _
  have h' := h (flip n x)
  rw [flip_bit, flip_tail] at h'
  exact threshold_pair hp (hg x) (hg _) (bit_cases _) (h x) h'

theorem event_head (a : Fin (n+2) → ℝ) (G : Cube (Fin (n+1)) → ℝ)
    (hp : 0 < top a) (hg : ∀ x, |G x| = 1)
    (he : ∀ x, G x * form a (same x) = |form a (same x)|) :
    corr G 0 = 1 - mass G := by
  have h : (corr G 0 - corr (G ∘ flip n) 0) / 2 = 1 - mass G := by
    have heq := expect_congr (s := univ) rfl (fun x _ => (event_properties a G hp hg he x).1)
    rw [← expect_div, expect_sub_distrib, expect_sub_distrib, Fintype.expect_const] at heq
    exact heq
  rw [flip_corr] at h
  linarith only [h]

theorem event_tail (a : Fin (n+2) → ℝ) (G : Cube (Fin (n+1)) → ℝ)
    (hp : 0 < top a) (hg : ∀ x, |G x| = 1)
    (he : ∀ x, G x * form a (same x) = |form a (same x)|) (d : ℝ) :
    top a * mass G ≤ pair (withHead a d) (corr (event G)) := by
  have h : top a * mass G ≤ pair (withHead a 0) (corr (event G)) := by
    unfold pair mass
    rw [dual_identity, mul_expect]
    apply expect_le_expect
    intro x _
    rw [withHead_form, zero_mul, zero_add]
    exact (event_properties a G hp hg he x).2
  have hi : pair (withHead a d) (corr (event G)) = pair (withHead a 0) (corr (event G)) := by
    simp only [pair, Fin.sum_univ_succ, withHead, Fin.cons_zero, Fin.cons_succ, event_zero, mul_zero]
  exact hi.symm ▸ h

theorem event_bound (G : Cube (Fin (n+1)) → ℝ) (hg : ∀ x, |G x| = 1) :
    pair (corr (event G)) (corr (event G)) ≤ 16 / 5 * mass G ^ 2 + 15 / 64 * mass G := by
  let X := fun (x : Cube (Fin (n+1))) i => bit (x i)
  apply event_moments X (event G) (corr (event G)) (event_values G hg) rfl
  apply fourth_moment X _ (fun x i => bit_cases _)
  intro i
  refine ⟨Equiv.addRight (Pi.single i (1 : ZMod 2)), fun x => ⟨?_, ?_⟩⟩
  · simp [X, bit_add]
  · intro j hj
    simp [X, hj]

/-- The contribution of the opposite-sign branch to the residual vector.
Its initial coordinate is the signed difference of two coefficients. -/
def weighted (H : Cube (Fin (n+1)) → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons (√2 * corr H 0) (fun i => corr H i.succ)

theorem weighted_lower (H : Cube (Fin (n+1)) → ℝ) :
    ∑ i, corr H i ^ 2 ≤ pair (weighted H) (weighted H) := by
  have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [pair, Fin.sum_univ_succ, weighted, Fin.cons_zero, Fin.cons_succ, ← sq, mul_pow, hs]
  linarith only [sq_nonneg (corr H 0)]

theorem weight_exact (g : Cube (Fin (n+2)) → ℝ) :
    corr (g ∘ same) 0 ^ 2 / 2 +
      pair (fun i => weighted (g ∘ opposite) i + corr (event (g ∘ same)) i)
        (fun i => weighted (g ∘ opposite) i + corr (event (g ∘ same)) i) / 4 =
      ∑ i, corr g i ^ 2 := by
  have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [pair, Fin.sum_univ_succ, weighted, Fin.cons_zero, Fin.cons_succ, event_zero,
    event_succ, add_zero, ← sq, mul_pow, hs, corr_first g, corr_next g]
  have he : (∑ i : Fin n, ((corr (g ∘ same) i.succ + corr (g ∘ opposite) i.succ) / 2) ^ 2) =
      (∑ i : Fin n, (corr (g ∘ opposite) i.succ + corr (g ∘ same) i.succ) ^ 2) / 4 := by
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  ring

theorem norm_head (a : Fin (n+2) → ℝ) (t : ℝ) :
    pair (withHead a t) (withHead a t) = t ^ 2 + ∑ i : Fin n, a i.succ.succ ^ 2 := by
  simp only [pair, Fin.sum_univ_succ, withHead, Fin.cons_zero, Fin.cons_succ, sq]

def residual (a : Fin (n+2) → ℝ) := withHead a (diff a / √2)

theorem residual_norm (a : Fin (n+2) → ℝ) :
    pair (residual a) (residual a) = diff a ^ 2 / 2 + ∑ i : Fin n, a i.succ.succ ^ 2 := by
  rw [residual, norm_head, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem residual_top (a : Fin (n+2) → ℝ) (hu : ∑ i, a i ^ 2 = 1) :
    pair (residual a) (residual a) = 1 - top a ^ 2 / 2 := by
  rw [residual_norm]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hu
  unfold diff top
  linarith only [hu]

theorem residual_pos (a : Fin (n+2) → ℝ) (ht : ∀ x, form a x ≠ 0) :
    0 < pair (residual a) (residual a) := by
  have h : 0 < ∑ i, withHead a (diff a) i ^ 2 := by
    refine lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) ?_
    intro hz
    have h0 := (sum_sq_eq_zero_iff univ _).mp hz.symm
    apply ht (opposite 0)
    rw [opposite_form]
    exact sum_eq_zero fun i hi => by rw [h0 i hi, zero_mul]
  rw [Fin.sum_univ_succ] at h
  simp only [withHead, Fin.cons_zero, Fin.cons_succ] at h
  rw [residual_norm]
  linarith only [h, show 0 ≤ ∑ i : Fin n, a i.succ.succ ^ 2 from sum_nonneg fun _ _ => sq_nonneg _]

theorem residual_weighted (a : Fin (n+2) → ℝ) (H : Cube (Fin (n+1)) → ℝ)
    (he : ∀ x, H x * form (withHead a (diff a)) x = |form (withHead a (diff a)) x|) :
    pair (residual a) (weighted H) = F (withHead a (diff a)) := by
  have h : pair (withHead a (diff a)) (corr H) = F (withHead a (diff a)) := by
    unfold pair F
    rw [dual_identity]
    simp only [he]
  rw [← h]
  simp only [pair, Fin.sum_univ_succ, residual, withHead, weighted,
    Fin.cons_zero, Fin.cons_succ]
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity : (√2 : ℝ) ≠ 0)]

def StrictLower (m : ℕ) : Prop :=
  ∀ (a : Fin m → ℝ) (g : Cube (Fin m) → ℝ), (∀ x, form a x ≠ 0) →
    (∀ x, |g x| = 1) → (∀ x, g x * form a x = |form a x|) →
    1261 / 2000 ≤ ∑ i, corr g i ^ 2

def AbsoluteLower (m : ℕ) : Prop :=
  ∀ b : Fin m → ℝ, √((∑ i, b i ^ 2) / 2) ≤ F b

theorem tie_lower (a : Fin (n+2) → ℝ) (H : Cube (Fin (n+1)) → ℝ)
    (hkh : AbsoluteLower (n+1))
    (he : ∀ x, H x * form (withHead a (diff a)) x = |form (withHead a (diff a)) x|) :
    707 / 1000 * √(pair (residual a) (residual a)) ≤ pair (residual a) (weighted H) := by
  rw [residual_weighted a H he]
  apply le_trans _ (hkh _)
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt (pair_nonneg _), residual_norm, Fin.sum_univ_succ]
  simp only [withHead, Fin.cons_zero, Fin.cons_succ]
  linarith only [sq_nonneg (diff a),
    show 0 ≤ ∑ i : Fin n, a i.succ.succ ^ 2 from sum_nonneg fun _ _ => sq_nonneg _]

theorem pair_div (a b : Fin (n+1) → ℝ) (σ : ℝ) :
    pair (fun i => a i / σ) b = pair a b / σ := by
  simp only [pair, sum_div, div_mul_eq_mul_div]

/-- A hypothetical small weight would force the sum of the first two
coefficients to be below the first certificate threshold. -/
theorem top_lt (a : Fin (n+2) → ℝ) (g : Cube (Fin (n+2)) → ℝ)
    (hu : ∑ i, a i ^ 2 = 1) (ht : ∀ x, form a x ≠ 0)
    (hs : ∀ x, |g x| = 1) (he : ∀ x, g x * form a x = |form a x|)
    (hlow : ∑ i, corr g i ^ 2 < 1261 / 2000)
    (hind : StrictLower (n+1)) (hkh : AbsoluteLower (n+1)) : top a < 591 / 500 := by
  by_cases hp : 0 < top a
  · let G := g ∘ same
    let H := g ∘ opposite
    let b := withHead a (diff a)
    let σ := √(pair (residual a) (residual a))
    let r := fun i => residual a i / σ
    have hg : ∀ x, |G x| = 1 := fun x => hs _
    have heg : ∀ x, G x * form a (same x) = |form a (same x)| := fun x => he _
    have ht' : ∀ x, form b x ≠ 0 := by
      intro x
      rw [show form b x = form a (opposite x) from (opposite_form a x).symm]
      exact ht _
    have he' : ∀ x, H x * form b x = |form b x| := by
      intro x
      rw [show form b x = form a (opposite x) from (opposite_form a x).symm]
      exact he _
    have hσ : 0 < σ := Real.sqrt_pos.mpr (residual_pos a ht)
    have hσ2 : σ ^ 2 = pair (residual a) (residual a) := Real.sq_sqrt (pair_nonneg _)
    have hr : pair r r = 1 := by
      unfold r
      rw [pair_div, Projection.pair_comm, pair_div, ← hσ2]
      field_simp
    have hT := (hind b H ht' (fun x => hs _) he').trans (weighted_lower H)
    have hK : 707 / 1000 ≤ pair r (weighted H) := by
      unfold r
      rw [pair_div, le_div_iff₀ hσ]
      exact tie_lower a H hkh he'
    have hU : top a * mass G ≤ σ * pair r (corr (event G)) := by
      unfold r
      rw [pair_div, mul_div_cancel₀ _ hσ.ne']
      exact event_tail a G hp hg heg _
    have hw := weight_exact g
    rw [event_head a G hp hg heg] at hw
    exact two_cut r (weighted H) (corr (event G)) hσ (hσ2.trans (residual_top a hu)) hr
      (expect_nonneg fun _ _ => sq_nonneg _) hT hK hU (event_bound G hg) hw.le hlow
  · linarith only [hp]

theorem prefix_lt {m : ℕ} (a : Fin m → ℝ) (g : Cube (Fin m) → ℝ)
    (h : Bad a g) (hind : StrictLower (m-1)) (hkh : AbsoluteLower (m-1)) :
    Prefix a 2 < 1182 / 1000 := by
  have hm := h.dim
  match m with
  | 0 => omega
  | 1 => omega
  | n+2 =>
    have hp := top_lt a g h.unitSq h.strict h.signs h.aligns h.low hind hkh
    have hpref : Prefix a 2 = top a := by
      rw [prefix_succ a (by omega : 1 < n+2), prefix_succ a (by omega : 0 < n+2),
        prefix_zero, zero_add]
      rfl
    rw [hpref]
    linarith only [hp]

theorem prefix_lt_of_induction {m : ℕ} (a : Fin m → ℝ) (g : Cube (Fin m) → ℝ)
    (h : Bad a g) (hind : StrictLower (m-1)) :
    Prefix a 2 < 1182 / 1000 :=
  prefix_lt a g h hind (fun b => Fourier.Khintchine.lower b)

end Fourier.PairCut
