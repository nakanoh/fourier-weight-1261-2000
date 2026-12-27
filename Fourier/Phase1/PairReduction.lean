module
public import Fourier.Phase1.Pair

/-!
# Reduction by induction before padding

The induction variable counts all coordinates of the unpadded sign
function. A normalized, sorted counterexample in dimension at least two
would satisfy the pair bound by the preceding dimension. Padding on the
right then preserves its two leading coefficients exactly.
-/
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions Fourier.Projection Fourier.Cert
namespace Fourier.PairCut
variable {n : ℕ}

/-- Normalize in the original dimension. -/
theorem normalize_low {k : ℕ} (a : Fin k → ℝ) (g : Cube (Fin k) → ℝ)
    (ht : ∀ x, form a x ≠ 0) (hs : ∀ x, |g x| = 1)
    (he : ∀ x, g x * form a x = |form a x|)
    (hlow : ∑ i, corr g i ^ 2 < 1261 / 2000) :
    ∃ (b : Fin k → ℝ) (v : Cube (Fin k) → ℝ), (∑ i, b i ^ 2 = 1) ∧
      (∀ i, 0 ≤ b i) ∧ Antitone b ∧ (∀ x, form b x ≠ 0) ∧ (∀ x, |v x| = 1) ∧
      (∀ x, v x * form b x = |form b x|) ∧ (∑ i, corr v i ^ 2 < 1261 / 2000) := by
  obtain ⟨e₀, hm⟩ := descending a
  let e : Fin k ≃ Fin k := (finCongr (Fintype.card_fin k).symm).trans e₀
  have hemono : Antitone (fun i => |a (e i)|) := by
    intro i j h
    exact hm (show finCongr (Fintype.card_fin k).symm i ≤ finCongr (Fintype.card_fin k).symm j from h)
  let σ := √(∑ i, a i ^ 2)
  have hσ : 0 < σ := by
    apply Real.sqrt_pos.mpr
    refine lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) ?_
    intro h
    have hz := (sum_sq_eq_zero_iff univ a).mp h.symm
    exact ht 0 (sum_eq_zero fun i hi => by rw [hz i hi, zero_mul])
  let b := fun i => |a (e i)| / σ
  have hform (x) : form b x = form a (relabel a e x) / σ := by
    rw [← relabel_form, form, form, sum_div]
    exact sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
  refine ⟨b, g ∘ relabel a e, ?_, fun i => div_nonneg (abs_nonneg _) hσ.le,
    fun _ _ hij => div_le_div_of_nonneg_right (hemono hij) hσ.le, ?_, fun _ => hs _,
    ?_, (relabel_weight a e g).trans_lt hlow⟩
  · have hsq : σ ^ 2 = ∑ i, a i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    simp only [b, div_pow, sq_abs, ← sum_div]
    rw [e.sum_comp (fun i => a i ^ 2), ← hsq, div_self (pow_ne_zero 2 hσ.ne')]
  · intro x
    rw [hform]
    exact div_ne_zero (ht _) hσ.ne'
  · intro x
    rw [hform, Function.comp_apply, ← mul_div_assoc, he, abs_div, abs_of_pos hσ]

/-- Appending zeros at the end leaves the first two coordinates unchanged. -/
theorem pad_low (a : Fin (n+2) → ℝ) (g : Cube (Fin (n+2)) → ℝ)
    (hu : ∑ i, a i ^ 2 = 1) (ha : ∀ i, 0 ≤ a i) (hmono : Antitone a)
    (ht : ∀ x, form a x ≠ 0) (hs : ∀ x, |g x| = 1)
    (he : ∀ x, g x * form a x = |form a x|)
    (hlow : ∑ i, corr g i ^ 2 < 1261 / 2000) :
    ∃ (b : Fin (n+2+144) → ℝ) (v : Cube (Fin (n+2+144)) → ℝ),
      Bad b v ∧ Prefix b 2 = top a := by
  let e : Fin (n+2+144) ≃ Fin (n+2) ⊕ Fin 144 := finSumFinEquiv.symm
  let b := fun i => |pad a (e i)|
  let ρ := relabel (pad a) e
  have hl (i : Fin (n+2)) : b (Fin.castAdd 144 i) = a i := by
    simp only [b, e, finSumFinEquiv_symm_apply_castAdd, pad, Sum.elim_inl, abs_of_nonneg (ha i)]
  have hr (i : Fin 144) : b (Fin.natAdd (n+2) i) = 0 := by
    simp only [b, e, finSumFinEquiv_symm_apply_natAdd, pad, Sum.elim_inr, abs_zero]
  have hform (x) : form b x = form a (ρ x ∘ Sum.inl) := by
    exact (relabel_form (pad a) e x).trans (pad_form a (ρ x))
  refine ⟨b, padSign g ∘ ρ, ⟨by omega, ?_, fun _ => abs_nonneg _, ?_, ?_,
    fun _ => hs _, ?_, ?_⟩, ?_⟩
  · simp only [b, sq_abs, e.sum_comp (fun i => pad a i ^ 2)]
    simp [Fintype.sum_sum_type, pad, hu]
  · intro i j
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [hl, hl]
        exact fun h => hmono (show i ≤ j from h)
      | right j =>
        rw [hl, hr]
        exact fun _ => ha i
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        intro h
        have h' : n + 2 + i.val ≤ j.val := h
        omega
      | right j =>
        rw [hr, hr]
        exact fun _ => le_rfl
  · intro x
    rw [hform]
    exact ht _
  · intro x
    rw [hform]
    exact he _
  · exact ((relabel_weight (pad a) e (padSign g)).trans (pad_weight g)).trans_lt hlow
  · rw [prefix_succ b (by omega : 1 < n+2+144), prefix_succ b (by omega : 0 < n+2+144),
      prefix_zero, zero_add]
    exact congrArg₂ (· + ·) (hl 0) (hl (0 : Fin (n+1)).succ)

theorem strict_one : StrictLower 1 := by
  intro a g ht _ he
  have ha : a 0 ≠ 0 := by
    intro hz
    apply ht 0
    simp [form, hz]
  have h : a 0 * corr g 0 = |a 0| := by
    have h₀ := dual_identity g a
    simp only [he] at h₀
    simp only [form, Fin.sum_univ_one, abs_mul, bit_abs, mul_one, Fintype.expect_const] at h₀
    exact h₀
  have hsq := congrArg (fun x : ℝ => x ^ 2) h
  change (a 0 * corr g 0) ^ 2 = |a 0| ^ 2 at hsq
  rw [mul_pow, sq_abs] at hsq
  have hc : corr g 0 ^ 2 = 1 := mul_left_cancel₀ (pow_ne_zero 2 ha)
    (hsq.trans (mul_one _).symm)
  rw [Fin.sum_univ_one, hc]
  norm_num

/-- The remaining exclusion can assume the two-coordinate cut, including
for functions whose original dimension is below 144. -/
theorem strict_from_cut
    (exclude : ∀ {m : ℕ} (a : Fin m → ℝ) (g : Cube (Fin m) → ℝ),
      Bad a g → Prefix a 2 < 1182 / 1000 → False) (m : ℕ) : StrictLower m := by
  induction m with
  | zero =>
    intro a g ht
    exact False.elim (ht 0 (by simp [form]))
  | succ m ih =>
    cases m with
    | zero => exact strict_one
    | succ n =>
      intro a g ht hs he
      by_contra! hlow
      obtain ⟨b,v,hu,ha,hm,ht',hs',he',hsmall⟩ := normalize_low a g ht hs he hlow
      have hp := top_lt b v hu ht' hs' he' hsmall ih (fun _ => Fourier.Khintchine.lower _)
      obtain ⟨c,w,hbad,heq⟩ := pad_low b v hu ha hm ht' hs' he' hsmall
      apply exclude c w hbad
      rw [heq]
      linarith only [hp]

theorem reduce_pair
    (exclude : ∀ {m : ℕ} (a : Fin m → ℝ) (g : Cube (Fin m) → ℝ),
      Bad a g → Prefix a 2 < 1182 / 1000 → False) : Goal1261 := by
  apply reduce1261
  intro m a g h
  exact h.low.not_ge (strict_from_cut exclude m a g h.strict h.signs h.aligns)

end Fourier.PairCut
