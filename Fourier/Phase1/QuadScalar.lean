module
public import Fourier.Phase1.Projection

/-! Lower bounds for the three tied shifts on the leading four coordinates. -/
public section
namespace Fourier.Projection

private theorem scaled_chord {t σ δ p q y z : ℝ} (ht : 0 ≤ t) (htσ : t ≤ σ)
    (hσ : 0 < σ) (hn : σ^2 = δ^2 + (p-q)^2/4) (hpq : q ≤ p)
    (hdom : p-q ≤ 3*δ) (hy : |y| ≤ p-q)
    (hz : max |y| (Real.sqrt ((t^2 + y^2)/2)) ≤ z) :
    3 * (|y|/σ)^2 ≤ 4 * (1 + t/σ) * ((10000/7071 * z)/σ - t/σ) := by
  apply chord (div_nonneg ht hσ.le) ((div_le_one hσ).mpr htσ)
    (div_nonneg (abs_nonneg _) hσ.le)
  · apply shift_le hσ hn _ hpq hdom
    rw [mul_div_cancel₀ _ hσ.ne']
    exact hy
  · rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hσ.le
    linarith only [le_trans (le_max_left _ _) hz, abs_nonneg y]
  · rw [div_pow, div_pow, div_pow, ← add_div, sq_abs, mul_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hk := (Real.sqrt_le_iff.mp (le_trans (le_max_right _ _) hz)).2
    linarith only [hk, sq_nonneg z]

/-- The small-shift case, retaining the units of the original coordinates.
The z's may be any upper witnesses for the displayed maxima. -/
theorem quad_small {A B C D t σ δ z₁ z₂ z₃ : ℝ}
    (hab : B ≤ A) (hbc : C ≤ B) (hcd : D ≤ C)
    (ht : 0 ≤ t) (hn : A^2+B^2+C^2+D^2+t^2 = 1)
    (hσ : 0 < σ) (hσ2 : σ^2 = 1 - (A+B+(C+D))^2/4)
    (hδ2 : δ^2 = 1 - (A+B)^2/2 - (C+D)^2/2)
    (hdom : A+B-(C+D) ≤ 3*δ)
    (hz₁ : max |A+B-(C+D)| (Real.sqrt ((t^2 + (A+B-(C+D))^2)/2)) ≤ z₁)
    (hz₂ : max |A-B+C-D| (Real.sqrt ((t^2 + (A-B+C-D)^2)/2)) ≤ z₂)
    (hz₃ : max |A-B-C+D| (Real.sqrt ((t^2 + (A-B-C+D)^2)/2)) ≤ z₃) :
    3*7071/10000*σ ≤ z₁+z₂+z₃ := by
  have hlen : (A+B-(C+D))^2 + (A-B+C-D)^2 + (A-B-C+D)^2 = 4 * (σ^2 - t^2) := by
    linarith only [hn,hσ2]
  have hts : t ≤ σ := by
    apply le_of_sq_le_sq _ hσ.le
    linarith only [hlen, sq_nonneg (A+B-(C+D)), sq_nonneg (A-B+C-D), sq_nonneg (A-B-C+D)]
  have hh : σ^2 = δ^2 + (A+B-(C+D))^2/4 := by linarith only [hσ2,hδ2]
  have hpq : C+D ≤ A+B := by linarith only [hab,hbc,hcd]
  have hsum : (|A+B-(C+D)|/σ)^2 + (|A-B+C-D|/σ)^2 + (|A-B-C+D|/σ)^2 =
      4 * (1 - (t/σ)^2) := by
    simp only [div_pow, sq_abs]
    field_simp
    linarith only [hlen]
  have h := three_ties (div_nonneg ht hσ.le) hsum
    (scaled_chord ht hts hσ hh hpq hdom (by rw [abs_of_nonneg (sub_nonneg.mpr hpq)]) hz₁)
    (scaled_chord ht hts hσ hh hpq hdom
      (abs_le.mpr (by constructor <;> linarith only [hab,hbc,hcd])) hz₂)
    (scaled_chord ht hts hσ hh hpq hdom
      (abs_le.mpr (by constructor <;> linarith only [hab,hbc,hcd])) hz₃)
  rw [← add_div, ← add_div, le_div_iff₀ hσ] at h
  linarith only [h]

/-- The other two shifts alone contribute at least 7δ/5. In expanding
the square of their sum, the cross term supplies the extra t². -/
theorem quad_dominant {A B C D t δ z₁ z₂ z₃ : ℝ}
    (hn : A^2+B^2+C^2+D^2+t^2 = 1)
    (hδ2 : δ^2 = 1 - (A+B)^2/2 - (C+D)^2/2)
    (hz₁ : max |A+B-(C+D)| (Real.sqrt ((t^2 + (A+B-(C+D))^2)/2)) ≤ z₁)
    (hz₂ : max |A-B+C-D| (Real.sqrt ((t^2 + (A-B+C-D)^2)/2)) ≤ z₂)
    (hz₃ : max |A-B-C+D| (Real.sqrt ((t^2 + (A-B-C+D)^2)/2)) ≤ z₃) :
    (A+B)/2 + (C+D)/4 + 7/40*δ ≤
      3/8*(A+B+(C+D)) + (z₁+z₂+z₃)/8 := by
  have h₁ := (le_abs_self (A+B-(C+D))).trans ((le_max_left _ _).trans hz₁)
  obtain ⟨hu,h₂⟩ := Real.sqrt_le_iff.mp (le_trans (le_max_right _ _) hz₂)
  obtain ⟨hv,h₃⟩ := Real.sqrt_le_iff.mp (le_trans (le_max_right _ _) hz₃)
  have hcross : t^2 ≤ 2*z₂*z₃ := by
    rcases le_total z₂ z₃ with h | h
    · linarith only [h₂, sq_nonneg (A-B+C-D), mul_le_mul_of_nonneg_left h hu]
    · linarith only [h₃, sq_nonneg (A-B-C+D), mul_le_mul_of_nonneg_left h hv]
  have hz : 7/5*δ ≤ z₂ + z₃ := by
    apply le_of_sq_le_sq _ (add_nonneg hu hv)
    linarith only [hn, hδ2, hcross, h₂, h₃, sq_nonneg δ]
  linarith only [hz, h₁]

end Fourier.Projection
