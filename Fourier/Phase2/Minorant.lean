module
public import Fourier.Phase2.Trig
public import Fourier.Phase2.Characteristic
public import Fourier.Phase2.Grid

/-!
Extract an estimate on each polynomial from the packed integer tests.
The three obligations are the Taylor rounding inequality, the packed digit
invariant and the Boolean test at each of the grid points.
-/
public section
noncomputable section
namespace Fourier.Poly
open Fourier

lemma series_eq_poly (cs : List ℕ) (j : ℕ) (y : ℝ) :
    series cs j y =
      Trig.poly Finset.univ (Trig.coeff cs) (fun i => freq (i.val + j)) y := by
  unfold Trig.poly Trig.coeff
  induction cs generalizing j with
  | nil => simp [series]
  | cons c cs ih =>
    rw [series, ih (j + 1)]
    conv_rhs =>
      change ∑ i : Fin (cs.length + 1), ((c :: cs).get i : ℝ) / 1000000000 *
        (1 - Real.cos (freq (i.val + j) * y))
      rw [Fin.sum_univ_succ]
    simp only [List.get_cons_zero, Fin.val_zero, zero_add, List.get_cons_succ', Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [add_right_comm i.val 1 j, add_assoc]

lemma coeffs_mem (n : ℕ) (hn : n < 7) : Cert.coeffs n ∈ weights := by
  have h : n < weights.length := hn
  rw [Cert.coeffs, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

lemma tick_of_loss
    (Hloss : ∀ n : ℕ, (1 - Trig.tickLower n) * 10000000000 ≤ (Grid.loss n : ℝ))
    (cs : List ℕ) (m : ℕ)
    (hb : (∑ i : Fin cs.length, cs.get i * Grid.loss ((i.val+1)*m)) ≤
      (m*312500 + 100)*Grid.scale) :
    (∑ i : Fin cs.length, Trig.coeff cs i * (1 - Trig.tickLower ((i.val+1) * m))) ≤
      (m : ℝ) / 3200 + 1 / 10000000 := by
  have hr : (∑ i : Fin cs.length, (cs.get i : ℝ) * (Grid.loss ((i.val+1)*m) : ℝ)) ≤
      ((m : ℝ)*312500 + 100)*10000000000 := by
    unfold Grid.scale at hb
    exact_mod_cast hb
  apply (mul_le_mul_iff_left₀ (by norm_num : (0 : ℝ) < 10000000000000000000)).mp
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) (le_trans hr ?_)
  · intro i _
    unfold Trig.coeff
    linarith only [mul_le_mul_of_nonneg_left (Hloss ((i.val+1)*m))
      (Nat.cast_nonneg (α := ℝ) (cs.get i))]
  · exact le_of_eq (by ring)

theorem minorants_of_checks
    (Hloss : ∀ n : ℕ, (1 - Fourier.Trig.tickLower n) * 10000000000 ≤ (Fourier.Grid.loss n : ℝ))
    (Hunpack : ∀ m : ℕ, Fourier.Grid.endpoint m = true → ∀ cs : List ℕ,
      cs ∈ Fourier.Poly.weights → (∑ i : Fin cs.length, cs.get i * Fourier.Grid.loss ((i.val+1)*m)) ≤
        (m*312500 + 100)*Fourier.Grid.scale)
    (Hgrid : ∀ m : ℕ, m ≤ 16000 → Fourier.Grid.endpoint m = true) :
    Fourier.Poly.Minorants := by
  intro n hn y
  rw [series_eq_poly]
  have hcs := coeffs_mem n hn
  apply Trig.of_weight_row _ hcs
  intro m hm
  exact tick_of_loss Hloss _ m (Hunpack m (Hgrid m hm) _ hcs)

end Fourier.Poly
