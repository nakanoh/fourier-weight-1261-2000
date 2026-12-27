module
public import Fourier.Phase1.BlockProjection
public import Fourier.Phase1.BlockDist

@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions
namespace Fourier.Blocks
variable {m : ℕ}

theorem swap_corr (u v : Fin m → ℝ) (G : ℝ → ℝ → ℝ) (i j : Fin m)
    (hu : u i = u j) (hv : v i = v j) :
    corr (fun x => G (form u x) (form v x)) i =
      corr (fun x => G (form u x) (form v x)) j := by
  let e := (Equiv.swap i j).arrowCongr (Equiv.refl (ZMod 2))
  have he (x : Cube (Fin m)) (l) : e x l = x (Equiv.swap i j l) := rfl
  have hf (b : Fin m → ℝ) (h : b i = b j) (x : Cube (Fin m)) :
      form b (e x) = form b x := by
    rw [form, form, ← Equiv.sum_comp (Equiv.swap i j) (fun l => b l * bit (x l))]
    apply sum_congr rfl
    intro l _
    rw [he]
    by_cases hi : l = i
    · simp [hi,h]
    by_cases hj : l = j
    · simp [hj,h]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  apply Fintype.expect_equiv e
  intro x
  simp only [hf u hu, hf v hv, he, Equiv.swap_apply_right]

theorem outside_corr (u v : Fin m → ℝ) (G : ℝ → ℝ → ℝ) (i : Fin m)
    (hu : u i = 0) (hv : v i = 0) :
    corr (fun x => G (form u x) (form v x)) i = 0 := by
  let e := Equiv.addRight (Pi.single i (1 : ZMod 2) : Cube (Fin m))
  have hf (b : Fin m → ℝ) (h : b i = 0) (x : Cube (Fin m)) :
      form b (e x) = form b x := by
    apply sum_congr rfl
    intro l _
    by_cases hi : l = i
    · simp [hi,h]
    simp [e,hi]
  let g := fun x => G (form u x) (form v x)
  have h : corr g i = - corr g i := by
    rw [corr, ← expect_neg_distrib]
    apply Fintype.expect_equiv e
    intro x
    have hg : g (e x) = g x := by unfold g; rw [hf u hu,hf v hv]
    rw [hg]
    simp [e,bit_add]
  exact eq_zero_of_neg_eq h.symm

theorem same_corr (u v : Fin m → ℝ) (G : ℝ → ℝ → ℝ) (i : Fin m) (w : Fin m → ℝ)
    (hw : 0 < ∑ j, w j)
    (he : ∀ j, w j ≠ 0 → u i = u j ∧ v i = v j)
    {b : ℝ} (hb : (𝔼 x, G (form u x) (form v x) * form w x) = (∑ j, w j)*b) :
    corr (fun x => G (form u x) (form v x)) i = b := by
  apply mul_left_cancel₀ hw.ne'
  rw [← hb, ← dual_identity (fun x => G (form u x) (form v x)) w, sum_mul]
  apply sum_congr rfl
  intro j _
  by_cases h : w j = 0
  · rw [h, zero_mul, zero_mul]
  rw [swap_corr u v G i j (he j h).1 (he j h).2]

open Projection

theorem split_form (r : Row) (x : Cube (Fin m)) :
    form (vector r m) x = 2 * form (H r m) x + form (L r m) x := by
  rw [form,form,form,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold vector H L
  split_ifs <;> first | ring1 | omega

/-- A dual function of the two sign sums has constant correlation on each block.
The total moment and the heavy moment suffice to fix both constants. -/
theorem group_corr {r : Row} (hm : r.h + r.k ≤ m) (hr : r ∈ rows)
    (G : ℝ → ℝ → ℝ) {c b : ℝ}
    (hh : (𝔼 x, G (form (H r m) x) (form (L r m) x) * form (H r m) x) =
      (r.h : ℝ) * c)
    (ht : (𝔼 x, G (form (H r m) x) (form (L r m) x) * form (vector r m) x) =
      2 * r.h * c + r.k * b) (i : Fin m) :
    corr (fun x => G (form (H r m) x) (form (L r m) x)) i =
      (if i.val < r.h then c else if i.val < r.h + r.k then b else 0) := by
  have sh : ∑ j, H r m j = (r.h : ℝ) := mark_sum (by omega)
  have sl : ∑ j, L r m j = (r.k : ℝ) := by
    have e (j : Fin m) : L r m j = mark (r.h+r.k) j - H r m j := by
      unfold L mark H
      split_ifs <;> norm_num <;> omega
    simp only [e, sum_sub_distrib, sh, mark_sum hm, Nat.cast_add]
    ring
  split
  · rename_i hi
    apply same_corr _ _ _ _ (H r m)
    · rw [sh]
      exact_mod_cast (show 0 < r.h by omega)
    · intro j hj
      have hj' : j.val < r.h := by simpa [H] using hj
      simp [H,L,hi,hj',Nat.not_le.mpr hi,Nat.not_le.mpr hj']
    · rw [sh,hh]
  · rename_i hi
    split
    · rename_i hi'
      apply same_corr _ _ _ _ (L r m)
      · rw [sl]
        exact_mod_cast (show 0 < r.k by have := (row_parameters hr).1; omega)
      · intro j hj
        have hj' : r.h ≤ j.val ∧ j.val < r.h + r.k := by simpa [L] using hj
        simp [H,L,hi,hi',not_lt.mp hi,hj'.1,hj'.2,Nat.not_lt.mpr hj'.1]
      · rw [sl]
        let g := fun x => G (form (H r m) x) (form (L r m) x)
        have e (x) : g x * form (vector r m) x =
            2 * (g x * form (H r m) x) + g x * form (L r m) x := by
          rw [split_form]; ring
        change (𝔼 x, g x * form (vector r m) x) = _ at ht
        simp only [e,expect_add_distrib,← mul_expect] at ht
        unfold g at ht
        linarith only [ht,hh]
    · rename_i hi'
      exact outside_corr _ _ _ i (by simp [H,hi]) (by simp [L,hi'])

theorem parallel_corr {r : Row} (hm : r.h + r.k ≤ m) (hr : r ∈ rows)
    (G : ℝ → ℝ → ℝ) {b : ℝ}
    (hh : (𝔼 x, G (form (H r m) x) (form (L r m) x) * form (H r m) x) =
      (r.h : ℝ) * (2 * b))
    (ht : (𝔼 x, G (form (H r m) x) (form (L r m) x) * form (vector r m) x) =
      (r.d : ℝ) * b) (i : Fin m) :
    corr (fun x => G (form (H r m) x) (form (L r m) x)) i = vector r m i * b := by
  have h : (r.d : ℝ)*b = 2 * r.h * (2*b) + r.k * b := by
    unfold Row.d
    push_cast
    ring
  rw [h] at ht
  rw [group_corr hm hr G hh ht,vector]
  split_ifs <;> simp

end Fourier.Blocks
