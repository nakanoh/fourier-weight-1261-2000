module
public import Fourier.Phase1.Vector
public import Mathlib.Data.Nat.Choose.Sum

/-! Direct binomial convolution for a two-block sign sum, with arbitrary zero padding. -/
@[expose] public section
namespace Fourier.Blocks
open Books.AnalysisOfBooleanFunctions
open scoped BigOperators
open Finset

def totalAbsolute (h k : ℕ) : ℕ :=
  series (fun i =>
    binom h i * series (fun j =>
      binom k j * ((4*i+2*j-(2*h+k)) + (2*h+k-(4*i+2*j)))) (k+1)) (h+1)
def directMoment (h k : ℕ) : ℚ := (totalAbsolute h k : ℚ) / 2^(h+k)
def sameMoment (r : Row) : Bool := decide (directMoment r.h r.k = r.F)

noncomputable section

def signsEquiv (n : ℕ) : Finset (Fin n) ≃ Cube (Fin n) where
  toFun S i := if i ∈ S then 0 else 1
  invFun x := univ.filter fun i => x i = 0
  left_inv S := by ext i; by_cases h : i ∈ S <;> simp [h]
  right_inv x := by
    funext i
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (x i) with h|h <;> simp [h]

def signedSum {n : ℕ} (x : Cube (Fin n)) := ∑ i, bit (x i)

lemma signedSum_signs (n : ℕ) (S : Finset (Fin n)) :
    signedSum (signsEquiv n S) = 2 * S.card - (n : ℝ) := by
  have h (i : Fin n) :
      bit (signsEquiv n S i) = 2 * (if i ∈ S then (1:ℝ) else 0) - 1 := by
    by_cases hi : i ∈ S <;> norm_num [signsEquiv, hi]
  unfold signedSum
  simp only [h, sum_sub_distrib, ← mul_sum, sum_ite_mem, univ_inter]
  simp

theorem binomial_sum (n : ℕ) (g : ℝ → ℝ) :
    (∑ x : Cube (Fin n), g (signedSum x)) =
      ∑ i ∈ range (n+1), (binom n i : ℝ) * g (2*i - n) := by
  rw [← (signsEquiv n).sum_comp (fun x => g (signedSum x))]
  simp only [signedSum_signs]
  have h := sum_powerset_apply_card (x := (univ : Finset (Fin n)))
    (fun i => g (2*i - n))
  simpa only [powerset_univ, card_univ, Fintype.card_fin, nsmul_eq_mul, binom_eq] using h

lemma abs_nat (i j : ℕ) :
    |(i : ℝ) - j| = ((i-j+(j-i) : ℕ) : ℝ) := by
  rcases le_total i j with h|h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr
      (by exact_mod_cast h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr
      (by exact_mod_cast h))]

theorem directMoment_real (h k : ℕ) :
    (𝔼 p : Cube (Fin h) × Cube (Fin k), |2 * signedSum p.1 + signedSum p.2|) =
      (directMoment h k : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Fintype.sum_prod_type]
  unfold directMoment
  push_cast
  congr 1
  · rw [binomial_sum h (fun s => ∑ y : Cube (Fin k), |2*s + signedSum y|)]
    unfold totalAbsolute
    rw [series_eq, Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [binomial_sum k (fun t => |2 * (2 * i - h : ℝ) + t|), Nat.cast_mul, series_eq,
      Nat.cast_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [Nat.cast_mul]
    congr 1
    rw [← abs_nat]
    push_cast
    congr 1
    ring
  · simp [Cube, ZMod.card, pow_add]

theorem split_vector (r : Row) (q : ℕ) :
    F (vector r (r.h+r.k+q)) =
      𝔼 p : Cube (Fin r.h) × Cube (Fin r.k), |2 * signedSum p.1 + signedSum p.2| := by
  let e : (Fin r.h ⊕ Fin r.k) ⊕ Fin q ≃ Fin (r.h+r.k+q) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let split : Cube (Fin (r.h+r.k+q)) ≃ (Cube (Fin r.h) × Cube (Fin r.k)) × Cube (Fin q) :=
    (e.symm.arrowCongr (Equiv.refl (ZMod 2))).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ _) (Equiv.refl _)))
  rw [← expect_fst (κ := Cube (Fin q)) (fun p : Cube (Fin r.h) × Cube (Fin r.k) =>
    |2 * signedSum p.1 + signedSum p.2|)]
  apply Fintype.expect_equiv split
  intro x
  change |form (vector r _) x| =
    |2 * signedSum (fun i => x (e (.inl (.inl i)))) + signedSum (fun j => x (e (.inl (.inr j))))|
  congr 1
  rw [form, ← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hl (i : Fin r.h) : vector r _ (e (.inl (.inl i))) = 2 := by
    simp [vector,e,i.isLt]
  have hr (i : Fin r.k) : vector r _ (e (.inl (.inr i))) = 1 := by
    simp [vector,e,i.isLt]
  have ht (i : Fin q) : vector r _ (e (.inr i)) = 0 := by
    simp [vector,e]
    omega
  simp only [hl, hr, ht, one_mul, zero_mul, sum_const_zero, add_zero, signedSum, mul_sum]

theorem vector_moment {m : ℕ} (r : Row) (hm : r.h+r.k ≤ m) :
    F (vector r m) = (directMoment r.h r.k : ℝ) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact (split_vector r q).trans (directMoment_real _ _)


set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
/-- Compare the direct convolution with the faster two-correlation formula
used by the fixed threshold tests. -/
theorem moments_agree : rows.all sameMoment = true := by
  have h000 : rows000.all sameMoment = true := by decide +kernel
  have h012 : rows012.all sameMoment = true := by decide +kernel
  have h024 : rows024.all sameMoment = true := by decide +kernel
  have h036 : rows036.all sameMoment = true := by decide +kernel
  have h048 : rows048.all sameMoment = true := by decide +kernel
  have h060 : rows060.all sameMoment = true := by decide +kernel
  have h072 : rows072.all sameMoment = true := by decide +kernel
  have h084 : rows084.all sameMoment = true := by decide +kernel
  have h096 : rows096.all sameMoment = true := by decide +kernel
  have h108 : rows108.all sameMoment = true := by decide +kernel
  have h120 : rows120.all sameMoment = true := by decide +kernel
  have h132 : rows132.all sameMoment = true := by decide +kernel
  have h144 : rows144.all sameMoment = true := by decide +kernel
  have h156 : rows156.all sameMoment = true := by decide +kernel
  have h168 : rows168.all sameMoment = true := by decide +kernel
  have h180 : rows180.all sameMoment = true := by decide +kernel
  have h192 : rows192.all sameMoment = true := by decide +kernel
  have h204 : rows204.all sameMoment = true := by decide +kernel
  have h216 : rows216.all sameMoment = true := by decide +kernel
  have h228 : rows228.all sameMoment = true := by decide +kernel
  have h240 : rows240.all sameMoment = true := by decide +kernel
  have h252 : rows252.all sameMoment = true := by decide +kernel
  have h264 : rows264.all sameMoment = true := by decide +kernel
  have h276 : rows276.all sameMoment = true := by decide +kernel
  have h288 : rows288.all sameMoment = true := by decide +kernel
  have h300 : rows300.all sameMoment = true := by decide +kernel
  simp only [rows, List.all_append, Bool.and_true,
    h000, h012, h024, h036, h048, h060, h072,
    h084, h096, h108, h120, h132, h144, h156,
    h168, h180, h192, h204, h216, h228, h240,
    h252, h264, h276, h288, h300]

/-- The actual uniform absolute first moment of the padded block direction,
for every supplied row. -/
theorem vector_F {m : ℕ} {r : Row} (hm : r.h+r.k ≤ m) (hr : r ∈ rows) :
    F (vector r m) = (r.F : ℝ) := by
  have he : directMoment r.h r.k = r.F :=
    of_decide_eq_true (List.all_eq_true.mp moments_agree r hr)
  rw [vector_moment r hm, he]

end
end Fourier.Blocks
