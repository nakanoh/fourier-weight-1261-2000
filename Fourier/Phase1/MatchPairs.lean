module
public import Fourier.Phase1.BlockDist
public import Fourier.Phase1.Khintchine
public import Mathlib.Data.Fintype.Perm

/-! Pairing opposite signs in a uniformly permuted fixed-sum slice. -/
@[expose] public section
noncomputable section
namespace Fourier.Match
open Books.AnalysisOfBooleanFunctions Fourier.Blocks Finset
open scoped BigOperators
variable {n : ℕ}

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def positives (x : Cube (Fin n)) := Fintype.card {i // x i = 0}

lemma count_signs (x : Cube (Fin n)) :
    signedSum x = 2 * (positives x : ℝ) - n := by
  have h (i : Fin n) : bit (x i) = 2 * (if x i = 0 then (1:ℝ) else 0) - 1 := by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (x i) with hi|hi <;> norm_num [hi]
  unfold signedSum positives
  simp only [h, sum_sub_distrib, ← mul_sum, ← sum_filter, Fintype.card_subtype]
  simp

lemma equiv_signed {x y : Cube (Fin n)} (h : signedSum x = signedSum y) :
    ∃ p : Perm n, x = y ∘ p := by
  rw [count_signs, count_signs] at h
  have h₁ : Fintype.card {i // x i = 0} = Fintype.card {i // y i = 0} := by
    change positives x = positives y
    exact_mod_cast (show (positives x : ℝ) = positives y by linarith)
  have h₂ : Fintype.card {i // ¬ x i = 0} = Fintype.card {i // ¬ y i = 0} := by
    rw [Fintype.card_subtype_compl (fun i => x i = 0),
      Fintype.card_subtype_compl (fun i => y i = 0), h₁]
  let a := Equiv.sumCompl (fun i => x i = 0)
  let b := Equiv.sumCompl (fun i => y i = 0)
  let d := Equiv.sumCongr (Fintype.equivOfCardEq h₁) (Fintype.equivOfCardEq h₂)
  refine ⟨(a.symm.trans d).trans b, ?_⟩
  funext i
  obtain ⟨j,rfl⟩ := a.surjective i
  simp only [Function.comp_apply,Equiv.trans_apply,a.symm_apply_apply]
  cases j with
  | inl j =>
    exact j.property.trans ((Fintype.equivOfCardEq h₁ j).property.symm)
  | inr j =>
    have nz : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
    exact (nz _ j.property).trans (nz _ (Fintype.equivOfCardEq h₂ j).property).symm

structure Pairs (x : Cube (Fin n)) where
  d : ℕ
  s : ℕ
  a : ZMod 2
  e : ((Fin d ⊕ Fin d) ⊕ Fin s) ≃ Fin n
  count : (2:ℝ) * d = n - |signedSum x|
  extra : (s:ℝ) * bit a = signedSum x

lemma pairs_exist (x : Cube (Fin n)) : Nonempty (Pairs x) := by
  let p := positives x
  have hp : p ≤ n := by
    unfold p positives
    rw [Fintype.card_subtype]
    exact (card_filter_le _ _).trans (by simp)
  have hx : signedSum x = 2 * (p:ℝ) - n := count_signs x
  by_cases h : 2*p ≤ n
  · have he : (2:ℝ) * p ≤ n := by exact_mod_cast h
    refine ⟨p, n-2*p, 1, Fintype.equivOfCardEq (by simp; omega), ?_, ?_⟩
    · rw [hx, abs_of_nonpos (sub_nonpos.mpr he)]
      ring
    · rw [Nat.cast_sub h, hx, bit_one]
      push_cast
      ring
  · have he : (n:ℝ) ≤ 2*p := by exact_mod_cast (le_of_not_ge h)
    refine ⟨n-p, 2*p-n, 0, Fintype.equivOfCardEq (by simp; omega), ?_, ?_⟩
    · rw [Nat.cast_sub hp, hx, abs_of_nonneg (sub_nonneg.mpr he)]
      ring
    · rw [Nat.cast_sub (show n ≤ 2*p by omega), hx, bit_zero]
      push_cast
      ring

variable {x : Cube (Fin n)}

def Pairs.signs (P : Pairs x) (w : Cube (Fin P.d)) : Cube (Fin n) :=
  (Sum.elim (Sum.elim w (fun i => w i + 1)) (fun _ => P.a)) ∘ P.e.symm

lemma Pairs.signed (P : Pairs x) (w : Cube (Fin P.d)) :
    signedSum (P.signs w) = signedSum x := by
  rw [signedSum, ← P.e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [Pairs.signs, bit_add, P.extra]

def Pairs.delta (P : Pairs x) (b : Fin n → ℝ) (σ : Perm n) (i : Fin P.d) : ℝ :=
  b (σ (P.e (.inl (.inl i)))) - b (σ (P.e (.inl (.inr i))))

def Pairs.rest (P : Pairs x) (b : Fin n → ℝ) (σ : Perm n) : ℝ :=
  ∑ i : Fin P.s, b (σ (P.e (.inr i))) * bit P.a

lemma Pairs.form_eq (P : Pairs x) (b : Fin n → ℝ) (σ : Perm n) (w : Cube (Fin P.d)) :
    Books.AnalysisOfBooleanFunctions.form b (P.signs w ∘ σ.symm) =
    Books.AnalysisOfBooleanFunctions.form (P.delta b σ) w + P.rest b σ := by
  rw [Books.AnalysisOfBooleanFunctions.form, ← Equiv.sum_comp σ, ← P.e.sum_comp,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [Pairs.signs, Pairs.delta, Pairs.rest, Books.AnalysisOfBooleanFunctions.form,
    bit_add, add_mul, sum_add_distrib, sub_eq_add_neg]

lemma Pairs.distribution (P : Pairs x) (b : Fin n → ℝ) (f : ℝ → ℝ) :
    (𝔼 σ : Perm n, f (form b (x ∘ σ.symm))) =
       𝔼 σ : Perm n, 𝔼 w, f (form (P.delta b σ) w + P.rest b σ) := by
  rw [expect_comm]
  symm
  conv_rhs => rw [← Fintype.expect_const (ι := Cube (Fin P.d)) (𝔼 σ : Perm n, f (form b (x ∘ σ.symm)))]
  apply expect_congr rfl
  intro w _
  obtain ⟨p,hp⟩ := equiv_signed (P.signed w)
  apply Fintype.expect_equiv (Equiv.mulRight p.symm)
  intro σ
  rw [← P.form_eq, hp]
  rfl

end Fourier.Match
