module
public import Fourier.Phase1.BlockMoment
public import Fourier.Phase1.Omit
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Counting two marked coordinates

On a slice with excess two of a given sign, mark any ordered pair of that
sign and delete the two coordinates. The remaining sum is balanced.
-/
@[expose] public section
noncomputable section
namespace Fourier.Omit
open Books.AnalysisOfBooleanFunctions Fourier.Blocks Finset
open scoped BigOperators
variable {N : ℕ}

def peel (i : Fin (N+1)) : Cube (Fin (N+1)) ≃ ZMod 2 × Cube (Fin N) :=
  ((finSuccEquiv' i).arrowCongr (Equiv.refl _)).trans Equiv.piOptionEquivProd

def push (i : Fin (N+1)) (σ : ZMod 2) (y : Cube (Fin N)) :=
  (peel i).symm (σ,y)

theorem push_at (i : Fin (N+1)) (σ : ZMod 2) (y : Cube (Fin N)) :
    push i σ y i = σ := by
  have h := congrArg Prod.fst ((peel i).apply_symm_apply (σ,y))
  change push i σ y ((finSuccEquiv' i).symm none) = σ at h
  rw [finSuccEquiv'_symm_none] at h
  exact h

theorem push_other (i : Fin (N+1)) (σ : ZMod 2) (y : Cube (Fin N)) (l : Fin N) :
    push i σ y (i.succAbove l) = y l := by
  have h := congrFun (congrArg Prod.snd ((peel i).apply_symm_apply (σ,y))) l
  change push i σ y ((finSuccEquiv' i).symm (some l)) = y l at h
  rw [finSuccEquiv'_symm_some] at h
  exact h

theorem sum_peel (i : Fin (N+1)) (b : Fin (N+1) → ℝ) :
    (∑ l, b l) = b i + ∑ l, b (i.succAbove l) := by
  rw [← (finSuccEquiv' i).symm.sum_comp b, Fintype.sum_option]
  simp only [finSuccEquiv'_symm_none,finSuccEquiv'_symm_some]

theorem expect_push (i : Fin (N+1)) (σ : ZMod 2) (g : Cube (Fin (N+1)) → ℝ) :
    (𝔼 x, if x i = σ then g x else 0) = (𝔼 y, g (push i σ y)) / 2 := by
  rw [← Fintype.expect_equiv (peel i).symm
    (fun p => if p.1 = σ then g (push i p.1 p.2) else 0)
    (fun x => if x i = σ then g x else 0) (by
      rintro ⟨s,y⟩
      change (if s = σ then g (push i s y) else 0) =
        (if push i s y i = σ then g (push i s y) else 0)
      rw [push_at])]
  rw [← univ_product_univ, expect_product]
  rw [Fintype.expect_eq_sum_div_card]
  have e (s : ZMod 2) : (𝔼 y, if s = σ then g (push i s y) else 0) =
      if s = σ then (𝔼 y, g (push i s y)) else 0 := by split <;> simp [*]
  simp [e, ZMod.card]

variable (i j : Fin (N+2)) (h : i ≠ j)

include h
theorem idx_exists : ∃ l : Fin (N+1), i.succAbove l = j := by
  cases e : finSuccEquiv' i j with
  | none => exact False.elim (h (finSuccEquiv'_eq_none.mp e))
  | some l => exact ⟨l, (finSuccEquiv'_eq_some.mp e).symm⟩

def idx := (idx_exists i j h).choose

theorem idx_eq : i.succAbove (idx i j h) = j := (idx_exists i j h).choose_spec

def rest (l : Fin N) := i.succAbove ((idx i j h).succAbove l)

def insertPair (σ : ZMod 2) (y : Cube (Fin N)) :=
  push i σ (push (idx i j h) σ y)

theorem sum_rest (b : Fin (N+2) → ℝ) :
    (∑ l, b l) = b i + b j + ∑ l, b (rest i j h l) := by
  rw [sum_peel i, sum_peel (idx i j h), idx_eq, add_assoc]
  rfl

theorem insertPair_at : ∀ (σ : ZMod 2) (y : Cube (Fin N)), insertPair i j h σ y i = σ ∧
    insertPair i j h σ y j = σ ∧ ∀ l, insertPair i j h σ y (rest i j h l) = y l := by
  intro σ y
  refine ⟨push_at _ _ _, ?_, ?_⟩
  · have e := push_other i σ (push (idx i j h) σ y) (idx i j h)
    rw [idx_eq,push_at] at e
    exact e
  · intro l
    rw [insertPair, rest, push_other,push_other]

theorem form_insertPair (σ : ZMod 2) (y : Cube (Fin N)) (b : Fin (N+2) → ℝ) :
    form b (insertPair i j h σ y) = (b i + b j) * bit σ + form (b ∘ rest i j h) y := by
  obtain ⟨ei,ej,er⟩ := insertPair_at i j h σ y
  rw [form,sum_rest i j h]
  simp only [ei,ej,er,form,Function.comp_apply,add_mul]

theorem signedSum_insertPair (σ : ZMod 2) (y : Cube (Fin N)) :
    signedSum (insertPair i j h σ y) = 2 * bit σ + signedSum y := by
  obtain ⟨ei,ej,er⟩ := insertPair_at i j h σ y
  rw [signedSum,sum_rest i j h]
  simp only [ei,ej,er,signedSum,two_mul]

theorem expect_pair (σ : ZMod 2) (g : Cube (Fin (N+2)) → ℝ) :
    (𝔼 x, if x i = σ then (if x j = σ then g x else 0) else 0) =
      (𝔼 y, g (insertPair i j h σ y)) / 4 := by
  rw [expect_push i σ (fun x => if x j = σ then g x else 0)]
  have ej (z : Cube (Fin (N+1))) : push i σ z j = z (idx i j h) := by
    have e := push_other i σ z (idx i j h)
    rw [idx_eq] at e
    exact e
  simp only [ej]
  rw [expect_push _ σ (fun z => g (push i σ z)),div_div]
  norm_num [insertPair]

omit h
def matchesSign {k : ℕ} (σ : ZMod 2) (x : Cube (Fin k)) (l : Fin k) : ℝ :=
  if x l = σ then 1 else 0

theorem sum_matches {k : ℕ} (σ : ZMod 2) (x : Cube (Fin k)) (hx : signedSum x = 2 * bit σ) :
    (∑ l, matchesSign σ x l) = ((k:ℝ)+2)/2 := by
  have e (l : Fin k) : matchesSign σ x l = (1 + bit σ * bit (x l))/2 := by
    have q : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases q σ with hσ|hσ <;> rcases q (x l) with hl|hl <;> norm_num [matchesSign,hσ,hl]
  unfold signedSum at hx
  simp only [e, ← sum_div,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,hx,mul_left_comm (bit σ) 2,bit_mul]

theorem double_count {k : ℕ} (σ : ZMod 2) (x : Cube (Fin k)) (hx : signedSum x = 2 * bit σ) :
    total (fun i j => matchesSign σ x i * matchesSign σ x j) = ((k:ℝ)+2)/2*((k:ℝ)/2) := by
  have e (i) : matchesSign σ x i * matchesSign σ x i = matchesSign σ x i := by
    unfold matchesSign
    split <;> simp
  rw [total_diagonal]
  simp only [e,← mul_sum,← sum_mul,sum_matches σ x hx]
  ring

theorem double_count_weighted {k : ℕ} (σ : ZMod 2) (x : Cube (Fin k)) (u : ℝ) :
    ((k:ℝ)+2)/2*((k:ℝ)/2) * (if signedSum x = 2*bit σ then u else 0) =
    ∑ i, ∑ j, if i = j then 0 else
      if x i = σ then (if x j = σ then (if signedSum x = 2*bit σ then u else 0)
        else 0) else 0 := by
  by_cases hx : signedSum x = 2*bit σ
  · rw [← double_count σ x hx,total,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    unfold matchesSign
    split_ifs <;> norm_num
  · simp [hx]

theorem count (N : ℕ) (σ : ZMod 2) (g : Cube (Fin (N+2)) → ℝ) :
    (((N:ℝ)+2)+2)/2*(((N:ℝ)+2)/2) *
      (𝔼 x, if signedSum x = 2*bit σ then g x else 0) =
      (∑ i, ∑ j, if h : i = j then 0 else
        (𝔼 y : Cube (Fin N), if signedSum y = 0 then g (insertPair i j h σ y) else 0))/4 := by
  have hk : ((N:ℝ)+2) = ((N+2:ℕ):ℝ) := by push_cast; rfl
  rw [hk,mul_expect]
  simp only [double_count_weighted σ, expect_sum_comm]
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  by_cases e : i = j
  · simp [e]
  simp only [ite_eq_right e, dite_eq_right e]
  rw [expect_pair i j e σ (fun x => if signedSum x = 2 * bit σ then g x else 0)]
  simp only [signedSum_insertPair,add_eq_left]

end Fourier.Omit
