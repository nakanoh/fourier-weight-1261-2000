module
public import Fourier.Phase1.Vector
public import Fourier.Phase1.Projection
public import Fourier.Phase3.RealTree

@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions
namespace Fourier.Blocks
open Projection Cert

variable {m : ℕ}

def mark (n : ℕ) (i : Fin m) : ℝ := if i.val < n then 1 else 0

theorem mark_sum {n : ℕ} (hn : n ≤ m) : ∑ i : Fin m, mark n i = (n : ℝ) := by
  have h : Prefix (fun _ : Fin m => 1) n = (n : ℝ) := by
    induction n with
    | zero => simp [prefix_zero]
    | succ n ih =>
      rw [prefix_succ _ (show n < m from hn), ih (by omega)]
      simp
  simpa only [Prefix, sum_filter, mark] using h

theorem row_length {r : Row} (hr : r ∈ rows) : r.h + r.k ≤ 144 := by
  have h : rows.all (fun x => decide (x.h + x.k ≤ 144)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

theorem vector_norm {r : Row} (hm : 144 ≤ m) (hr : r ∈ rows) :
    pair (vector r m) (vector r m) = (r.d : ℝ) := by
  have hh := row_length hr
  have h (i : Fin m) :
      vector r m i * vector r m i = 3 * mark r.h i + mark (r.h+r.k) i := by
    unfold vector mark
    split_ifs <;> first | omega | norm_num
  unfold pair
  simp only [h, sum_add_distrib, ← mul_sum, mark_sum (show r.h ≤ m by omega),
    mark_sum (show r.h+r.k ≤ m by omega)]
  unfold Row.d
  push_cast
  ring

theorem vector_prefix (r : Row) (a : Fin m → ℝ) :
    pair a (vector r m) = Prefix a r.h + Prefix a (r.h+r.k) := by
  rw [pair, Prefix, Prefix, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold vector
  split_ifs <;> first | ring1 | omega

theorem vector_tie {r : Row} (hm : 144 ≤ m) (hr : r ∈ rows) :
    ∃ x, form (vector r m) x = 0 := by
  obtain ⟨hk,he,_⟩ := row_parameters hr
  have hh := row_length hr
  let d := r.h + r.k/2 + r.h%2
  have hd : r.h ≤ d := by unfold d; omega
  have hd' : d ≤ r.h + r.k := by unfold d; omega
  let x : Cube (Fin m) := fun i => if i.val < r.h/2 ∨ r.h ≤ i.val ∧ i.val < d then 1 else 0
  have eq (i : Fin m) : vector r m i * bit (x i) =
      3 * mark r.h i + mark (r.h+r.k) i - 4 * mark (r.h/2) i - 2 * mark d i := by
    unfold x vector mark
    split_ifs <;> first | omega | norm_num
  refine ⟨x, ?_⟩
  unfold form
  simp only [eq, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    mark_sum (show r.h ≤ m by omega), mark_sum (show r.h+r.k ≤ m by omega),
    mark_sum (show r.h/2 ≤ m by omega), mark_sum (show d ≤ m by omega)]
  have e : 3*r.h + (r.h+r.k) = 4*(r.h/2) + 2*d := by unfold d; omega
  have e' : 3*(r.h : ℝ) + ((r.h+r.k : ℕ) : ℝ) = 4*((r.h/2 : ℕ) : ℝ) + 2*(d : ℝ) := by
    exact_mod_cast e
  linarith

/-- The remaining tie estimate includes the signed transverse contribution. -/
def SliceEstimate (a : Fin m → ℝ) (r : Row) : Prop :=
  let ν := vector r m
  let A := pair a ν
  A / r.d * F ν + Real.sqrt (1 - A^2/r.d) * Real.sqrt r.scoreSq ≤
    (𝔼 x, signZero (form ν x) * form a x) +
    (𝔼 x, if form ν x = 0 then |form a x| else 0)

theorem block_cut {a : Fin m → ℝ} {g : Cube (Fin m) → ℝ}
    (h : Bad a g) {r : Row} (hr : r ∈ rows) (hf : F (vector r m) = r.F)
    (hs : SliceEstimate a r) :
    Prefix a r.h + Prefix a (r.h+r.k) < (r.C : ℝ) := by
  rw [← vector_prefix]
  by_contra! hlarge
  let ν := vector r m
  let A := pair a ν
  let X := fun (x : Cube (Fin m)) i => bit (x i)
  let B := A / r.d * F ν - (𝔼 x, signZero (form ν x) * form a x)
  have hn : pair a a = 1 := by simpa only [pair,sq] using h.unitSq
  have hd : 0 < (r.d : ℝ) := by
    have e := (Rat.cast_lt (K := ℝ)).mpr (row_parameters hr).2.2.2
    push_cast at e
    exact (sq_nonneg _).trans_lt e
  have hc : 0 ≤ (r.C : ℝ) := (Rat.cast_nonneg.mpr (row_parameters hr).2.2.1.le)
  obtain ⟨x,hx⟩ := vector_tie h.dim hr
  have ht : Real.sqrt (1-A^2 / r.d) * Real.sqrt r.scoreSq + B ≤
      𝔼 y, if form ν y = 0 then |form a y| else 0 := by
    unfold B
    change A / r.d * F ν + _ ≤ _ at hs
    linarith only [hs]
  have proj := project_moments a ν X g (A := A) (S := Real.sqrt r.scoreSq) (B := B)
    hn hd (vector_norm h.dim hr) rfl hc hlarge h.signs h.aligns
    ⟨x, h.strict x, hx⟩ (by
      rw [pair_moments]
      change A / r.d * F ν ≤ (𝔼 y, signZero (form ν y) * form a y) + B
      unfold B
      exact le_of_eq (by ring)) ht
  change (r.C : ℝ) / r.d * F (vector r m) + _ ≤ Real.sqrt (pair (corr g) (corr g)) at proj
  rw [hf, div_mul_eq_mul_div, pair] at proj
  simp only [← sq] at proj
  exact (Real.sqrt_lt_sqrt (sum_nonneg fun _ _ => sq_nonneg _) h.low).not_ge
    ((block_threshold hr).trans proj)

end Fourier.Blocks
