module
public import Fourier.Phase1.BalanceSpectral

/-! Laplacian on a balanced slice with an independent sign cube. -/
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions
namespace Fourier.Balance

abbrev Slice (k : ℕ) := {x : Cube (Fin k) // Blocks.signedSum x = 0}
abbrev State (k : ℕ) (ι : Type) := Slice k × Cube ι

variable {k : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι]

def sw (i j : Fin k) (p : State k ι) : State k ι :=
  (⟨fun l => p.1.val (Equiv.swap i j l), by
    change (∑ l, bit (p.1.val (Equiv.swap i j l))) = 0
    rw [Equiv.sum_comp (Equiv.swap i j) (fun l => bit (p.1.val l))]
    exact p.1.property⟩,p.2)

def fl (i : ι) (p : State k ι) : State k ι := (p.1, Khintchine.flip i p.2)

omit [DecidableEq ι] [Fintype ι] in
theorem sw_inv (i j : Fin k) : Function.Involutive (sw (ι := ι) i j) := by
  intro p
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  funext x
  simp [sw]

omit [Fintype ι] in
theorem fl_inv (i : ι) : Function.Involutive (fl (k := k) i) := by
  intro p
  refine Prod.ext rfl ?_
  funext l
  by_cases h : l = i
  · simp [fl,h,add_assoc,show (1:ZMod 2)+1 = 0 from rfl]
  simp [fl,Khintchine.flip_other h]

def generator (f : State k ι → ℝ) (p : State k ι) :=
  (∑ i, ∑ j, (f p - f (sw i j p))) + ((k : ℝ) - 1) * ∑ l, (f p - f (fl l p))

def lap (k : ℕ) (ι : Type) [DecidableEq ι] [Fintype ι] : Lap (State k ι) where
  op := generator
  add f g p := by simp only [generator, add_sub_add_comm, sum_add_distrib]; ring
  mul c f p := by simp only [generator, ← mul_sub, ← mul_sum]; ring
  const c p := by simp [generator]

variable {X : Type} [Fintype X]
omit [DecidableEq ι] [Fintype ι] in
theorem inv_pair (e : X → X) (he : Function.Involutive e) (f g : X → ℝ) :
    (𝔼 p, f p * (g p - g (e p))) = 𝔼 p, (f p - f (e p)) * g p := by
  simp only [mul_sub, sub_mul, expect_sub_distrib]
  congr 1
  apply Fintype.expect_equiv (he.toPerm)
  intro p
  change f p * g (e p) = f (e (e p)) * g (e p)
  rw [he p]

theorem lap_sym : Symmetric (lap k ι) := by
  intro f g
  change (𝔼 p, f p * generator g p) = 𝔼 p, generator f p * g p
  simp only [generator,mul_add,add_mul,mul_left_comm (f _) ((k : ℝ)-1),mul_assoc ((k : ℝ)-1),
    mul_sum,sum_mul,expect_add_distrib,expect_sum_comm]
  simp only [← mul_assoc ((k : ℝ)-1), inv_pair _ (sw_inv _ _) f g]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [mul_assoc ((k : ℝ)-1),← mul_expect,inv_pair _ (fl_inv _) f g]

theorem contract_step (e : X → X) (f : X → ℝ) :
    (𝔼 p, |f p| * (|f p| - |f (e p)|)) ≤ 𝔼 p, f p * (f p - f (e p)) := by
  apply expect_le_expect
  intro p _
  rw [mul_sub,mul_sub,← abs_mul,← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
  exact sub_le_sub_left (le_abs_self _) _

theorem contract (hk : 2 ≤ k) (f : State k ι → ℝ) :
    (𝔼 p, |f p| * (lap k ι).op (fun z => |f z|) p) ≤ 𝔼 p, f p * (lap k ι).op f p := by
  have h : 0 ≤ (k:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ k by omega))
  simp only [lap,generator,mul_add,mul_left_comm (f _) ((k : ℝ)-1),
    mul_left_comm |f _| ((k : ℝ)-1),mul_sum,expect_add_distrib,expect_sum_comm]
  apply add_le_add
  · exact sum_le_sum fun i _ => sum_le_sum fun j _ => contract_step (sw i j) f
  · apply sum_le_sum
    intro i _
    simp only [← mul_expect]
    exact mul_le_mul_of_nonneg_left (contract_step (fl i) f) h

end Fourier.Balance
