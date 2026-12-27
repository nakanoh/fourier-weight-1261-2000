module
public import Fourier.Phase1.Slices

@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions
namespace Fourier.Blocks
variable {h k : ℕ}

/-- The unnormalized expectation over pairs of strings on the specified level. -/
def onTie (h k : ℕ) (f : ℝ → ℝ) :=
  𝔼 x : Cube (Fin h), 𝔼 y : Cube (Fin k),
    if 2*signedSum x + signedSum y = 0 then f (signedSum x) else 0

theorem tie_distribution (h k : ℕ) (hk : k % 2 = 0) (f : ℝ → ℝ) :
    onTie h k f =
    (∑ i ∈ range (h+1), if 4*i ≤ k+2*h then
      (binom h i : ℝ)*binom k ((k+2*h-4*i)/2)*f (2*i-h) else 0) / 2^(h+k) := by
  let r : Row := ⟨h,k,0,0⟩
  let g := fun x y : ℝ => if 2*x+y=0 then f x else 0
  have e := (split_blocks r 0 g).symm.trans (block_dist r le_rfl g)
  rw [← univ_product_univ,expect_product] at e
  refine e.trans ?_
  congr 1
  apply sum_congr rfl
  intro i _
  change (∑ j ∈ range (k+1), (binom h i : ℝ)*binom k j*g (2*i-h) (2*j-k)) = _
  have he (j : ℕ) : 2*(2*(i:ℝ)-h)+(2*j-k)=0 ↔ 4*i+2*j=k+2*h := by
    rw [show 2*(2*(i:ℝ)-h)+(2*j-k) = ((4*i+2*j:ℕ):ℝ) - ((k+2*h:ℕ):ℝ) by
      push_cast; ring, sub_eq_zero, Nat.cast_inj]
  simp only [g,he]
  split
  · rename_i hi
    have hj (j : ℕ) : 4*i+2*j=k+2*h ↔ j=(k+2*h-4*i)/2 := by omega
    simp only [hj,mul_ite,mul_zero,sum_ite_eq',mem_range]
    split
    · rfl
    · rename_i h1
      simp [binom,show ¬ (k+2*h-4*i)/2 ≤ k by omega]
  · rename_i hi
    exact sum_eq_zero fun j _ => by rw [ite_eq_right (by omega : 4*i+2*j ≠ k+2*h),mul_zero]

theorem tie_mass (h k : ℕ) (hk : k % 2 = 0) : onTie h k (fun _ => 1) = (mass h k : ℝ) := by
  rw [tie_distribution _ _ hk]
  unfold mass hits
  rw [Rat.cast_div, Rat.cast_natCast,series_eq,Nat.cast_sum]
  push_cast
  simp

theorem tie_moment (h k : ℕ) (hk : k % 2 = 0) : onTie h k (fun x => |x|) = (moment h k : ℝ) := by
  rw [tie_distribution _ _ hk]
  unfold moment
  rw [Rat.cast_div, Rat.cast_natCast,series_eq,Nat.cast_sum]
  push_cast
  congr 1
  apply sum_congr rfl
  intro i _
  have he := abs_nat (2*i) h
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  rw [he]
  split <;> push_cast <;> ring

theorem balanced_mass (k : ℕ) (hk : k%2=0) :
    (𝔼 y : Cube (Fin k), if signedSum y = 0 then (1:ℝ) else 0) = (mass 0 k : ℝ) := by
  rw [← tie_mass 0 k hk, onTie]
  have hz (x : Cube (Fin 0)) : signedSum x = 0 := by simp [signedSum]
  simp only [hz,mul_zero,zero_add,Fintype.expect_const]

end Fourier.Blocks
