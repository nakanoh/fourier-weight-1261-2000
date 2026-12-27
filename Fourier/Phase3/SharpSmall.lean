module
public import Fourier.Phase3.SharpCos

/-! Multiply all numerator bounds before one final upward division. -/
@[expose] public section
namespace Fourier.Sharp
open Finset Real Cert

def rounded (r : ℕ → ℕ) (n d g : ℕ) : ℕ :=
  let u := piNum^2 * d
  let v := 2 * piDen^2 * g
  (100000000 * product r n * Fixed.upper u v 25) / (scale^n * Fixed.scale) + 1

def lower (b : Box) (j i : ℕ) : ℕ := j * b.lo i

def small (b : Box) (n j : ℕ) : ℕ :=
  rounded (lower b j) n (j^2*(1000000000000 - sqSum b.lo n)) (25*1000000000000)

variable {m : ℕ}

theorem rounded_exp (d g : ℕ) (hg : 0 < g) :
    exp (-(π^2/2)*((d:ℝ)/g)) ≤
      (Fixed.upper (piNum^2*d) (2*piDen^2*g) 25 : ℝ)/Fixed.scale := by
  have h₁ : (piNum:ℝ)/piDen ≤ π := by
    simpa only [piNum,piDen,Nat.cast_ofNat] using Trig.pi_interval.1
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ 2)
    (by positivity : 0 ≤ (d:ℝ)/g)
  refine le_trans ?_ (Fixed.exp_upper _ _ _ (by unfold piDen; positivity))
  rw [exp_le_exp]
  push_cast
  rw [show -((piNum:ℝ)^2*d)/(2*piDen^2*g) = -(((piNum:ℝ)/piDen)^2/2)*((d:ℝ)/g) by
        rw [div_pow]; ring]
  linarith only [h₂]

theorem rounded_sound (p : ℝ) (r : ℕ → ℕ) (n d g : ℕ) (hm : n ≤ m)
    (hg : 0 < g) (hr : ∀ i, i < n → (r i:ℝ)/5000000 ≤ 1/2)
    (hp : p ≤ (∏ i ∈ BoxBound.headSet m n, cos (π * ((r i.val:ℝ)/5000000))) *
      exp (-(π^2/2)*((d:ℝ)/g))) :
    100000000*p ≤ (rounded r n d g : ℝ) := by
  have h := hp.trans (mul_le_mul (product_sound r n hm hr) (rounded_exp d g hg)
    (exp_pos _).le (by positivity))
  have ht := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 100000000)
  refine ht.trans ?_
  refine le_trans ?_ (Fixed.up_div _ _ (by unfold scale Fixed.scale; positivity))
  rw [div_mul_div_comm, ← mul_div_assoc]
  push_cast
  exact le_of_eq (by ring)

noncomputable section
open BoxBound

def lows (b : Box) (n : ℕ) (i : Fin m) : ℝ :=
  if i.val < n then (b.lo i.val:ℝ) / 1000000 else 0

lemma lows_le (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) (b : Box) (hb : InBox a b)
    (n : ℕ) (i : Fin m) : lows b n i ≤ a i := by
  unfold lows
  split
  · linarith only [(hb i).1]
  · exact ha i

lemma lows_nonneg (b : Box) (n : ℕ) (i : Fin m) : 0 ≤ lows b n i := by
  unfold lows
  split <;> positivity

lemma lows_square (b : Box) (n : ℕ) (hm : n ≤ m) :
    (∑ i : Fin m, lows b n i ^ 2) = (sqSum b.lo n:ℝ) / 1000000000000 := by
  rw [← sum_formula b.lo n hm, sum_div, headSet, sum_filter]
  apply sum_congr rfl
  intro i _
  unfold lows
  split
  · ring
  · norm_num

lemma small_exp (a : Fin m → ℝ) (hn : ∑ i,a i^2=1) (ha : ∀ i,0 ≤ a i)
    (b : Box) (hb : InBox a b) (n j : ℕ) (hm : n ≤ m) :
    ((j:ℝ)/5)^2 * (1 - ∑ i : Fin m,lows b n i^2) =
      ((j^2*(1000000000000-sqSum b.lo n):ℕ):ℝ) / ((25*1000000000000:ℕ):ℝ) := by
  have hs : (sqSum b.lo n:ℝ) / 1000000000000 ≤ 1 := by
    rw [← lows_square b n hm, ← hn]
    exact sum_le_sum fun i _ => pow_le_pow_left₀ (lows_nonneg b n i) (lows_le a ha b hb n i) _
  have h : sqSum b.lo n ≤ 1000000000000 := by
    exact_mod_cast (show (sqSum b.lo n:ℝ) ≤ 1000000000000 by linarith only [hs])
  rw [lows_square b n hm, Nat.cast_mul, Nat.cast_sub h]
  push_cast
  ring

lemma small_head (b : Box) (n j : ℕ) :
    (∏ i : Fin m, cos (π * ((j:ℝ)/5 * lows b n i))) =
      ∏ i ∈ headSet m n, cos (π * ((lower b j i.val:ℝ)/5000000)) := by
  rw [← prod_subset (subset_univ (headSet m n)) (f := fun i =>
    cos (π * ((j:ℝ)/5 * lows b n i))) (by
      intro i _ hi
      have h : ¬i.val < n := by simpa [headSet] using hi
      simp [lows,h])]
  apply prod_congr rfl
  intro i hi
  rw [lows, ite_eq_left (mem_filter.mp hi).2,lower,Nat.cast_mul]
  congr 2
  ring

lemma small_sound (a : Fin m → ℝ) (hn : ∑ i,a i^2=1) (ha : ∀ i,0 ≤ a i)
    (hs : Antitone a) (b : Box) (hb : InBox a b) (n j : ℕ) (hm : n < m)
    (hj : j*b.hi 0 ≤ 2500000) :
    100000000 * (∏ i,cos (Poly.freq j * a i)) ≤ (small b n j : ℝ) := by
  have hj' : (j:ℝ)*b.hi 0 ≤ 2500000 := by exact_mod_cast hj
  let f : Fin m := ⟨0,by omega⟩
  have ht (i : Fin m) : (j:ℝ)/5 * a i ≤ 1/2 := by
    have hf : 1000000 * a f ≤ (b.hi 0:ℝ) := (hb f).2
    have hl : 1000000 * a i ≤ (b.hi 0:ℝ) := by
      linarith only [hf,hs (show f ≤ i from Nat.zero_le _)]
    linarith only [hj',mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) j)]
  apply rounded_sound _ _ _ _ _ hm.le (by decide)
  · intro i hi
    rw [lower,Nat.cast_mul]
    have hl : (b.lo i:ℝ) ≤ 1000000*a ⟨i,hi.trans hm⟩ := (hb ⟨i,hi.trans hm⟩).1
    linarith only [ht ⟨i,hi.trans hm⟩,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) j)]
  · have h := Trig.prod_small univ (l := lows b n) (z := (j:ℝ)/5)
      (by positivity) hn (fun i _ => ht i) (fun i _ => lows_nonneg b n i)
      (fun i _ => lows_le a ha b hb n i)
    rw [small_head,small_exp a hn ha b hb n j hm.le] at h
    have hf (i : Fin m) : Poly.freq j * a i = π * ((j:ℝ)/5*a i) := by
      unfold Poly.freq; ring
    simp only [hf]
    exact (le_abs_self _).trans h

end
end Fourier.Sharp
