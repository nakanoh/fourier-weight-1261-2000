module
public import Fourier.Phase3.SharpSmall

/-! A refined tail slope and the two integer cosine tests. The small-angle
test uses scaled lower endpoints, the general test uses distance to integers. -/
@[expose] public section
namespace Fourier.Sharp
open Finset Real Cert BoxBound

def slope12 (b : Box) (n j : ℕ) :=
  min (j*1000000000000) (5000000000000000000 / b.hi n - j*1000000000000)

def box (b : Box) (n j : ℕ) : ℕ :=
  rounded (gaps b j) n (slope12 b n j ^ 2 * mass b n) (25*1000000000000000000000000000000000000)

def bound (b : Box) (n j : ℕ) : ℕ :=
  if j*b.hi 0 ≤ 2500000 then small b n j else box b n j

noncomputable section
variable {m : ℕ}

theorem sharp_tail (a : Fin m → ℝ) (hn : ∑ i, a i ^ 2 = 1) (ha : ∀ i, 0 ≤ a i)
    (hs : Antitone a) (b : Box) (hb : InBox a b) (n j : ℕ) (hm : n < m) :
    |∏ i ∈ (headSet m n)ᶜ, cos (π * ((j : ℝ)/5*a i))| ≤
      exp (-(π^2/2) * (((slope12 b n j : ℝ)/5000000000000)^2 * ((mass b n : ℝ)/1000000000000))) := by
  by_cases hw : slope12 b n j = 0
  · rw [hw, Nat.cast_zero, zero_div, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, exp_zero, abs_prod]
    calc
      _ ≤ ∏ _i ∈ (headSet m n)ᶜ, (1:ℝ) :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_cos_le_one _)
      _ = _ := by simp
  have h₁ : (slope12 b n j : ℝ) ≤ (j : ℝ)*1000000000000 := by
    exact_mod_cast (show slope12 b n j ≤ j*1000000000000 from Nat.min_le_left _ _)
  have h₂ : ((slope12 b n j : ℝ) + (j : ℝ)*1000000000000) * b.hi n ≤ 5000000000000000000 := by
    have h₃ : slope12 b n j + j*1000000000000 ≤ 5000000000000000000 / b.hi n := by
      have h : slope12 b n j ≤ 5000000000000000000 / b.hi n - j*1000000000000 := Nat.min_le_right _ _
      omega
    exact_mod_cast ((Nat.mul_le_mul_right (b.hi n) h₃).trans (Nat.div_mul_le_self _ _))
  apply Nearest.prod_tail _ _ (T := (b.hi n : ℝ)/1000000)
    (fun i _ => ha i) _ (by positivity) (by linarith only [h₁])
    (by linarith only [h₂]) (tail_energy a hn ha b hb n hm)
  intro i hi
  have hi' : n ≤ i.val := Nat.le_of_not_gt fun h =>
    (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _, h⟩)
  apply le_trans (hs (show (⟨n,hm⟩ : Fin m) ≤ i from hi'))
  have h : 1000000 * a ⟨n,hm⟩ ≤ (b.hi n : ℝ) := (hb ⟨n,hm⟩).2
  linarith only [h]

theorem sharp_box (a : Fin m → ℝ) (hn : ∑ i, a i ^ 2 = 1) (ha : ∀ i, 0 ≤ a i)
    (hs : Antitone a) (b : Box) (hb : InBox a b) (n j : ℕ) (hm : n < m) :
    |∏ i, cos (Poly.freq j * a i)| ≤
      (∏ i ∈ headSet m n, cos (π * ((gaps b j i.val : ℝ)/5000000))) *
        exp (-(π^2/2) * (((slope12 b n j : ℝ)/5000000000000)^2 * ((mass b n : ℝ)/1000000000000))) := by
  let k := fun i => ⌊(j : ℝ)/5 * a i + 1/2⌋₊
  have hh : |∏ i ∈ headSet m n, cos (π * ((j : ℝ)/5*a i))| ≤
      ∏ i ∈ headSet m n, cos (π * ((gaps b j i.val : ℝ)/5000000)) := by
    apply Trig.prod_box _ (k := k) (l := fun i => (b.lo i.val : ℝ) / 1000000)
      (u := fun i => (b.hi i.val : ℝ) / 1000000)
      (fun i _ => (Trig.nearest (mul_nonneg (by positivity) (ha i))).1) _ (fun _ _ => by positivity)
    · intro i _ x hx j'
      apply gap_sound j _ _ j' x
      · linarith only [hx.1]
      · linarith only [hx.2]
    · intro i _
      exact ⟨by linarith only [(hb i).1], by linarith only [(hb i).2]⟩
  have hf (i : Fin m) : Poly.freq j * a i = π * ((j : ℝ) / 5 * a i) := by
    unfold Poly.freq
    ring
  simp only [hf]
  rw [← prod_mul_prod_compl (headSet m n), abs_mul]
  exact mul_le_mul hh (sharp_tail a hn ha hs b hb n j hm) (abs_nonneg _) ((abs_nonneg _).trans hh)

theorem box_sound (a : Fin m → ℝ) (hn : ∑ i,a i^2=1) (ha : ∀ i,0 ≤ a i)
    (hs : Antitone a) (b : Box) (hb : InBox a b) (n j : ℕ) (hm : n < m) :
    100000000 * (∏ i, cos (Poly.freq j * a i)) ≤ (box b n j : ℝ) := by
  apply rounded_sound _ _ _ _ _ hm.le (by decide)
  · intro i hi
    let l : Fin m := ⟨i,hi.trans hm⟩
    let k := ⌊(j:ℝ)/5*a l + 1/2⌋₊
    refine le_trans (gap_sound j _ _ k (a l) (hb l).1 (hb l).2) ?_
    exact (Trig.nearest (mul_nonneg (by positivity) (ha l))).1
  · refine (le_abs_self _).trans ((sharp_box a hn ha hs b hb n j hm).trans_eq ?_)
    push_cast
    congr 3
    ring

theorem bound_sound (a : Fin m → ℝ) (hn : ∑ i,a i^2=1) (ha : ∀ i,0 ≤ a i)
    (hs : Antitone a) (b : Box) (hb : InBox a b) (n j : ℕ) (hm : n < m) :
    100000000 * (∏ i, cos (Poly.freq j * a i)) ≤ (bound b n j : ℝ) := by
  unfold bound
  split
  · exact small_sound a hn ha hs b hb n j hm ‹_›
  · exact box_sound a hn ha hs b hb n j hm

end
end Fourier.Sharp
