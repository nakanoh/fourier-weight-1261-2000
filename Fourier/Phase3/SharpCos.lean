module
public import Fourier.Phase3.BoxBound
import all Fourier.Phase2.Trig

/-! An integer upper bound for each cosine with argument in [0, π/2].
Even and odd Taylor terms are collected separately before subtracting. -/
@[expose] public section
namespace Fourier.Sharp
open Real Finset Cert BoxBound

def scale : ℕ := 1000000000000
def piNum : ℕ := 314159265358
def piDen : ℕ := 100000000000
def q : ℕ := 5000000 * piDen

def c0 : ℕ := 479001600 * q^12
def c2 : ℕ := 239500800 * q^10
def c4 : ℕ := 19958400 * q^8
def c6 : ℕ := 665280 * q^6
def c8 : ℕ := 11880 * q^4
def c10 : ℕ := 132 * q^2

def cosUp (t : ℕ) : ℕ :=
  let y := (piNum*t)^2
  let z := y*y
  let pos := c0 + z*(c4+z*(c8+z))
  let neg := y*(c2+z*(c6+z*c10))
  (pos-neg)*scale/c0+1

def product (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => product r n * cosUp (r n)

theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]

theorem cosUp_aux (a b : ℕ) (x : ℝ)
    (he : x * c0 = (a:ℝ) - b) :
    x ≤ (((a-b)*scale/c0+1 : ℕ) : ℝ) / scale := by
  have hsub : (a:ℝ)-b ≤ ((a-b:ℕ):ℝ) := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show a ≤ a-b+b by omega)
  apply (le_div_iff₀ scale_pos).mpr
  refine le_trans ?_ (Fixed.up_div ((a-b)*scale) c0 (by decide))
  rw [le_div_iff₀ (by norm_num [c0,q,piDen] : (0:ℝ) < c0),Nat.cast_mul,
    mul_right_comm x,he]
  exact mul_le_mul_of_nonneg_right hsub scale_pos.le

set_option maxHeartbeats 2000000 in
theorem cosUp_taylor (t : ℕ) :
    Trig.cosSeries 6 ((piNum:ℝ)/piDen * ((t:ℝ) / 5000000)) ≤ (cosUp t : ℝ) / scale := by
  unfold cosUp
  apply cosUp_aux
  norm_num [Trig.cosSeries,Trig.term,c0,c2,c4,c6,c8,c10,q,piNum,piDen]
  ring

theorem cosUp_sound (t : ℕ) (ht : (t:ℝ)/5000000 ≤ 1/2) :
    0 ≤ cos (π * ((t:ℝ) / 5000000)) ∧
    cos (π * ((t:ℝ) / 5000000)) ≤ (cosUp t : ℝ) / scale := by
  have ha := Trig.angle_mem (by positivity) ht
  refine ⟨cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [ha.1,pi_pos]) ha.2, ?_⟩
  have hp : (piNum:ℝ)/piDen ≤ π := by
    simpa only [piNum,piDen,Nat.cast_ofNat] using Trig.pi_interval.1
  have hx : 0 ≤ (piNum:ℝ)/piDen * ((t:ℝ) / 5000000) := by positivity
  refine (cos_le_cos_of_nonneg_of_le_pi hx (by linarith only [ha.2,pi_pos])
    (mul_le_mul_of_nonneg_right hp (by positivity))).trans ?_
  refine le_trans ?_ (cosUp_taylor t)
  simpa only [abs_of_nonneg hx] using (Trig.taylor_18_12 ((piNum:ℝ)/piDen * ((t:ℝ) / 5000000))).2

variable {m : ℕ}

theorem prod_step (f : Fin m → ℝ) (n : ℕ) (hn : n < m) :
    (∏ i ∈ headSet m (n+1), f i) = (∏ i ∈ headSet m n, f i) * f ⟨n,hn⟩ := by
  have he : headSet m (n+1) = insert ⟨n,hn⟩ (headSet m n) := by
    ext i
    simp only [headSet, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [he,prod_insert (by simp [headSet]),mul_comm]

theorem product_sound (r : ℕ → ℕ) (n : ℕ) (hm : n ≤ m)
    (hr : ∀ i, i < n → (r i:ℝ)/5000000 ≤ 1/2) :
    (∏ i ∈ headSet m n, cos (π * ((r i.val:ℝ)/5000000))) ≤
      (product r n : ℝ) / (scale:ℝ)^n := by
  induction n with
  | zero => simp [headSet,product]
  | succ n ih =>
    rw [prod_step _ n hm, product, Nat.cast_mul, pow_succ, ← div_mul_div_comm]
    exact mul_le_mul (ih (by omega) (fun i h => hr i (by omega))) (cosUp_sound _ (hr n (Nat.lt_succ_self n))).2
      (cosUp_sound _ (hr n (Nat.lt_succ_self n))).1 (by positivity)

end Fourier.Sharp
