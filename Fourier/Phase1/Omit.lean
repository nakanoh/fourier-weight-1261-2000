module
public import Fourier.Phase1.Projection
public import Mathlib.Data.Fintype.Fin

/-!
# Two omitted light coordinates

The average is over ordered distinct pairs. The support inequality uses
orthogonal projection onto centered functions on the remaining coordinates,
then allocates the scalar between the mean and the omitted pair.
-/
@[expose] public section
noncomputable section
namespace Fourier.Omit
open Finset Real
variable {k : ℕ}

def variance (b : Fin k → ℝ) (i j : Fin k) :=
  (∑ l, b l ^ 2) - b i ^ 2 - b j ^ 2 - (b i + b j)^2 / ((k : ℝ)-2)

def alpha (k : ℕ) : ℝ :=
  (√(((k:ℝ)-2)*(k-4))+2*√((k:ℝ)-2)/k)/(k-1)

def total (f : Fin k → Fin k → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else f i j

theorem total_add (f g : Fin k → Fin k → ℝ) :
    total (fun i j => f i j + g i j) = total f + total g := by
  rw [total, total, total, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by by_cases e : i = j <;> simp [e]

theorem total_sub (f g : Fin k → Fin k → ℝ) :
    total (fun i j => f i j - g i j) = total f - total g := by
  rw [total, total, total, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by by_cases e : i = j <;> simp [e]

theorem total_mul (c : ℝ) (f : Fin k → Fin k → ℝ) :
    total (fun i j => c * f i j) = c * total f := by
  simp only [total, mul_sum, mul_ite, mul_zero]

theorem total_diagonal (f : Fin k → Fin k → ℝ) :
    total f = (∑ i, ∑ j, f i j) - ∑ i, f i i := by
  unfold total
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h : f i i = ∑ j, if i = j then f i j else 0 := by simp
  rw [eq_sub_iff_add_eq,h,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by by_cases e : i = j <;> simp [e]

theorem total_const (c : ℝ) :
    total (fun (_ _ : Fin k) => c) = (k:ℝ)*(k-1)*c := by
  rw [total_diagonal]
  simp
  ring

theorem total_left (b : Fin k → ℝ) :
    total (fun i (_ : Fin k) => b i) = ((k:ℝ)-1)*(∑ i, b i) := by
  rw [total_diagonal]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  ring

theorem total_right (b : Fin k → ℝ) :
    total (fun (_ : Fin k) j => b j) = ((k:ℝ)-1)*(∑ i, b i) := by
  rw [total_diagonal]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem total_pair (b : Fin k → ℝ) (hb : ∑ i, b i = 0) :
    total (fun i j => b i + b j) = 0 := by
  rw [total_add,total_left,total_right,hb,mul_zero,add_zero]

theorem total_pair_sq (b : Fin k → ℝ) (hb : ∑ i, b i = 0) :
    total (fun i j => (b i + b j)^2) = 2 * ((k:ℝ)-2) * (∑ i, b i^2) := by
  rw [total_diagonal]
  have diagonal (i) : (b i + b i)^2 = 4 * b i^2 := by ring
  have outer (i) : (∑ j, (b i+b j)^2) = (k:ℝ) * b i^2 + (∑ j, b j^2) := by
    simp only [add_sq, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, hb, mul_zero, add_zero]
  simp only [diagonal,outer,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  ring

theorem total_variance (hk : 6 ≤ k) (b : Fin k → ℝ) (hb : ∑ i, b i = 0) :
    total (variance b) = (k:ℝ) * (k-3) * (∑ i, b i^2) := by
  have h : (2:ℝ) < k := by exact_mod_cast (by omega : 2 < k)
  have e : variance b = fun i j => (∑ l, b l ^ 2) - b i ^ 2 - b j ^ 2 -
      ((k:ℝ)-2)⁻¹ * (b i+b j)^2 := by
    funext i j
    rw [variance,div_eq_inv_mul]
  rw [e,total_sub,total_sub,total_sub,total_const,total_left,total_right,total_mul,
    total_pair_sq b hb]
  have hk2 := sub_ne_zero.mpr (ne_of_gt h)
  field_simp
  ring

theorem variance_nonneg (hk : 6 ≤ k) (b : Fin k → ℝ) (hb : ∑ i, b i = 0)
    (i j : Fin k) (hij : i ≠ j) :
    0 ≤ variance b i j := by
  let s := (univ.erase i).erase j
  have hj : j ∈ univ.erase i := by simp [hij.symm]
  have card : s.card = k-2 := by
    rw [show s = (univ.erase i).erase j from rfl,card_erase_of_mem hj,
      card_erase_of_mem (mem_univ i), card_univ,Fintype.card_fin]
    omega
  have e (f : Fin k → ℝ) : ∑ l ∈ s, f l = (∑ l, f l) - f i - f j := by
    rw [show s = (univ.erase i).erase j from rfl,sum_erase_eq_sub hj,
      sum_erase_eq_sub (mem_univ i)]
  have h := sum_mul_sq_le_sq_mul_sq s b (fun _ => 1)
  have h2 : 2 ≤ k := by omega
  simp only [mul_one,one_pow,sum_const,card,nsmul_eq_mul,Nat.cast_sub h2,Nat.cast_ofNat] at h
  rw [e,e,hb] at h
  unfold variance
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (sub_pos.mpr (by exact_mod_cast (by omega : 2 < k)))]
  linarith only [h]

theorem three_cs (a b x y v t : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ t) :
    a*b*v + x*y + t ≤ √(a^2*v + x^2 + t) * √(b^2*v + y^2 + t) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  linarith only [mul_nonneg hv (sq_nonneg (a*y-b*x)),
    mul_nonneg (mul_nonneg hv ht) (sq_nonneg (a-b)), mul_nonneg ht (sq_nonneg (x-y))]

theorem scalar_split (n H r : ℝ) (hn : 2 < n) :
    ((n-2)/n*H-r)^2 ≤ (n-2)/n*H^2 + n/2*r^2 := by
  have h : 0 < n := by linarith
  have d : 0 < n-2 := sub_pos.mpr hn
  have e : (n-2)/n*H^2 + n/2*r^2 - ((n-2)/n*H-r)^2 =
      (n-2)/(2*n^2)*(2*H+n*r)^2 := by field_simp; ring
  apply sub_nonneg.mp
  rw [e]
  positivity

theorem allocation (n a H x y B : ℝ) (hn : 2 < n) :
    a^2 * (B-x^2-y^2-(x+y)^2/(n-2)) + ((n-2)/n*H - a / √(n-2)*(x+y))^2 ≤
      a^2 * B + (n-2)/n*H^2 := by
  have hd : 0 < n-2 := sub_pos.mpr hn
  have hc := scalar_split n H (a / √(n-2)*(x+y)) hn
  rw [mul_pow (a / √(n-2)),div_pow,Real.sq_sqrt hd.le] at hc
  refine le_trans (add_le_add_right hc _) ?_
  have e : n / 2 * (a ^ 2 / (n - 2) * (x + y) ^ 2) =
      a^2 * ((x+y)^2/(n-2) + (x+y)^2/2) := by field_simp; ring
  rw [e]
  linarith only [mul_nonneg (sq_nonneg a) (sq_nonneg (x-y))]

def lam (k : ℕ) := √(((k:ℝ)-2)*(k-4))/(k-3)

theorem lam_sq (hk : 6 ≤ k) : lam k ^ 2 = ((k:ℝ)-2)*(k-4)/(k-3)^2 := by
  unfold lam
  have h : (6:ℝ) ≤ k := by exact_mod_cast hk
  rw [div_pow,Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]

def support (b : Fin k → ℝ) (H T : ℝ) (i j : Fin k) :=
  lam k * alpha k * variance b i j +
    (H - (b i+b j)) * (((k:ℝ)-2)/k*H - alpha k/√((k:ℝ)-2)*(b i+b j)) + T

theorem support_le (hk : 6 ≤ k) (b : Fin k → ℝ) (hb : ∑ i, b i = 0)
    (H T : ℝ) (hT : 0 ≤ T) (i j : Fin k) (hij : i ≠ j) :
    support b H T i j ≤
      √(((k:ℝ)-2)*(k-4)/(k-3)^2 * variance b i j + (H-(b i+b j))^2 + T) *
      √(alpha k ^ 2 * (∑ i, b i ^ 2) + ((k:ℝ)-2)/k*H^2 + T) := by
  have hv := variance_nonneg hk b hb i j hij
  unfold support
  rw [← lam_sq hk]
  refine le_trans (three_cs _ _ _ _ _ _ hv hT) ?_
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply sqrt_le_sqrt
  exact add_le_add_left (allocation _ _ _ _ _ _ (by exact_mod_cast (by omega : 2 < k))) _

theorem alpha_coeff (hk : 6 ≤ k) :
    lam k * ((k:ℝ)*(k-3)) + (√((k:ℝ)-2))⁻¹ * (2 * (k-2)) = (k:ℝ)*(k-1)*alpha k := by
  have hh : (6:ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0:ℝ) < k := by linarith
  have h1 : 0 < (k:ℝ)-1 := by linarith
  have h2 : 0 < (k:ℝ)-2 := by linarith
  have h3 : 0 < (k:ℝ)-3 := by linarith
  have e : (√((k:ℝ)-2))⁻¹ * (2 * (k-2)) = 2 * √((k:ℝ)-2) := by
    have hs := Real.sqrt_pos.mpr h2
    field_simp
    rw [Real.sq_sqrt h2.le]
  rw [e]
  unfold lam alpha
  field_simp

theorem total_support (hk : 6 ≤ k) (b : Fin k → ℝ) (hb : ∑ i, b i = 0)
    (H T : ℝ) :
    total (support b H T) = (k:ℝ)*(k-1) *
      (alpha k ^ 2 * (∑ i, b i ^ 2) + ((k:ℝ)-2)/k*H^2 + T) := by
  let c := ((k:ℝ)-2)/k
  let d := alpha k/√((k:ℝ)-2)
  have e : support b H T = fun i j => lam k * alpha k * variance b i j +
      ((c*H^2 - (c+d)*H*(b i+b j)) + d*(b i+b j)^2) + T := by
    funext i j
    unfold support c d
    ring
  rw [e,total_add,total_add,total_add,total_sub,total_mul,total_mul,total_mul,total_const,
    total_const,total_variance hk b hb,total_pair b hb,total_mul,total_pair_sq b hb]
  unfold c d
  rw [div_eq_mul_inv (alpha k)]
  have hp := congrArg (fun x => x * alpha k * (∑ i, b i^2)) (alpha_coeff hk)
  linarith only [hp]

theorem omit_two (hk : 6 ≤ k) (b : Fin k → ℝ) (hb : ∑ i, b i = 0)
    (H T : ℝ) (hT : 0 ≤ T) :
    Real.sqrt (alpha k ^ 2 * (∑ i, b i ^ 2) + ((k:ℝ)-2)/k*H^2 + T) ≤
      (∑ i, ∑ j, if i = j then 0 else
         Real.sqrt (((k:ℝ)-2)*(k-4)/(k-3)^2 * variance b i j + (H-(b i+b j))^2 + T)) /
      ((k:ℝ)*(k-1)) := by
  let D := alpha k ^ 2 * (∑ i, b i ^ 2) + ((k:ℝ)-2)/k*H^2 + T
  let f := fun (i j : Fin k) =>
    Real.sqrt (((k:ℝ)-2)*(k-4)/(k-3)^2 * variance b i j + (H-(b i+b j))^2 + T)
  have hh : (6:ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0:ℝ) < k := by linarith
  have h1 : 0 < (k:ℝ)-1 := by linarith
  have h2 : 0 < (k:ℝ)-2 := by linarith
  have hd : 0 ≤ D := by unfold D; positivity
  change √D ≤ total f / _
  rw [le_div_iff₀ (mul_pos h0 h1)]
  rcases eq_or_lt_of_le hd with h|h
  · rw [← h, Real.sqrt_zero,zero_mul]
    unfold total
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> [exact le_rfl; exact sqrt_nonneg _]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr h)
  rw [mul_right_comm,← sq,Real.sq_sqrt hd,mul_comm D]
  change (k:ℝ)*(k-1)*(alpha k ^ 2 * (∑ i, b i ^ 2) + ((k:ℝ)-2)/k*H^2 + T) ≤ _
  rw [← total_support hk b hb, total, total, sum_mul]
  apply sum_le_sum
  intro i _
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  by_cases e : i = j
  · simp only [e,ite_true,zero_mul,le_refl]
  simp only [ite_eq_right e]
  exact support_le hk b hb H T hT i j e

end Fourier.Omit
