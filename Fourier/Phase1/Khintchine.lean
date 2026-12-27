module
public import Fourier.Phase1.Cube
public import Fourier.Phase1.Normalize

/-!
# Sharp first-moment Khintchine inequality for independent signs

For an even function on the discrete cube, its variance is at most half the
sum of its squared coordinate differences. We prove this simultaneously with
the ordinary variance estimate, by splitting off one coordinate at a time.
The odd branch of an even function has mean zero after the sign is removed.
-/
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions

namespace Fourier.Khintchine

variable {ι : Type} [DecidableEq ι]

def flip (i : ι) (x : Cube ι) : Cube ι := x + Pi.single i (1 : ZMod 2)

lemma flip_comm (i j : ι) (x : Cube ι) : flip i (flip j x) = flip j (flip i x) := by
  unfold flip
  exact add_right_comm _ _ _

@[simp] lemma flip_same (i : ι) (x : Cube ι) : flip i x i = x i + 1 := by
  simp [flip]

lemma flip_other {i j : ι} (h : j ≠ i) (x : Cube ι) : flip i x j = x j := by
  simp [flip, h]

def avg (i : ι) (f : Cube ι → ℝ) (x : Cube ι) : ℝ := (f x + f (flip i x)) / 2
def diff (i : ι) (f : Cube ι → ℝ) (x : Cube ι) : ℝ := (f x - f (flip i x)) / 2
def branch (i : ι) (f : Cube ι → ℝ) (x : Cube ι) : ℝ := diff i f x * bit (x i)

def Depends (s : Finset ι) (f : Cube ι → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

def Symmetric (f : Cube ι → ℝ) : Prop := ∀ x, f (x + 1) = f x

lemma depends_split {s : Finset ι} {i : ι} {f : Cube ι → ℝ} (hi : i ∉ s)
    (hf : Depends (insert i s) f) :
    Depends s (avg i f) ∧ Depends s (branch i f) := by
  suffices h : ∀ x y : Cube ι, (∀ j ∈ s, x j = y j) →
      avg i f x = avg i f y ∧ branch i f x = branch i f y from
    ⟨fun x y hxy => (h x y hxy).1, fun x y hxy => (h x y hxy).2⟩
  intro x y hxy
  have hne (j : ι) (hj : j ∈ s) : j ≠ i := by rintro rfl; exact hi hj
  have split : x i = y i ∨ x i = y i + 1 :=
    (by decide : ∀ u v : ZMod 2, u = v ∨ u = v + 1) (x i) (y i)
  rcases split with he | he
  · have h₁ : f x = f y := by
      apply hf
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact he
      · exact hxy j hj
    have h₂ : f (flip i x) = f (flip i y) := by
      apply hf
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp [he]
      · rw [flip_other (hne j hj), flip_other (hne j hj), hxy j hj]
    simp only [avg, branch, diff, h₁, h₂, he, and_self]
  · have h₁ : f x = f (flip i y) := by
      apply hf
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp [he]
      · rw [flip_other (hne j hj), hxy j hj]
    have h₂ : f (flip i x) = f y := by
      apply hf
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp [he, add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl]
      · rw [flip_other (hne j hj), hxy j hj]
    unfold avg branch diff
    rw [h₁, h₂, he, bit_add, bit_one]
    constructor <;> ring

lemma symmetric_split {f : Cube ι → ℝ} (i : ι) (hf : Symmetric f) :
    Symmetric (avg i f) ∧ ∀ x, branch i f (x + 1) = -branch i f x := by
  unfold Symmetric at hf
  have hs (x : Cube ι) : flip i (x + 1) = flip i x + 1 := add_right_comm _ _ _
  constructor
  · intro x
    simp only [avg, hs, hf]
  · intro x
    simp only [branch, diff, hs, hf, Pi.add_apply, Pi.one_apply, bit_add, bit_one]
    ring

variable [Fintype ι]

def variance (f : Cube ι → ℝ) : ℝ := (𝔼 x, (f x)^2) - (𝔼 x, f x)^2
def energy (f : Cube ι → ℝ) (i : ι) : ℝ := 𝔼 x, (diff i f x)^2

lemma expect_flip (i : ι) (f : Cube ι → ℝ) : (𝔼 x, f (flip i x)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight (Pi.single i (1 : ZMod 2) : Cube ι)) _ f (fun _ => rfl)

lemma expect_avg (i : ι) (f : Cube ι → ℝ) : (𝔼 x, avg i f x) = 𝔼 x, f x := by
  unfold avg
  rw [← expect_div, expect_add_distrib, expect_flip]
  ring

lemma variance_split (i : ι) (f : Cube ι → ℝ) :
    variance (avg i f) + energy f i = variance f := by
  have h : (𝔼 x, ((avg i f x)^2 + (diff i f x)^2)) = 𝔼 x, avg i (fun z => (f z)^2) x := by
    apply expect_congr rfl
    intro x _
    unfold avg diff
    ring
  rw [expect_add_distrib, expect_avg] at h
  unfold variance energy
  rw [expect_avg]
  linarith only [h]

lemma energy_split {i j : ι} (hj : j ≠ i) (f : Cube ι → ℝ) :
    energy (avg i f) j + energy (branch i f) j = energy f j := by
  unfold energy
  rw [← expect_add_distrib, ← expect_avg i (fun x => (diff j f x)^2)]
  apply expect_congr rfl
  intro x _
  simp only [avg, branch, diff, flip_other (Ne.symm hj), flip_comm i j]
  rcases bit_cases (x i) with hb | hb <;> rw [hb] <;> ring

lemma variance_branch (i : ι) {f : Cube ι → ℝ} (hf : Symmetric f) :
    variance (branch i f) = energy f i := by
  have h := (symmetric_split i hf).2
  have hz : (𝔼 x, branch i f x) = 0 := by
    have he : (𝔼 x, branch i f (x+1)) = 𝔼 x, branch i f x :=
      Fintype.expect_equiv (Equiv.addRight (1 : Cube ι)) _ (branch i f) (fun _ => rfl)
    simp only [h, expect_neg_distrib] at he
    linarith
  unfold variance energy
  rw [hz, zero_pow (by decide : 2 ≠ 0), sub_zero]
  apply expect_congr rfl
  intro x _
  rw [branch, mul_pow, sq (bit _), bit_mul, mul_one]

/-- The ordinary and the even-function variance estimates. -/
theorem poincare (s : Finset ι) (f : Cube ι → ℝ) (hf : Depends s f) :
    variance f ≤ ∑ i ∈ s, energy f i ∧
    (Symmetric f → 2 * variance f ≤ ∑ i ∈ s, energy f i) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have hc : f = fun _ => f 0 := funext fun x => hf x 0 (by simp)
    rw [hc]
    simp [variance]
  | @insert i s hi ih =>
    obtain ⟨hp,hq⟩ := depends_split hi hf
    obtain ⟨hpo,hpe⟩ := ih _ hp
    have hqo := (ih _ hq).1
    have hsum : (∑ j ∈ s, energy (avg i f) j) + ∑ j ∈ s, energy (branch i f) j =
        ∑ j ∈ s, energy f j := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      exact energy_split (by rintro rfl; exact hi hj) f
    rw [sum_insert hi]
    have hv := variance_split i f
    constructor
    · have hq0 : 0 ≤ ∑ j ∈ s, energy (branch i f) j :=
        sum_nonneg fun _ _ => expect_nonneg (fun _ _ => sq_nonneg _)
      linarith only [hv, hpo, hsum, hq0]
    · intro h
      rw [variance_branch i h] at hqo
      linarith only [hv, hpe (symmetric_split i h).1, hsum, hqo]

lemma diff_form (a : ι → ℝ) (i : ι) (x : Cube ι) :
    diff i (form a) x = a i * bit (x i) := by
  unfold diff form
  rw [← sum_sub_distrib, sum_eq_single i]
  · rw [flip_same, bit_add, bit_one]
    ring
  · intro j _ hj
    rw [flip_other hj, sub_self]
  · simp

lemma corr_form (a : ι → ℝ) (i : ι) : corr (form a) i = a i := by
  have he (x : Cube ι) : avg i (fun y => form a y * bit (y i)) x = a i := by
    calc
      _ = diff i (form a) x * bit (x i) := by
        unfold avg diff
        dsimp only
        rw [flip_same, bit_add, bit_one]
        ring
      _ = _ := by rw [diff_form, mul_assoc, bit_mul, mul_one]
  unfold corr
  rw [← expect_avg i]
  simp only [he, Fintype.expect_const]

lemma second_form (a : ι → ℝ) : (𝔼 x, |form a x| ^ 2) = ∑ i, a i ^ 2 := by
  simp only [sq_abs]
  simpa only [sq, corr_form] using (dual_identity (form a) a).symm

omit [DecidableEq ι] in
lemma symm_abs_form (a : ι → ℝ) : Symmetric (fun x => |form a x|) := by
  intro x
  simp only [form, Pi.add_apply, Pi.one_apply, bit_add, bit_one, mul_neg, mul_one,
    sum_neg_distrib, abs_neg]

lemma energy_abs_form (a : ι → ℝ) (i : ι) :
    energy (fun x => |form a x|) i ≤ a i ^ 2 := by
  unfold energy
  rw [← Fintype.expect_const (ι := Cube ι) (a i ^ 2)]
  apply expect_le_expect
  intro x _
  calc
    _ ≤ (diff i (form a) x) ^ 2 := by
      unfold diff
      have h := le_abs_self (form a x * form a (flip i x))
      rw [abs_mul] at h
      linarith only [h, sq_abs (form a x), sq_abs (form a (flip i x))]
    _ = a i ^ 2 := by rw [diff_form, mul_pow, sq (bit _), bit_mul, mul_one]

/-- Sharp first-moment inequality on the full cube, including dimension zero. -/
theorem lower (a : ι → ℝ) : Real.sqrt ((∑ i, a i ^ 2) / 2) ≤ F a := by
  have h := (poincare univ (fun x => |form a x|) (by
    intro x y hxy
    rw [show x = y from funext (fun i => hxy i (mem_univ i))])).2 (symm_abs_form a)
  have hs := h.trans (sum_le_sum (fun i _ => energy_abs_form a i))
  unfold variance at hs
  rw [second_form] at hs
  unfold F
  apply (Real.sqrt_le_left (expect_nonneg (fun _ _ => abs_nonneg _))).mpr
  linarith only [hs]

theorem normalized (a : ι → ℝ) (ha : (∑ i, a i ^ 2) = 1) : 707 / 1000 ≤ F a := by
  refine le_trans ?_ (lower a)
  rw [ha]
  apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
  norm_num

theorem normalized_dual (a : ι → ℝ) (g : Cube ι → ℝ) (ha : (∑ i, a i ^ 2) = 1)
    (he : ∀ x, g x * form a x = |form a x|) : 707 / 1000 ≤ ∑ i, a i * corr g i := by
  rw [dual_identity]
  simp only [he]
  exact normalized a ha

/-- The classical uniform half-weight estimate in homogeneous form. -/
theorem homogeneous_half (a : ι → ℝ) (g : Cube ι → ℝ)
    (h0 : ∀ x, form a x ≠ 0) (he : ∀ x, g x * form a x = |form a x|) :
    1 / 2 ≤ ∑ i, corr g i ^ 2 := by
  have hp : 0 < ∑ i, a i ^ 2 := by
    refine lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) ?_
    intro h
    have hz := (sum_sq_eq_zero_iff univ a).mp h.symm
    exact h0 0 (sum_eq_zero fun i hi => by rw [hz i hi, zero_mul])
  have h := sum_mul_sq_le_sq_mul_sq univ a (corr g)
  rw [dual_identity] at h
  simp only [he] at h
  have hh := (Real.sqrt_le_iff.mp (lower a)).2
  unfold F at hh
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh, h]

/-- The same estimate in the problem's definitions, including zero ties. -/
theorem affine_half {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsLTF f) :
    1 / 2 ≤ fourierWeightLE 1 f := by
  obtain ⟨a,h0,_,he⟩ := homogeneous f hf
  rw [← lift_weight]
  exact homogeneous_half a _ h0 he

end Fourier.Khintchine
