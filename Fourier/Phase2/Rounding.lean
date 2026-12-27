module
public import Fourier.Phase2.Nearest
public import Fourier.Phase2.Trig

/-!
# Nearest labels for the positive-product case

Strict positivity excludes half-integer ties. The coefficient order therefore
determines a prefix of twos followed by an even number of ones. When the product
is also larger than the radial estimate, the squared label norm is at most 144.
-/

@[expose] public section
noncomputable section
namespace Fourier.Nearest
open Finset Cert Real Trig

variable {m : ℕ}

def rounded (a : Fin m → ℝ) (z : ℝ) (i : Fin m) := ⌊z * a i + 1/2⌋₊

/-- All structural information about a positive-product nearest label. -/
structure PositiveLabel (a : Fin m → ℝ) (z : ℝ) (h k : ℕ) : Prop where
  fits : h+k ≤ m
  parity : k % 2 = 0
  exact_rounding : rounded a z = label h k
  strict : ∀ i, |z * a i - (label h k i : ℝ)| < 1/2

lemma positive_label (a : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : Antitone a) {z : ℝ} (hz : 0 ≤ z)
    (hsmall : ∀ i, z * a i < 5/2) (hp : 0 < ∏ i, cos (π * (z * a i))) :
    ∃ h k, PositiveLabel a z h k := by
  have hv : Antitone (rounded a z) := fun i j hij => Nat.floor_mono
    (add_le_add_left (mul_le_mul_of_nonneg_left (hs hij) hz) _)
  obtain ⟨h,k,hk,e⟩ := as_label (rounded a z) hv
    (fun i => (nearest (mul_nonneg hz (ha i))).2 (hsmall i))
  have ht (i : Fin m) : |z * a i - (label h k i : ℝ)| ≤ 1/2 := by
    rw [← e]
    exact (nearest (mul_nonneg hz (ha i))).1
  refine ⟨h,k,hk,?_,e,?_⟩
  · by_contra hodd
    have ho : Odd (∑ i : Fin m, label h k i) := by
      rw [label_nat h k hk]
      exact ⟨h+k/2, by omega⟩
    exact hp.not_ge (prod_nonpos_of_odd univ (fun i _ => ht i) ho)
  · intro i
    refine lt_of_le_of_ne (ht i) ?_
    intro he
    have hzero : cos (π * (z * a i)) = 0 := by
      apply abs_eq_zero.mp
      rw [abs_cos_shift _ _ (ht i), he, mul_one_div, cos_pi_div_two]
    exact hp.ne' (Finset.prod_eq_zero (mem_univ i) hzero)

/-- Standalone sign dichotomy. Normalization is unnecessary for this step. -/
theorem rounding_cases (a : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : Antitone a) {z : ℝ} (hz : 0 ≤ z)
    (hsmall : ∀ i, z * a i < 5/2) :
    (∏ i, cos (π * (z * a i))) ≤ 0 ∨ ∃ h k, PositiveLabel a z h k := by
  rcases le_or_gt (∏ i, cos (π * (z * a i))) 0 with h | h
  · exact Or.inl h
  · exact Or.inr (positive_label a ha hs hz hsmall h)

/-- For a unit vector an explicit formula supplies the squared distance. -/
lemma PositiveLabel.distance {a : Fin m → ℝ} {z : ℝ} {h k : ℕ}
    (hl : PositiveLabel a z h k) (hn : ∑ i, a i ^ 2 = 1) :
    (∑ i, (z * a i - (rounded a z i : ℝ))^2) =
      z^2 + ((4*h+k : ℕ) : ℝ) - 2*z*(Prefix a h + Prefix a (h+k)) := by
  rw [hl.exact_rounding, distance_formula univ _ z hn, label_sq _ _ hl.fits, label_score]

/-- Any unit-vector product escaping the radial estimate has a bounded label
and a certified Gaussian upper bound expressed only through prefix sums. -/
theorem bounded_label (a : Fin m → ℝ) (hn : ∑ i, a i ^ 2 = 1)
    (ha : ∀ i, 0 ≤ a i) (hs : Antitone a) {z : ℝ} (hz : 0 ≤ z) (hz12 : z ≤ 12)
    (hsmall : ∀ i, z * a i < 5/2)
    (hp : exp (-(π^2/2)*(12-z)^2) < ∏ i, cos (π * (z * a i))) :
    ∃ h k, PositiveLabel a z h k ∧ 4*h+k ≤ 144 ∧
      (∏ i, cos (π * (z * a i))) ≤
        exp (-(π^2/2)*(z^2 + ((4*h+k : ℕ) : ℝ) - 2*z*(Prefix a h + Prefix a (h+k)))) := by
  obtain ⟨h,k,hl⟩ := positive_label a ha hs hz hsmall ((exp_pos _).trans hp)
  refine ⟨h,k,hl,?_,?_⟩
  · by_contra hd
    have hd' : (12 : ℝ)^2 ≤ ∑ i : Fin m, (label h k i : ℝ)^2 := by
      rw [label_sq h k hl.fits]
      exact_mod_cast (by omega : 12^2 ≤ 4*h+k)
    exact hp.not_ge ((le_abs_self _).trans
      (prod_large univ hz hz12 hn (fun i _ => (hl.strict i).le) hd'))
  · apply (le_abs_self _).trans
    apply prod_gaussian univ (k := label h k) (fun i _ => (hl.strict i).le)
    rw [distance_formula univ _ z hn, label_sq _ _ hl.fits, label_score]

end Fourier.Nearest
