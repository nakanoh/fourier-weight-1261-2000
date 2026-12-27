module
public import Fourier.Phase1.QuadCut
public import Fourier.Phase1.PairReduction
public import Fourier.Phase1.BlocksCoverage
public import Fourier.Phase1.Tie
public import Fourier.Phase2.Rounding
public import Fourier.Phase3.Inventory
public import Fourier.Phase3.Affine

/-! This is a conditional reduction. Neither of the two inputs is asserted. -/
@[expose] public section
noncomputable section
namespace Fourier
open Books.AnalysisOfBooleanFunctions Blocks Cert Poly

/-- Control of the signed support function on a block and its ties. -/
def SliceControl : Prop :=
  ∀ {m : ℕ} (a : Fin m → ℝ), 144 ≤ m → (∑ i, a i^2 = 1) →
    (∀ i, 0 ≤ a i) → Antitone a → (∀ i, a i < 4/5) → (∃ i, 5/42 < a i) →
    Prefix a 2 < 1182/1000 → Prefix a 4 < 1842/1000 →
    ∀ r ∈ rows, (r.C : ℝ) ≤ Prefix a r.h + Prefix a (r.h+r.k) → r.k ≠ 2 → TieBound a r

/-- For each real box that can contain the input, justify the proposed digits
of the selected product estimate where the box comparison falls short. -/
def ProductControl : Prop :=
  ∀ {m : ℕ} (a : Fin m → ℝ), 144 ≤ m → (∑ i, a i^2 = 1) →
    (∀ i, 0 ≤ a i) → Antitone a → (∀ i, a i < 4/5) → (∃ i, 5/42 < a i) →
    Prefix a 2 < 1182/1000 → Prefix a 4 < 1842/1000 →
    (∀ r ∈ rows, Prefix a r.h + Prefix a (r.h+r.k) < (r.C : ℝ)) →
    Each (unverified a) certificate witnesses root

theorem reduce_to_two_estimates (hs : SliceControl) (hd : ProductControl) : Goal1261 := by
  apply PairCut.reduce_pair
  intro m a g h hp
  have hu := Quad.prefix4 a g h hp
  have hc (i : Fin m) : a i < 4/5 := by
    obtain ⟨ha,hb,hc,hu'⟩ := h.bounds i
    exact ((ha.trans hb).trans_lt hc).trans hu'
  have hf := (F_le_sqrt a g h.unitSq h.aligns).trans_lt
    (Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _) h.low)
  by_cases sm : ∃ i, 5/42 < a i
  · have hrow (r : Row) (hr : r ∈ rows) :
        Prefix a r.h + Prefix a (r.h+r.k) < (r.C : ℝ) := by
      by_contra! hlarge
      have hm := (row_length hr).trans h.dim
      have ht := hs a h.dim h.unitSq h.nonneg h.sorted hc sm hp hu r hr hlarge
      exact hlarge.not_gt (block_cut h hr (vector_F hm hr) (slice_of_ties a hm hr ht))
    have H := hd a h.dim h.unitSq h.nonneg h.sorted hc sm hp hu hrow
    apply real_tree_sound h.dim a h.unitSq h.nonneg h.sorted hc hp hu certificate valid_splits
    exact check_sound (P := unverified a)
      (Q := fun b => InBox a b → False)
      (fun b n v hv he hb => hf.not_ge (F_large Poly.verified a n v
        (checked_products a h.dim h.unitSq h.nonneg h.sorted b n v hv hb) he).le)
      _ _ _ arithmetic_ok H
  · exact hf.not_ge (Regular.regular_bound Poly.verified a h.unitSq h.nonneg
      (fun i => le_of_not_gt (fun hi => sm ⟨i,hi⟩))).le

end Fourier
