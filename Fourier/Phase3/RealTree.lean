module

public import Fourier.Phase3.Tree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Tactic.Linarith

/-!
# Transferring the finite partition to real coefficients

Cuts compare the unrounded real coefficients with the certificate integers
in millionths. Each split preserves the closed box inequalities for at least
one child. The integer tests for pruning a leaf are checked directly against
the prefix sums and squared norm of a real vector.
-/

@[expose] public section
noncomputable section
namespace Fourier.Cert
open Finset
variable {m : ℕ}

def InBox (a : Fin m → ℝ) (b : Box) : Prop :=
  ∀ i : Fin m, (b.lo i.val : ℝ) ≤ 1000000 * a i ∧ 1000000 * a i ≤ b.hi i.val

def Prefix (a : Fin m → ℝ) (n : ℕ) : ℝ := ∑ i : Fin m with i.val < n, a i

theorem prefix_zero (a : Fin m → ℝ) : Prefix a 0 = 0 := by
  simp [Prefix]

theorem prefix_succ (a : Fin m → ℝ) {n : ℕ} (h : n < m) :
    Prefix a (n+1) = Prefix a n + a ⟨n,h⟩ := by
  have he : (univ.filter fun i : Fin m => i.val < n + 1) =
      insert (⟨n,h⟩ : Fin m) (univ.filter fun i => i.val < n) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  unfold Prefix
  rw [he, sum_insert (by simp), add_comm]

theorem box_energy {a : Fin m → ℝ} {b : Box} (hb : InBox a b) {n : ℕ} (h : n ≤ m) :
    (sqSum b.lo n : ℝ) ≤ 1000000000000 * Prefix (fun i => a i ^ 2) n := by
  induction n with
  | zero => simp [sqSum, prefix_zero]
  | succ n ih =>
    have hn : n < m := h
    have hs : (b.lo n : ℝ) ^ 2 ≤ (1000000 * a ⟨n,hn⟩) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hb ⟨n,hn⟩).1 2
    rw [sqSum, Nat.cast_add, Nat.cast_mul, prefix_succ _ hn]
    linarith only [hs, ih hn.le]

theorem box_consistent {a : Fin m → ℝ} {b : Box} (hb : InBox a b) {n : ℕ} (h : n ≤ m) :
    consistent b n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n < m := h
    have hle : (b.lo n : ℝ) ≤ b.hi n := (hb ⟨n,hn⟩).1.trans (hb ⟨n,hn⟩).2
    have hh : b.lo n ≤ b.hi n := by exact_mod_cast hle
    simp [consistent, hh, ih hn.le]

/-- No box containing the given vector is removed by a pruning test. -/
theorem real_active (hm : 8 ≤ m) (a : Fin m → ℝ) (hn : ∑ i, a i ^ 2 = 1)
    (hp : Prefix a 2 < 1182 / 1000) (hu : Prefix a 4 < 1842 / 1000)
    {b : Box} (hb : InBox a b) : reason b = 0 := by
  have h₀ : 0 < m := by omega
  have h₁ : 1 < m := by omega
  have h₂ : 2 < m := by omega
  have h₃ : 3 < m := by omega
  have hpref : Prefix a 2 = a ⟨0,h₀⟩ + a ⟨1,h₁⟩ := by
    rw [prefix_succ a h₁, prefix_succ a h₀, prefix_zero, zero_add]
  have hpair : (b.p : ℝ) ≤ 1000000 * Prefix a 2 := by
    rw [Box.p, Nat.cast_add, hpref, mul_add]
    exact add_le_add (hb ⟨0,h₀⟩).1 (hb ⟨1,h₁⟩).1
  have hquad : (b.u : ℝ) ≤ 1000000 * Prefix a 4 := by
    rw [Box.u, Nat.cast_add, Nat.cast_add, prefix_succ a h₃, prefix_succ a h₂,
        mul_add, mul_add]
    exact add_le_add (add_le_add hpair (hb ⟨2,h₂⟩).1) (hb ⟨3,h₃⟩).1
  have hp' : b.p < 1182000 := by
    exact_mod_cast (show (b.p : ℝ) < 1182000 by linarith only [hp, hpair])
  have hu' : b.u < 1842000 := by
    exact_mod_cast (show (b.u : ℝ) < 1842000 by linarith only [hu, hquad])
  have he : Prefix (fun i => a i ^ 2) 8 ≤ 1 := by
    rw [← hn]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sq_nonneg (a i))
  have he' : sqSum b.lo 8 ≤ 1000000000000 := by
    exact_mod_cast (show (sqSum b.lo 8 : ℝ) ≤ 1000000000000 by
      linarith only [box_energy hb hm, he])
  simp [reason, Nat.not_le.mpr hp', Nat.not_le.mpr hu', Nat.not_lt.mpr he', box_consistent hb hm]

theorem wellFormed_depth (tr : Tree) (n : ℕ) (h : wellFormed tr n = true) : n ≤ 8 := by
  induction tr with
  | leaf => exact of_decide_eq_true h
  | fork c t l r il _ =>
    simp only [wellFormed, Bool.and_eq_true] at h
    exact il h.1.2

theorem real_split (a : Fin m → ℝ) (hs : Antitone a) (b : Box) (c t : ℕ)
    (hc : b.axis c < m) (hb : InBox a b) :
    InBox a (b.left c t) ∨ InBox a (b.right c t) := by
  let i : Fin m := ⟨b.axis c, hc⟩
  by_cases e : 1000000 * a i ≤ (t : ℝ)
  · left
    intro j
    refine ⟨(hb j).1, ?_⟩
    simp only [Box.left]
    split
    · rename_i hj
      rw [Nat.cast_min]
      exact le_min (hb j).2 ((mul_le_mul_of_nonneg_left
        (hs (show i ≤ j from hj)) (by norm_num : (0:ℝ) ≤ 1000000)).trans e)
    · exact (hb j).2
  · right
    intro j
    refine ⟨?_, (hb j).2⟩
    simp only [Box.right]
    split
    · rename_i hj
      rw [Nat.cast_max]
      exact max_le (hb j).1 ((le_of_not_ge e).trans (mul_le_mul_of_nonneg_left
        (hs (show j ≤ i from hj.1)) (by norm_num : (0:ℝ) ≤ 1000000)))
    · exact (hb j).1

theorem real_tree_aux (hm : 9 ≤ m) (a : Fin m → ℝ)
    (hn : ∑ i, a i ^ 2 = 1) (hs : Antitone a)
    (hp : Prefix a 2 < 1182 / 1000) (hu : Prefix a 4 < 1842 / 1000)
    {Q : Prop} (tr : Tree) (b : Box) (hw : wellFormed tr b.depth = true)
    (hb : InBox a b) (h : AllOpen (fun box => InBox a box → Q) tr b) : Q := by
  induction tr generalizing b with
  | leaf => exact h (real_active (by omega) a hn hp hu hb) hb
  | fork c t l r il ir =>
    have hd := wellFormed_depth (.fork c t l r) b.depth hw
    simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hw
    have hc : c ≤ b.depth := hw.1.1.1.1
    have hax : b.axis c < m := by
      unfold Box.axis
      split <;> omega
    rw [AllOpen] at h
    rcases real_split a hs b c t hax hb with hl|hr
    · exact il (b.left c t) hw.1.2 hl h.1
    · exact ir (b.right c t) hw.2 hr h.2

/-- A proof for every surviving real box discharges the full tree. -/
theorem real_tree_sound (hm : 144 ≤ m) (a : Fin m → ℝ) (hn : ∑ i, a i ^ 2 = 1)
    (ha : ∀ i, 0 ≤ a i) (hs : Antitone a) (hc : ∀ i, a i < 4 / 5)
    (hp : Prefix a 2 < 1182 / 1000) (hu : Prefix a 4 < 1842 / 1000)
    {Q : Prop} (tr : Tree) (hw : wellFormed tr 0 = true)
    (h : AllOpen (fun b => InBox a b → Q) tr root) : Q := by
  apply real_tree_aux (by omega) a hn hs hp hu tr root hw _ h
  intro i
  simp only [root, Nat.cast_zero, Nat.cast_ofNat]
  exact ⟨mul_nonneg (by norm_num) (ha i), by linarith only [hc i]⟩

end Fourier.Cert
