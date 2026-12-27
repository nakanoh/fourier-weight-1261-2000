module
public import Fourier.Phase1.Cube
public import Mathlib.Algebra.BigOperators.Field
@[expose] public section
noncomputable section
open scoped BigOperators
open scoped Classical
open Finset
namespace Books.AnalysisOfBooleanFunctions
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Shift the bias to make the representation strict, preserving every positive tie. -/
theorem strict_shift (t : ι → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, t x + δ ≠ 0 ∧ (0 ≤ t x ↔ 0 ≤ t x + δ) := by
  let s := univ.filter fun x => t x < 0
  by_cases h : s.Nonempty
  · obtain ⟨i, hi, hm⟩ := exists_min_image s (fun x => -t x) h
    have ht : t i < 0 := (mem_filter.mp hi).2
    refine ⟨-t i/2, by linarith, fun x => ?_⟩
    by_cases hx : t x < 0
    · have hh : -t i ≤ -t x := hm x (mem_filter.mpr ⟨mem_univ _, hx⟩)
      exact ⟨by linarith, by constructor <;> intro <;> linarith⟩
    · exact ⟨by linarith, by constructor <;> intro <;> linarith⟩
  · refine ⟨1, by norm_num, fun x => ?_⟩
    have hx : ¬ t x < 0 := fun hx => h ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    exact ⟨by linarith, by constructor <;> intro <;> linarith⟩

theorem expect_fst (u : ι → ℝ) [Nonempty κ] :
    (𝔼 x : ι × κ, u x.1) = 𝔼 i, u i := by
  rw [← univ_product_univ, expect_product]
  simp only [Fintype.expect_const]

def twist (x : Cube (Option ι)) : Cube ι := fun i => x (some i) + x none

theorem expect_twist [DecidableEq ι] (u : Cube ι → ℝ) :
    (𝔼 x : Cube (Option ι), u (twist x)) = 𝔼 x, u x := by
  let e : Cube (Option ι) ≃ ZMod 2 × Cube ι := Equiv.piOptionEquivProd
  let v : ZMod 2 × Cube ι → ℝ := fun p => u (p.2 + fun _ => p.1)
  rw [Fintype.expect_equiv e (fun x => u (twist x)) v (fun x => rfl), ← univ_product_univ, expect_product]
  have h (b : ZMod 2) : (𝔼 x : Cube ι, v (b,x)) = 𝔼 x, u x :=
    Fintype.expect_equiv (Equiv.addRight (fun _ => b : Cube ι)) _ u fun _ => rfl
  simp only [h, Fintype.expect_const]

def liftSign (f : Cube ι → ℝ) (x : Cube (Option ι)) : ℝ :=
  bit (x none) * f (twist x)

theorem lift_weight {n : ℕ} (f : Cube (Fin n) → ℝ) :
    ∑ i, corr (liftSign f) i ^ 2 = fourierWeightLE 1 f := by
  rw [weight_eq, Fintype.sum_option]
  have hn : corr (liftSign f) none = 𝔼 x, f x := by
    rw [← expect_twist f]
    apply expect_congr rfl
    intro x _
    simp [liftSign, mul_right_comm (bit (x none)) (f (twist x))]
  have hs (i : Fin n) : corr (liftSign f) (some i) = 𝔼 x, f x * bit (x i) := by
    rw [← expect_twist (fun x => f x * bit (x i))]
    apply expect_congr rfl
    intro x _
    simp only [liftSign, twist, bit_add]
    ring
  simp only [hn, hs, bit]

/-- Homogenization and removal of ties, valid also for constant functions and n = 0. -/
theorem homogeneous {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsLTF f) :
    ∃ a : Option (Fin n) → ℝ, (∀ x, form a x ≠ 0) ∧
      (∀ x, |liftSign f x| = 1) ∧
      (∀ x, liftSign f x * form a x = |form a x|) := by
  obtain ⟨c,b,hf⟩ := hf
  let t (x : Cube (Fin n)) := c + form b x
  obtain ⟨δ, _, hδ⟩ := strict_shift t
  let a : Option (Fin n) → ℝ := fun i => Option.elim i (c+δ) b
  have h (x : Cube (Option (Fin n))) : form a x = bit (x none) * (t (twist x) + δ) := by
    simp only [form, Fintype.sum_option, t, a, Option.elim, twist, bit_add]
    simp only [← mul_assoc, ← Finset.sum_mul]
    rcases bit_cases (x none) with r|r <;> rw [r] <;> ring
  have hsg (x : Cube (Fin n)) : f x = if 0 ≤ t x then 1 else -1 := hf x
  refine ⟨a, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [h]
    exact mul_ne_zero (by rcases bit_cases (x none) with r|r <;> simp [r]) (hδ _).1
  · simp only [liftSign, abs_mul, bit_abs, one_mul, hsg]
    split <;> simp
  · rw [h, abs_mul, bit_abs, one_mul, liftSign, mul_mul_mul_comm, bit_mul, one_mul, hsg]
    split
    · rename_i hp
      simp [abs_of_nonneg ((hδ _).2.mp hp)]
    · rename_i hp
      simp [abs_of_neg (lt_of_not_ge (mt (hδ _).2.mpr hp))]

def pad (a : ι → ℝ) : ι ⊕ Fin 144 → ℝ := Sum.elim a (fun _ => 0)
def padSign (g : Cube ι → ℝ) (x : Cube (ι ⊕ Fin 144)) := g (x ∘ Sum.inl)

theorem pad_form (a : ι → ℝ) (x : Cube (ι ⊕ Fin 144)) :
    form (pad a) x = form a (x ∘ Sum.inl) := by
  simp [form, Fintype.sum_sum_type, pad]

theorem pad_weight [DecidableEq ι] (g : Cube ι → ℝ) :
    ∑ i, corr (padSign g) i ^ 2 = ∑ i, corr g i ^ 2 := by
  classical
  have hl (i : ι) : corr (padSign g) (.inl i) = corr g i := by
    let e := Equiv.sumArrowEquivProdArrow ι (Fin 144) (ZMod 2)
    exact (Fintype.expect_equiv e _ (fun p => g p.1 * bit (p.1 i))
      (fun x => rfl)).trans (expect_fst (fun x => g x * bit (x i)))
  have hr (i : Fin 144) : corr (padSign g) (.inr i) = 0 := by
    let flip := Equiv.addRight (Pi.single (Sum.inr i) (1 : ZMod 2) : Cube (ι ⊕ Fin 144))
    have hf (x : Cube (ι ⊕ Fin 144)) : padSign g (flip x) = padSign g x := by
      unfold padSign
      apply congrArg g
      funext j
      simp [flip]
    let v := fun x => padSign g x * bit (x (.inr i))
    have he (x) : v (flip x) = -v x := by
      simp only [v, hf]
      simp [flip, bit_add]
    have h := Fintype.expect_equiv flip (fun x => v (flip x)) v fun _ => rfl
    simp only [he, expect_neg_distrib] at h
    change (𝔼 x, v x) = 0
    linarith
  simp [Fintype.sum_sum_type, hl, hr]

theorem descending (a : ι → ℝ) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, Antitone (fun i => |a (e i)|) := by
  let f := Fintype.equivFin ι
  let key := fun i => toLex (-|a i|, f i)
  have inj : Function.Injective key := by
    intro i j h
    exact f.injective (congrArg (fun p => (ofLex p).2) h)
  let _ := LinearOrder.lift' key inj
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  refine ⟨e.toEquiv, ?_⟩
  intro i j h
  have hkey : key (e i) ≤ key (e j) := e.monotone h
  have hl : -|a (e i)| ≤ -|a (e j)| := by
    rcases Prod.Lex.toLex_le_toLex.mp hkey with hl | hl
    · exact le_of_lt hl
    · exact le_of_eq hl.1
  exact neg_le_neg_iff.mp hl

def polarity (a : ι → ℝ) (i : ι) : ZMod 2 := if a i < 0 then 1 else 0

omit [Fintype ι] in
theorem polarity_mul (a : ι → ℝ) (i : ι) : a i * bit (polarity a i) = |a i| := by
  by_cases h : a i < 0
  · simp [polarity, h, abs_of_neg h]
  · simp [polarity, h, abs_of_nonneg (le_of_not_gt h)]

def relabel (a : ι → ℝ) (e : κ ≃ ι) : Cube κ ≃ Cube ι :=
  (e.arrowCongr (Equiv.refl (ZMod 2))).trans (Equiv.addRight (polarity a))

omit [Fintype ι] [Fintype κ] in
theorem relabel_bit (a : ι → ℝ) (e : κ ≃ ι) (x : Cube κ) (i : κ) :
    bit (relabel a e x (e i)) = bit (x i) * bit (polarity a (e i)) := by
  change bit (x (e.symm (e i)) + polarity a (e i)) = _
  rw [e.symm_apply_apply, bit_add]

theorem relabel_weight [DecidableEq ι] [DecidableEq κ] (a : ι → ℝ) (e : κ ≃ ι) (g : Cube ι → ℝ) :
    ∑ i, corr (g ∘ relabel a e) i ^ 2 = ∑ i, corr g i ^ 2 := by
  apply Fintype.sum_equiv e
  intro i
  have hh : corr g (e i) = corr (g ∘ relabel a e) i * bit (polarity a (e i)) := by
    unfold corr
    rw [expect_mul]
    symm
    apply Fintype.expect_equiv (relabel a e)
    intro x
    rw [relabel_bit, Function.comp_apply, mul_assoc]
  rw [hh, mul_pow, sq (bit _), bit_mul, mul_one]

theorem relabel_form (a : ι → ℝ) (e : κ ≃ ι) (x : Cube κ) :
    form (fun i => |a (e i)|) x = form a (relabel a e x) := by
  apply Fintype.sum_equiv e
  intro i
  dsimp only
  rw [relabel_bit, ← polarity_mul a (e i)]
  ring

/-- The hypotheses on a possible homogeneous counterexample. -/
structure Bad {m : ℕ} (a : Fin m → ℝ) (g : Cube (Fin m) → ℝ) : Prop where
  dim : 144 ≤ m
  unitSq : ∑ i, a i ^ 2 = 1
  nonneg : ∀ i, 0 ≤ a i
  sorted : Antitone a
  strict : ∀ x, form a x ≠ 0
  signs : ∀ x, |g x| = 1
  aligns : ∀ x, g x * form a x = |form a x|
  low : ∑ i, corr g i ^ 2 < 1261 / 2000

theorem Bad.bounds {m : ℕ} {a : Fin m → ℝ} {g : Cube (Fin m) → ℝ}
    (h : Bad a g) (i : Fin m) :
    a i ≤ F a ∧ F a ≤ Real.sqrt (∑ j, corr g j ^ 2) ∧
    Real.sqrt (∑ j, corr g j ^ 2) < Real.sqrt (1261 / 2000) ∧
    Real.sqrt (1261 / 2000) < 4/5 := by
  refine ⟨F_ge_coordinate a i, F_le_sqrt a g h.unitSq h.aligns,
    Real.sqrt_lt_sqrt (sum_nonneg fun _ _ => sq_nonneg _) h.low, ?_⟩
  exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)

theorem toBad [DecidableEq ι] (a : ι → ℝ) (g : Cube ι → ℝ)
    (hd : 144 ≤ Fintype.card ι) (h0 : ∀ x, form a x ≠ 0)
    (hs : ∀ x, |g x| = 1) (he : ∀ x, g x * form a x = |form a x|)
    (hw : ∑ i, corr g i ^ 2 < 1261 / 2000) :
    ∃ (b : Fin (Fintype.card ι) → ℝ) (v : Cube (Fin (Fintype.card ι)) → ℝ), Bad b v := by
  obtain ⟨e,hm⟩ := descending a
  let r := Real.sqrt (∑ i, a i ^ 2)
  have hr : 0 < r := by
    apply Real.sqrt_pos.mpr
    refine lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) ?_
    intro h
    have hz := (sum_sq_eq_zero_iff univ a).mp h.symm
    exact h0 0 (sum_eq_zero (fun i hi => by rw [hz i hi, zero_mul]))
  let b := fun i => |a (e i)| / r
  let ρ := relabel a e
  have hf (x) : form b x = form a (ρ x) / r := by
    rw [show ρ = relabel a e from rfl, ← relabel_form, form, form, sum_div]
    exact sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _
  refine ⟨b, g ∘ ρ, hd, ?_, (fun i => div_nonneg (abs_nonneg _) hr.le),
    (fun _ _ hij => div_le_div_of_nonneg_right (hm hij) hr.le), ?_, (fun x => hs _), ?_, ?_⟩
  · have hsq : r^2 = ∑ i, a i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    simp only [b, div_pow, sq_abs, ← sum_div]
    rw [e.sum_comp (fun i => a i ^ 2), ← hsq, div_self (pow_ne_zero 2 hr.ne')]
  · intro x
    rw [hf]
    exact div_ne_zero (h0 _) hr.ne'
  · intro x
    rw [hf, Function.comp_apply, ← mul_div_assoc, he, abs_div, abs_of_pos hr]
  · exact (relabel_weight a e g).trans_lt hw

/-- Sufficient uniform reduction for the exact problem definitions. -/
theorem reduce1261
    (exclude : ∀ {m : ℕ} (a : Fin m → ℝ) (g : Cube (Fin m) → ℝ), Bad a g → False) :
    Goal1261 := by
  intro n f hf
  by_contra hw
  replace hw := lt_of_not_ge hw
  obtain ⟨a,ha,hs,he⟩ := homogeneous f hf
  have hd : 144 ≤ Fintype.card (Option (Fin n) ⊕ Fin 144) := by
    simp
  obtain ⟨b,v,h⟩ := toBad (pad a) (padSign (liftSign f)) hd
    (by intro x; rw [pad_form]; exact ha _) (fun x => hs _)
    (by intro x; rw [pad_form]; exact he _)
    (by rw [pad_weight, lift_weight]; exact hw)
  exact exclude b v h

end Books.AnalysisOfBooleanFunctions
