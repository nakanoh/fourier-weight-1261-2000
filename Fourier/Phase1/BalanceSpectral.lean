module
public import Fourier.Phase1.Khintchine
public import Fourier.Phase1.BlockMoment

/-! An elementary spectral-gap criterion using only finite averages.
The relation `Span` allows algebraic construction of functions from modes
without invoking a diagonalization theorem. -/
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
namespace Fourier.Balance
variable {X : Type}

structure Lap (X : Type) where
  op : (X → ℝ) → X → ℝ
  add : ∀ f g x, op (fun y => f y + g y) x = op f x + op g x
  mul : ∀ (c : ℝ) f x, op (fun y => c * f y) x = c * op f x
  const : ∀ c x, op (fun _ => c) x = 0

variable {L : Lap X} {P Q : ℝ → Prop}

def Mode (L : Lap X) (a : ℝ) (f : X → ℝ) : Prop := ∀ x, L.op f x = a * f x

inductive Span (L : Lap X) (P : ℝ → Prop) : (X → ℝ) → Prop where
  | zero : Span L P (fun _ => 0)
  | eigen {a f} (ha : P a) (hf : Mode L a f) : Span L P f
  | add {f g} (hf : Span L P f) (hg : Span L P g) : Span L P (fun x => f x + g x)
  | const (c : ℝ) : Span L P (fun _ => c)

theorem Span.mul {f : X → ℝ} (h : Span L P f) (c : ℝ) : Span L P (fun x => c * f x) := by
  induction h with
  | zero => exact .const _
  | eigen ha hf =>
    apply Span.eigen ha
    intro x
    rw [L.mul, hf x]
    ring
  | add _ _ ih il => simp only [mul_add]; exact ih.add il
  | const => exact .const _

theorem Span.sum {ι : Type} (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Span L P (f i)) :
    Span L P (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Span.zero (L := L) (P := P))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf _ (mem_insert_self _ _)).add (ih fun j hj => hf _ (mem_insert_of_mem hj))

theorem Span.mono {f : X → ℝ} (h : Span L P f) (hp : ∀ a, P a → Q a) : Span L Q f := by
  induction h with
  | zero => exact .zero
  | eigen ha hf => exact .eigen (hp _ ha) hf
  | add _ _ ih il => exact ih.add il
  | const => exact .const _

theorem Span.solve {f : X → ℝ} (h : Span L P f) {b : ℝ} (hb : b ≠ 0) (hp : ¬P b) :
    ∃ g, Span L P g ∧ ∀ x, L.op g x - b * g x = f x := by
  induction h with
  | zero => exact ⟨_, .zero, fun x => by rw [L.const]; ring⟩
  | const c =>
    exact ⟨_, .const (-c / b), fun x => by rw [L.const]; field_simp; ring⟩
  | @eigen a f ha hf =>
    have hn : a - b ≠ 0 := sub_ne_zero.mpr (by rintro rfl; contradiction)
    refine ⟨_, (Span.eigen ha hf).mul (1 / (a-b)), fun x => ?_⟩
    rw [L.mul,hf x]
    field_simp
  | add _ _ ih il =>
    obtain ⟨u,hu,eu⟩ := ih
    obtain ⟨v,hv,ev⟩ := il
    refine ⟨_,hu.add hv,fun x => ?_⟩
    rw [L.add]
    linarith only [eu x,ev x]

theorem Span.extend {f : X → ℝ} {a : ℝ} (ha : Q a) (hne : a ≠ 0) (hp : ¬P a)
    (hpq : ∀ b, P b → Q b) (h : Span L P (fun x => L.op f x - a * f x)) : Span L Q f := by
  obtain ⟨g,hg,he⟩ := h.solve hne hp
  have hs : Mode L a (fun x => f x + (-1)*g x) := by
    intro x
    rw [L.add,L.mul]
    linarith only [he x]
  have h' := (Span.eigen ha hs).add (hg.mono hpq)
  simpa only [neg_one_mul, add_assoc,neg_add_cancel,add_zero] using h'

variable [Fintype X] [Nonempty X]

def Symmetric (L : Lap X) : Prop :=
  ∀ f g, (𝔼 x, f x * L.op g x) = 𝔼 x, L.op f x * g x

theorem Mode.zero_mean (hs : Symmetric L) {a : ℝ} {f : X → ℝ} (hm : Mode L a f)
    (ha : 0 < a) : (𝔼 x, f x) = 0 := by
  have h := hs (fun _ => 1) f
  simp only [one_mul,L.const,zero_mul,hm _,← mul_expect,Fintype.expect_const] at h
  exact (mul_eq_zero.mp h).resolve_left ha.ne'

/-- The images in the second component are square roots of the shifted Laplacian. -/
inductive ImageGap (L : Lap X) (c : ℝ) : (X → ℝ) → (X → ℝ) → Prop where
  | const (d : ℝ) : ImageGap L c (fun _ => d) (fun _ => 0)
  | eigen {a f} (ha : c ≤ a) (hf : Mode L a f) :
      ImageGap L c f (fun x => Real.sqrt (a-c) * f x)
  | add {f g u v} (hf : ImageGap L c f u) (hg : ImageGap L c g v) :
      ImageGap L c (fun x => f x + g x) (fun x => u x + v x)

variable {c : ℝ}
omit [Fintype X] [Nonempty X] in
theorem Span.image {f : X → ℝ} (h : Span L (fun a => c ≤ a) f) :
    ∃ u, ImageGap L c f u := by
  induction h with
  | zero => exact ⟨_,.const 0⟩
  | const c => exact ⟨_,.const c⟩
  | eigen ha hf => exact ⟨_,.eigen ha hf⟩
  | add _ _ ih il =>
    obtain ⟨_,hu⟩ := ih
    obtain ⟨_,hv⟩ := il
    exact ⟨_,hu.add hv⟩

def bil (L : Lap X) (c : ℝ) (f g : X → ℝ) :=
  (𝔼 x, f x * L.op g x) - c * ((𝔼 x, f x * g x) - (𝔼 x, f x) * (𝔼 x, g x))

omit [Nonempty X] in
theorem bil_add (L : Lap X) (c : ℝ) (f g h : X → ℝ) :
    bil L c (fun x => f x + g x) h = bil L c f h + bil L c g h := by
  simp only [bil, add_mul, expect_add_distrib]
  ring

omit [Nonempty X] in
theorem bil_sym (hs : Symmetric L) (c : ℝ) (f g : X → ℝ) : bil L c f g = bil L c g f := by
  unfold bil
  rw [hs f g]
  simp only [mul_comm]

theorem ImageGap.cross (hs : Symmetric L) (hc : 0 < c) {f g u v : X → ℝ}
    (hf : ImageGap L c f u) (hg : ImageGap L c g v) :
    bil L c f g = 𝔼 x, u x * v x := by
  induction hf with
  | const d =>
    rw [bil_sym hs]
    simp [bil, L.const, ← expect_mul]
  | add _ _ ih il =>
    simp only [bil_add, ih, il, add_mul, expect_add_distrib]
  | @eigen a f ha hf =>
    induction hg with
    | const d => simp [bil,L.const, ← expect_mul]
    | add _ _ ih il =>
      rw [bil_sym hs, bil_add, bil_sym hs _ _ f, bil_sym hs _ _ f, ih, il]
      simp only [mul_add, expect_add_distrib]
    | @eigen b g hb hg =>
      have hf₀ := hf.zero_mean hs (hc.trans_le ha)
      have hz := hs f g
      simp only [hf _, hg _, mul_left_comm (f _) b, mul_assoc, ← mul_expect] at hz
      have eq (x) : Real.sqrt (a-c) * f x * (Real.sqrt (b-c)*g x) =
          Real.sqrt (a-c)*Real.sqrt (b-c) * (f x*g x) := by ring
      simp only [bil,hg _,hf₀,zero_mul,sub_zero, mul_left_comm (f _) b,eq,← mul_expect]
      rcases eq_or_ne a b with rfl | hn
      · rw [← sq,Real.sq_sqrt (sub_nonneg.mpr ha)]
        ring
      · have hz' : (𝔼 x, f x * g x) = 0 := by
          apply (mul_eq_zero.mp (show (a-b)*(𝔼 x, f x * g x) = 0 by
            rw [sub_mul]; linarith only [hz])).resolve_left (sub_ne_zero.mpr hn)
        rw [hz']
        ring

theorem gap (hs : Symmetric L) (hc : 0 < c) (f : X → ℝ) (hf : Span L (fun a => c ≤ a) f) :
    c * ((𝔼 x, (f x)^2) - (𝔼 x, f x)^2) ≤ 𝔼 x, f x * L.op f x := by
  obtain ⟨u,hu⟩ := hf.image
  have h := hu.cross hs hc hu
  have h0 : 0 ≤ bil L c f f := by
    rw [h]; exact expect_nonneg fun x _ => mul_self_nonneg (u x)
  simpa only [sq] using (sub_nonneg.mp h0)

end Fourier.Balance
