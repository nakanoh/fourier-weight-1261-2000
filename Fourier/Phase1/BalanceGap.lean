module
public import Fourier.Phase1.BalanceModes

/-! Expansion on the slice by indicator kernels followed by sign symmetrization. -/
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions
namespace Fourier.Balance
variable {k : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι]

def kernel {α : Type} (s : Finset α) (x y : Cube α) : ℝ :=
  ∏ i ∈ s, (1 + bit (x i)*bit (y i))

theorem kernel_sum {α : Type} (s : Finset α) (x y : Cube α) :
    kernel s x y = ∑ t ∈ s.powerset, word t x * word t y := by
  unfold kernel word
  rw [prod_one_add]
  simp only [prod_mul_distrib]

theorem kernel_self {α : Type} (s : Finset α) (x : Cube α) :
    kernel s x x = 2^s.card := by
  simp only [kernel, bit_mul,one_add_one_eq_two,prod_const]

theorem bit_pair {x y : ZMod 2} (h : x ≠ y) : 1 + bit x * bit y = 0 := by
  have z : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases z x with rfl|rfl <;> rcases z y with rfl|rfl <;> first | contradiction | norm_num

theorem kernel_ne {α : Type} (s : Finset α) (x y : Cube α)
    (h : ¬∀ i ∈ s, x i = y i) : kernel s x y = 0 := by
  push Not at h
  obtain ⟨i, hi, he⟩ := h
  exact prod_eq_zero hi (bit_pair he)

theorem unique_slice (j : Fin k) (x y : Slice k)
    (h : ∀ i ∈ univ.erase j, x.val i = y.val i) : x = y := by
  have hz : (∑ i ∈ univ.erase j, bit (x.val i)) = ∑ i ∈ univ.erase j, bit (y.val i) :=
    sum_congr rfl fun i hi => congrArg bit (h i hi)
  have h₁ := x.property
  have h₂ := y.property
  unfold Blocks.signedSum at h₁ h₂
  rw [← sum_erase_add _ _ (mem_univ j),hz] at h₁
  rw [← sum_erase_add _ _ (mem_univ j)] at h₂
  apply Subtype.ext
  funext i
  by_cases hij : i = j
  · subst i
    by_contra e
    have he : bit (x.val j) = bit (y.val j) := by linarith only [h₁,h₂]
    have hp := bit_pair e
    rw [he, bit_mul] at hp
    norm_num at hp
  exact h i (mem_erase.mpr ⟨hij,mem_univ _⟩)

def bump (j : Fin k) (x y : State k ι) : ℝ :=
  kernel (univ.erase j) x.1.val y.1.val * kernel univ x.2 y.2

omit [DecidableEq ι] in
theorem bump_sum (j : Fin k) (x y : State k ι) :
    bump j x y = ∑ s ∈ (univ.erase j).powerset, ∑ t ∈ (univ : Finset ι).powerset,
      mon s t x * mon s t y := by
  unfold bump
  rw [kernel_sum,kernel_sum,sum_mul]
  apply sum_congr rfl
  intro s _
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  unfold mon
  ring

omit [DecidableEq ι] in
theorem bump_ne (j : Fin k) (x y : State k ι) (h : x ≠ y) : bump j x y = 0 := by
  unfold bump
  by_cases e : x.1 = y.1
  · rw [kernel_ne univ x.2 y.2 (fun hu => h (Prod.ext e (funext fun i => hu i (mem_univ i)))),mul_zero]
  · rw [kernel_ne _ _ _ (fun hu => e (unique_slice j _ _ hu)),zero_mul]

theorem expand (j : Fin k) (f : State k ι → ℝ) (x : State k ι) :
    (∑ y, f y * bump j y x) = f x * (2^(univ.erase j).card * 2^Fintype.card ι) := by
  rw [sum_eq_single x]
  · rw [bump,kernel_self,kernel_self,card_univ]
  · intro b _ h
    rw [bump_ne j b x h,mul_zero]
  · simp

theorem even_bump (hk : 2 ≤ k) (he : k%2=0) (j : Fin k) (y : State k ι) :
    Span (lap k ι) (fun a => rate k ≤ a) (fun x => bump j y x + bump j y (negAll x)) := by
  simp only [bump_sum, ← sum_add_distrib, ← mul_add]
  apply Span.sum
  intro s hs
  apply Span.sum
  intro t _
  apply Span.mul
  apply even_mon hk he
  have h := card_le_card (mem_powerset.mp hs)
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
  omega

theorem even_span (hk : 2 ≤ k) (he : k%2=0) (f : State k ι → ℝ)
    (hf : ∀ x, f (negAll x) = f x) : Span (lap k ι) (fun a => rate k ≤ a) f := by
  let j : Fin k := ⟨0, by omega⟩
  have h := Span.sum univ (fun (y : State k ι) x => f y * (bump j y x + bump j y (negAll x)))
    (fun y _ => (even_bump hk he j y).mul (f y))
  simp only [mul_add,sum_add_distrib,expand,hf] at h
  let D : ℝ := 2^(univ.erase j).card * 2^Fintype.card ι
  have hd : 0 < D := by unfold D; positivity
  have e : (fun x => (2*D)⁻¹ * (f x * D + f x * D)) = f := by
    funext x
    field_simp
    ring
  rw [← e]
  exact h.mul _

theorem even_gap [Nonempty (Slice k)] (hk : 2 ≤ k) (he : k%2=0) (f : State k ι → ℝ)
    (hf : ∀ x, f (negAll x) = f x) :
    rate k * ((𝔼 p, (f p)^2) - (𝔼 p, f p)^2) ≤ 𝔼 p, f p * (lap k ι).op f p :=
  gap lap_sym (rate_pos hk) f (even_span hk he f hf)

end Fourier.Balance
