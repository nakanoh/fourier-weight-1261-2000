module
public import Fourier.Phase1.BalanceMonomial

/-! Every simultaneous sign-even function lies in the constant and high modes.
One coordinate is redundant on a slice, so degrees stop at k-1. -/
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset Books.AnalysisOfBooleanFunctions
namespace Fourier.Balance
variable {k : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι]

def rate (k : ℕ) : ℝ := 4 * ((k:ℝ)-1)

theorem rate_pos (hk : 2 ≤ k) : 0 < rate k := by
  unfold rate
  linarith only [show (2:ℝ) ≤ k by exact_mod_cast hk]

theorem freq_ge (hk : 2 ≤ k) {m r : ℕ} (hm : m < k)
    (h0 : 0 < m+r) (he : (m+r)%2 = 0) : rate k ≤ freq k m r := by
  have hkr : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hmr : (m:ℝ)+1 ≤ k := by exact_mod_cast (show m+1 ≤ k by omega)
  unfold rate freq
  by_cases h : r = 0
  · subst r
    have hm2 : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    push_cast
    linarith only [mul_nonneg (sub_nonneg.mpr hm2) (sub_nonneg.mpr hmr)]
  by_cases e : m = 0
  · subst m
    have hr2 : (2:ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
    push_cast
    linarith only [mul_nonneg (sub_nonneg.mpr hr2) (show (0:ℝ) ≤ k-1 by linarith)]
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  linarith only [mul_nonneg (sub_nonneg.mpr hm1) (show (0:ℝ) ≤ k-m by linarith),
    mul_nonneg (sub_nonneg.mpr hr1) (show (0:ℝ) ≤ k-1 by linarith)]

theorem freq_ne (he : k%2 = 0) {m n r : ℕ} (hn : n < m)
    (hm : (m+r)%2=0) (hp : (n+r)%2=0) : freq k m r ≠ freq k n r := by
  intro e
  unfold freq at e
  have hz : ((m:ℝ)-n)*(m+n-(k+1)) = 0 := by linarith only [e]
  have hmne : (n:ℝ) < m := by exact_mod_cast hn
  have hu := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hmne.ne'))
  have hh : m+n=k+1 := by exact_mod_cast hu
  omega

def allowed (k r d : ℕ) (a : ℝ) : Prop :=
  rate k ≤ a ∧ ∃ n, n < d ∧ (n+r)%2 = 0 ∧ a = freq k n r

theorem mon_modes (hk : 2 ≤ k) (he : k%2=0) (s : Finset (Fin k)) (t : Finset ι)
    (hs : s.card < k) (hp : (s.card+t.card)%2=0) :
    Span (lap k ι) (allowed k t.card (s.card+1)) (mon s t) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h0 : s.card + t.card = 0
    · obtain ⟨hs0,ht0⟩ := Nat.add_eq_zero_iff.mp h0
      rw [card_eq_zero.mp hs0, card_eq_zero.mp ht0]
      rw [show mon (∅ : Finset (Fin k)) (∅ : Finset ι) = fun _ => 1 from
        funext (fun _ => by simp [mon,word])]
      exact .const _
    have hf := freq_ge hk hs (Nat.pos_of_ne_zero h0) hp
    refine Span.extend (P := allowed k t.card s.card)
      (a := freq k s.card t.card) ⟨hf,s.card,by omega,hp,rfl⟩
      ((rate_pos hk).trans_le hf).ne' ?_ ?_ ?_
    · rintro ⟨_,n,hn,hpr,e⟩
      exact freq_ne he hn hp hpr e
    · rintro a ⟨h,n,hn,hpr,e⟩
      exact ⟨h,n,by omega,hpr,e⟩
    · simp only [triangular]
      apply Span.mul
      apply Span.sum
      intro i hi
      apply Span.sum
      intro j hj
      have hj' := card_pos.mpr ⟨j,hj⟩
      have hc := card_erase_of_mem hi
      have hc' := card_erase_of_mem hj
      have hsub := (erase_ssubset hj).trans (erase_ssubset hi)
      apply (ih _ hsub (by omega) (by omega)).mono
      rintro a ⟨h,n,hn,hpr,e⟩
      exact ⟨h,n,by omega,hpr,e⟩

def negAll (p : State k ι) : State k ι :=
  (⟨p.1.val + 1, by
    have h := p.1.property
    unfold Blocks.signedSum at h ⊢
    simp only [Pi.add_apply,Pi.one_apply,bit_add,bit_one,mul_neg,mul_one,sum_neg_distrib,h,neg_zero]⟩,
    p.2 + 1)

theorem word_neg {α : Type} (s : Finset α) (x : Cube α) :
    word s (x + 1) = word s x * (-1)^s.card := by
  simp only [word,Pi.add_apply,Pi.one_apply,bit_add,bit_one,prod_mul_distrib,prod_const]

omit [DecidableEq ι] [Fintype ι] in
theorem mon_neg (s : Finset (Fin k)) (t : Finset ι) (p : State k ι) :
    mon s t (negAll p) = mon s t p * (-1)^(s.card+t.card) := by
  simp only [mon,negAll,word_neg,pow_add]
  ring

theorem even_mon (hk : 2 ≤ k) (he : k%2=0) (s : Finset (Fin k)) (t : Finset ι)
    (hs : s.card < k) :
    Span (lap k ι) (fun a => rate k ≤ a) (fun p => mon s t p + mon s t (negAll p)) := by
  by_cases hp : (s.card + t.card)%2=0
  · have h := (mon_modes hk he s t hs hp).mono (Q := fun a => rate k ≤ a)
      (fun a ha => ha.1)
    simp only [mon_neg,← mul_one_add]
    simpa only [mul_comm] using h.mul (1+(-1)^(s.card+t.card))
  have ho : Odd (s.card + t.card) := ⟨(s.card+t.card)/2,by omega⟩
  simp only [mon_neg,ho.neg_one_pow,mul_neg,mul_one,add_neg_cancel]
  exact .zero

end Fourier.Balance
