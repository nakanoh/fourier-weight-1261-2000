module
public import Fourier.Phase3.Test

/-!
# Soundness of the finite nearest-label sweep

The ranges use h and half of k as loop indices. The prefix and radial
windows bound h from both sides. For each retained h, a second range
covers all even k satisfying the two windows.
-/
@[expose] public section
namespace Fourier.Batch
open Fourier.Blocks Fourier.Cert

structure Ready {m : ℕ} (a : Fin m → ℝ) : Prop where
  hm : 144 ≤ m
  hn : ∑ i, a i^2 = 1
  ha : ∀ i, 0 ≤ a i
  hs : Antitone a
  hc : ∀ i, a i < 4/5
  hp : Prefix a 2 < 1182/1000
  hu : Prefix a 4 < 1842/1000
  hrow : ∀ r ∈ rows, Prefix a r.h + Prefix a (r.h+r.k) < (r.C : ℝ)

theorem span_at {p : ℕ → Bool} {l n i : ℕ} (hc : span p l n = true)
    (hl : l ≤ i) (hu : i < l+n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [span,Bool.and_eq_true] at hc
    by_cases e : i = l+n
    · exact e.symm ▸ hc.1
    · exact ih hc.2 (by omega)

theorem span_interval {p : ℕ → Bool} {l r i : ℕ} (hc : span p l (r+1-l) = true)
    (hl : l ≤ i) (hu : i ≤ r) : p i = true :=
  span_at hc hl (by omega)

theorem test_inequality (j d R c : ℕ) (u : ℝ)
    (hs : 10000000000*u ≤ (c:ℝ)) (ht : 10*j*c+25*R ≤ (j*j+25*d)*10000000000) :
    (R:ℝ)/10000000000 ≤ ((j:ℝ)/5)^2 + d - 2*((j:ℝ)/5)*u := by
  have ht' : 10*(j:ℝ)*c+25*R ≤ ((j:ℝ)*j+25*d)*10000000000 := by exact_mod_cast ht
  linarith only [ht', mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) j)]

theorem testLabel_sound {m : ℕ} (a : Fin m → ℝ) (s : Ready a) (b : Box) (hb : InBox a b)
    (n j R hints h k : ℕ) (hm : n < m) (hd : 4*h+k ≤ 144) (he : k%2=0)
    (ht : testLabel b n j R hints h k = true) :
    (R:ℝ)/10000000000 ≤ ((j:ℝ)/5)^2 + ((4*h+k:ℕ):ℝ) -
      2*((j:ℝ)/5)*(Prefix a h + Prefix a (h+k)) := by
  simp only [testLabel,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases ht with ⟨hc,hu⟩|hu
  · exact test_inequality _ _ _ _ _ (Lookup.cap_sound a s.hc s.hp s.hu s.hrow h k
      hd he hc.ne') hu
  · have hf : h+k ≤ m := by have := s.hm; omega
    exact test_inequality _ _ _ _ _ (Cap.upper_sound a s.hn s.hs b hb n h k _ hm hf) hu

theorem sweep_sound {m : ℕ} (a : Fin m → ℝ) (s : Ready a) (b : Box) (hb : InBox a b)
    (n j R hints hl hu ll lu dl du h k : ℕ) (hm : n < m) (hd : 4*h+k ≤ 144)
    (he : k%2=0) (hw : hl ≤ h ∧ h ≤ hu ∧ ll ≤ h+k ∧ h+k ≤ lu)
    (hr : dl ≤ 4*h+k ∧ 4*h+k ≤ du) (ht : sweep b n j R hints hl hu ll lu dl du = true) :
    (R:ℝ)/10000000000 ≤ ((j:ℝ)/5)^2 + ((4*h+k:ℕ):ℝ) -
      2*((j:ℝ)/5)*(Prefix a h + Prefix a (h+k)) := by
  apply testLabel_sound a s b hb n j R hints h k hm hd he
  unfold sweep at ht
  have row := span_interval (i:=h) ht (by omega) (by omega)
  have col := span_interval (i:=k/2) row (by omega) (by omega)
  rw [show 2*(k/2)=k by omega] at col
  exact col

end Fourier.Batch
