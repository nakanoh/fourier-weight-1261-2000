module
public import Fourier.Phase2.Rounding

/-!
# Bounds on the lengths of the two prefixes of a nearest integer vector

The cuts use millionths of a coefficient and a frequency j/5. A positive
product excludes half-integer ties. Thus closed tests at either threshold
suffice even when a box endpoint is exactly a half-integer after scaling.
-/
@[expose] public section
namespace Fourier.Window
open Fourier.Cert Fourier.Nearest

def check (b : Cert.Box) (j hl hu ll lu : ℕ) : Bool :=
  (hl == 0 || decide (7500000 ≤ j*b.lo (hl-1))) &&
  (decide (36 ≤ hu) || decide (j*b.hi hu ≤ 7500000)) &&
  (ll == 0 || decide (2500000 ≤ j*b.lo (ll-1))) &&
  (decide (144 ≤ lu) || decide (j*b.hi lu ≤ 2500000)) &&
  decide (hl ≤ 36 ∧ ll ≤ 144)

theorem sound {m : ℕ} (a : Fin m → ℝ) (hm : 144 ≤ m) (b : Cert.Box)
    (hb : InBox a b) (h k j hl hu ll lu : ℕ)
    (hlbl : Nearest.PositiveLabel a ((j:ℝ)/5) h k) (hd : 4*h+k ≤ 144)
    (hc : check b j hl hu ll lu = true) :
    hl ≤ h ∧ h ≤ hu ∧ ll ≤ h+k ∧ h+k ≤ lu := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,hc₁,hc₂⟩ := hc
  have lo (i : Fin m) : (j:ℝ)*b.lo i.val ≤ (j:ℝ)*(1000000*a i) :=
    mul_le_mul_of_nonneg_left (hb i).1 (by positivity)
  have hi (i : Fin m) : (j:ℝ)*(1000000*a i) ≤ (j:ℝ)*b.hi i.val :=
    mul_le_mul_of_nonneg_left (hb i).2 (by positivity)
  refine ⟨?_,?_,?_,?_⟩
  · rcases h₁ with hz|hg
    · omega
    by_contra! hh
    let i : Fin m := ⟨hl-1,by omega⟩
    have hw : (7500000:ℝ) ≤ j*(b.lo i.val:ℝ) := by exact_mod_cast hg
    have hx : (label h k i:ℝ) ≤ 1 := by
      exact_mod_cast (show label h k i ≤ 1 by
        unfold label i
        simp only [ite_eq_right (show ¬hl-1<h by omega)]
        split <;> omega)
    linarith only [hw,hx,(abs_lt.mp (hlbl.strict i)).2,lo i]
  · rcases h₂ with hz|hg
    · omega
    by_contra! hh
    let i : Fin m := ⟨hu,by omega⟩
    have hw : j*(b.hi i.val:ℝ) ≤ 7500000 := by exact_mod_cast hg
    have hx : (label h k i:ℝ) = 2 := by
      rw [label,ite_eq_left (show i.val < h from hh),Nat.cast_ofNat]
    linarith only [hw,hx,(abs_lt.mp (hlbl.strict i)).1,hi i]
  · rcases h₃ with hz|hg
    · omega
    by_contra! hh
    let i : Fin m := ⟨ll-1,by omega⟩
    have hw : (2500000:ℝ) ≤ j*(b.lo i.val:ℝ) := by exact_mod_cast hg
    have hx : (label h k i:ℝ) = 0 := by
      rw [label,ite_eq_right (show ¬i.val < h by change ¬ll-1<h; omega),
        ite_eq_right (show ¬i.val < h+k by change ¬ll-1<h+k; omega),Nat.cast_zero]
    linarith only [hw,hx,(abs_lt.mp (hlbl.strict i)).2,lo i]
  · rcases h₄ with hz|hg
    · omega
    by_contra! hh
    let i : Fin m := ⟨lu,by omega⟩
    have hw : j*(b.hi i.val:ℝ) ≤ 2500000 := by exact_mod_cast hg
    have hx : 1 ≤ (label h k i:ℝ) := by
      exact_mod_cast (show 1 ≤ label h k i by
        rw [label,ite_eq_left (show i.val < h+k from hh)]
        split <;> omega)
    linarith only [hw,hx,(abs_lt.mp (hlbl.strict i)).1,hi i]

end Fourier.Window
