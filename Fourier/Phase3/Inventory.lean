module
public import Fourier.Phase3.Witnesses
public import Fourier.Phase3.BoxBound

/-! Counts of selected rows and number of real inequalities before applying
the box-only comparison. These counts do not assert product bounds. -/
@[expose] public section
namespace Fourier.Cert
def countRow (k : Nat) : Table → Nat
  | .skip => 0
  | .useRow n _ => if k = n then 1 else 0
  | .branch l r => countRow k l + countRow k r

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000

theorem histogram : (List.range 7).map (fun k => countRow k witnesses) =
    [1189,1641,675,343,64,11,5] := by decide +kernel

theorem frequency_count :
    ((List.range 7).map (fun k => countRow k witnesses * (coeffs k).length)).sum =
      119624 := by decide +kernel

def unverified {m : ℕ} (a : Fin m → ℝ) (b : Box) (n v : ℕ) : Prop :=
  InBox a b → BoxBound.Remaining a b (min 8 b.depth) (coeffs n) 1 v

theorem checked_products {m : ℕ} (a : Fin m → ℝ) (hm : 144 ≤ m)
    (hn : ∑ i, a i ^ 2 = 1) (ha : ∀ i, 0 ≤ a i) (hs : Antitone a)
    (b : Box) (n v : ℕ) (h : unverified a b n v) (hb : InBox a b) :
    Poly.ValidDigits a (coeffs n) 1 v :=
  BoxBound.mixed_valid a hn ha hs b hb (min 8 b.depth) (by omega) _ _ _ (h hb)
end Fourier.Cert
