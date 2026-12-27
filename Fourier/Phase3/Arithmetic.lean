module
public import Fourier.Phase3.Data
public import Fourier.Phase2.Weights

@[expose] public section
namespace Fourier.Cert

/-- One base-100000001 digit represents a lower estimate of 1 minus a cosine product,
scaled by 100000000. The first harmonic occupies the least significant digit. -/
def base : Nat := 100000001

def dot : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, v => c * (v % base) + dot cs (v / base)

def coeffs (n : Nat) := Fourier.Poly.weights[n]?.getD []

/-- 0.794041 exceeds the desired square root. Allow another 0.0000006 for the minorant. -/
def enough (n v : Nat) : Bool :=
  decide (n < 7) && decide (79404160000000000 ≤ dot (coeffs n) v)

theorem threshold_square : 1261 * 1000000^2 < 2000 * 794041^2 := by decide +kernel

inductive Table where
  | skip
  | useRow (n v : Nat)
  | branch (l r : Table)

/-- Check that the arithmetic witnesses have precisely the same branching as the input.
This checks only the weighted sums, not the proposed bounds on cosine products. -/
def check : Tree → Table → Box → Bool
  | .leaf, .skip, b => !(reason b == 0)
  | .leaf, .useRow n v, b => (reason b == 0) && enough n v
  | .fork c t l r, .branch p q, b =>
    check l p (b.left c t) && check r q (b.right c t)
  | _, _, _ => false

def Each (P : Box → Nat → Nat → Prop) : Tree → Table → Box → Prop
  | .leaf, .skip, _ => True
  | .leaf, .useRow n v, b => P b n v
  | .fork c t l r, .branch p q, b =>
    Each P l p (b.left c t) ∧ Each P r q (b.right c t)
  | _, _, _ => False

theorem check_sound {P : Box → Nat → Nat → Prop} {Q : Box → Prop}
    (step : ∀ b n v, P b n v → enough n v = true → Q b)
    (t : Tree) (tab : Table) (b : Box) (hc : check t tab b = true)
    (hp : Each P t tab b) : AllOpen Q t b := by
  induction t generalizing tab b with
  | leaf =>
    cases tab with
    | skip =>
      intro h
      simp [check, h] at hc
    | useRow n v =>
      intro _
      exact step b n v hp (Bool.and_eq_true_iff.mp hc).2
    | branch => simp [check] at hc
  | fork c t l r il ir =>
    cases tab with
    | skip => simp [check] at hc
    | useRow => simp [check] at hc
    | branch p q =>
      rw [Each] at hp
      rw [check, Bool.and_eq_true_iff] at hc
      exact ⟨il p _ hc.1 hp.1, ir q _ hc.2 hp.2⟩
end Fourier.Cert
