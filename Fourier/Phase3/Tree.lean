module
@[expose] public section
namespace Fourier.Cert

/-- Axis code zero opens the next coordinate. Positive codes refer to explicit coordinates. -/
inductive Tree where
  | leaf
  | fork (code cut : Nat) (left right : Tree)

structure Box where
  depth : Nat
  lo : Nat → Nat
  hi : Nat → Nat

def root : Box := ⟨0, fun _ => 0, fun _ => 800000⟩
def Box.axis (b : Box) (c : Nat) := if c = 0 then b.depth else c-1
def Box.left (b : Box) (c t : Nat) : Box :=
  ⟨b.depth, b.lo, fun j => if b.axis c ≤ j then min (b.hi j) t else b.hi j⟩
def Box.right (b : Box) (c t : Nat) : Box :=
  ⟨if c = 0 then b.depth+1 else b.depth,
   fun j => if j ≤ b.axis c ∧ (c ≠ 0 ∨ j = b.depth) then max (b.lo j) t else b.lo j, b.hi⟩

def sqSum (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sqSum x n + x n * x n

def consistent (b : Box) : Nat → Bool
  | 0 => true
  | n+1 => decide (b.lo n ≤ b.hi n) && consistent b n

def Box.p (b : Box) := b.lo 0 + b.lo 1
def Box.u (b : Box) := b.p + b.lo 2 + b.lo 3

/-- 0 denotes a remaining leaf. 1,2,3,4 are prefix, energy and interval tests. -/
def reason (b : Box) : Nat :=
  if 1182000 ≤ b.p then 1
  else if 1842000 ≤ b.u then 2
  else if 1000000000000 < sqSum b.lo 8 then 3
  else if consistent b 8 then 0 else 4

def Fits (x : Nat → Nat) (b : Box) := ∀ i, b.lo i ≤ x i ∧ x i ≤ b.hi i

structure Allowed (x : Nat → Nat) : Prop where
  desc : ∀ i j, i ≤ j → x j ≤ x i
  cap : x 0 ≤ 800000
  pair : x 0 + x 1 < 1182000
  quad : x 0 + x 1 + x 2 + x 3 < 1842000
  energy : sqSum x 8 ≤ 1000000000000

theorem sqSum_mono {x y : Nat → Nat} (h : ∀ i, x i ≤ y i) (n : Nat) :
    sqSum x n ≤ sqSum y n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (Nat.mul_le_mul (h n) (h n))

theorem fits_active {x : Nat → Nat} {b : Box} (hx : Allowed x) (h : Fits x b) :
    reason b = 0 := by
  have hp : b.p < 1182000 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (h 0).1 (h 1).1) hx.pair
  have hu : b.u < 1842000 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (h 0).1 (h 1).1) (h 2).1) (h 3).1) hx.quad
  have he := Nat.le_trans (sqSum_mono (fun i => (h i).1) 8) hx.energy
  have hc (n : Nat) : consistent b n = true := by
    induction n with
    | zero => rfl
    | succ n ih => simp [consistent, ih, Nat.le_trans (h n).1 (h n).2]
  simp [reason, Nat.not_le.mpr hp, Nat.not_le.mpr hu, Nat.not_lt.mpr he, hc]

def AllOpen (P : Box → Prop) : Tree → Box → Prop
  | .leaf, b => reason b = 0 → P b
  | .fork c t l r, b => AllOpen P l (b.left c t) ∧ AllOpen P r (b.right c t)

/-- A theorem for each surviving box suffices. Equality takes the left branch. -/
theorem tree_sound {x : Nat → Nat} (hx : Allowed x) {Q : Prop} (tr : Tree) (b : Box)
    (h : Fits x b) (ha : AllOpen (fun a => Fits x a → Q) tr b) : Q := by
  induction tr generalizing b with
  | leaf => exact ha (fits_active hx h) h
  | fork c t l r il ir =>
    rw [AllOpen] at ha
    by_cases e : x (b.axis c) ≤ t
    · refine il (b.left c t) (fun j => ⟨(h j).1, ?_⟩) ha.1
      simp only [Box.left]
      split
      · rename_i hj
        exact Nat.le_min.mpr ⟨(h j).2, Nat.le_trans (hx.desc _ _ hj) e⟩
      · exact (h j).2
    · refine ir (b.right c t) (fun j => ⟨?_, (h j).2⟩) ha.2
      simp only [Box.right]
      split
      · rename_i hj
        exact Nat.max_le.mpr ⟨(h j).1, Nat.le_trans (Nat.le_of_not_ge e) (hx.desc _ _ hj.1)⟩
      · exact (h j).1

def leaves : Tree → Nat
  | .leaf => 1
  | .fork _ _ l r => leaves l + leaves r

def nodes : Tree → Nat
  | .leaf => 1
  | .fork _ _ l r => nodes l + nodes r + 1

def wellFormed : Tree → Nat → Bool
  | .leaf, n => decide (n ≤ 8)
  | .fork c t l r, n =>
    decide (c ≤ n) && decide (0 < t) && decide (t < 800000) &&
    wellFormed l n && wellFormed r (if c = 0 then n+1 else n)

/-- Histogram in base 10000, least significant digit first. -/
def tally : Tree → Box → Nat
  | .leaf, b => 10000 ^ reason b
  | .fork c t l r, b => tally l (b.left c t) + tally r (b.right c t)

end Fourier.Cert
