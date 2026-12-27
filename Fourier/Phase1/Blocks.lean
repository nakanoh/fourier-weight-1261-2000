module
public import Init.Data.Rat
/-! Exact arithmetic for the four types of block thresholds. The analytic estimates
that supply the tie bounds are separate obligations. -/
@[expose] public section
namespace Fourier.Blocks

structure Row where
  h : Nat
  k : Nat
  c : Nat
  e : Int

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

def binom (n i : Nat) : Nat :=
  if i ≤ n then fac n / (fac i * fac (n-i)) else 0

/-- Sum from 0 through n-1. -/
def series (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => series f n + f n

/-- Number of sign strings with 2X+Y+t=0, for X,Y the h- and k-block sums.
Used only when t+k is even. -/
def hits (h k t : Nat) : Nat :=
  series (fun i =>
    if 4*i + t ≤ k+2*h then
      binom h i * binom k ((k+2*h-(4*i+t))/2)
    else 0) (h+1)

def mass (h k : Nat) : Rat := (hits h k 0 : Rat) / 2^(h+k)

def moment (h k : Nat) : Rat :=
  (series (fun i =>
    if 4*i ≤ k+2*h then
      ((2*i-h)+(h-2*i)) * binom h i * binom k ((k+2*h-4*i)/2)
    else 0) (h+1) : Rat) / 2^(h+k)

/-- Candidate heavy and light correlations for the sign function taking 0 at ties. -/
def heavy (h k : Nat) : Rat :=
  if h = 0 then 0 else ((hits (h-1) k 0 + hits (h-1) k 2 : Nat) : Rat) / 2^(h+k-1)

def light (h k : Nat) : Rat := (hits h (k-1) 1 : Rat) / 2^(h+k-1)

def Row.d (r : Row) : Rat := 4*r.h + r.k
def Row.C (r : Row) : Rat := (r.c : Rat) / 1000000
def Row.F (r : Row) : Rat := 2*r.h*heavy r.h r.k + r.k*light r.h r.k

def Row.biasSq (r : Row) : Rat :=
  (r.h : Rat)*r.k*(heavy r.h r.k - 2*light r.h r.k)^2 / r.d

def Row.radiusSq (r : Row) : Rat :=
  let x := (moment r.h r.k)^2 * r.d / (2*r.h*r.k : Rat)
  if r.e = -1 then x * (r.k - 2 : Rat) / r.k else x

def Row.ellSq (r : Row) : Rat :=
  if r.e = -1 then
    let k : Rat := r.k
    let q : Rat := (Nat.sqrt ((r.k - 4)*1000000) : Rat) / 1000
    mass r.h r.k ^ 2 * (k-2) * (k-4 + 4/k^2 + 4*q/k) / (2 * (k-1)^2)
  else (r.e : Rat) / 10000000000

def balancedSq (k p : Rat) : Rat := p^2 * k*(k-2) / (2*(k-1)^2)

def Row.gap (r : Row) : Rat :=
  moment r.h r.k * r.d - (r.h : Rat) * r.k * Rat.abs (heavy r.h r.k - 2*light r.h r.k)

def Row.scoreSq (r : Row) : Rat :=
  if r.h = 0 then balancedSq r.k (mass 0 r.k)
  else if r.e = 0 then 0
  else if r.e = -2 then
    min (balancedSq r.k (mass 0 r.k / 2)) (r.gap^2 / (r.h*r.k*r.d : Rat))
  else
    r.ellSq * (1 - r.biasSq / (r.radiusSq - r.ellSq))

def Row.ellCheck (r : Row) : Bool :=
  let p := mass r.h r.k
  let m := moment r.h r.k
  let u := (r.h : Rat) * p - m
  let v := (r.k : Rat) * p - 2*m
  decide (0 < r.ellSq ∧ r.ellSq + r.biasSq < r.radiusSq) &&
  (if r.e = -1 then decide (r.h = 1 ∧ 6 ≤ r.k)
   else decide (0 < r.e ∧ 4*r.ellSq ≤ p^2 ∧
     (r.h = 1 ∨ (0 ≤ u ∧ 4*r.ellSq*(r.h - 1 : Rat)^2 ≤ u^2)) ∧
     0 ≤ v ∧ 4*r.ellSq*(r.k - 1 : Rat)^2 ≤ v^2))

def Row.branch (r : Row) : Bool :=
  if r.h = 0 then decide (r.e = 0 ∧ 6 ≤ r.k)
  else if r.e = 0 then decide (r.k = 2)
  else if r.e = -2 then decide (r.h = 2 ∧ 4 ≤ r.k ∧ r.k ≤ 24 ∧ 0 ≤ r.gap)
  else r.ellCheck

def Row.main (r : Row) : Rat := r.C * r.F / r.d
def Row.restSq (r : Row) : Rat := (1 - r.C^2 / r.d) * r.scoreSq

def meets (a b : Rat) : Bool :=
  decide (0 ≤ a ∧ 0 ≤ b ∧
    ((1261 : Rat)/2000 ≤ a^2 + b ∨ ((1261 : Rat)/2000 - a^2 - b)^2 ≤ 4*a^2*b))

def Row.check (r : Row) : Bool :=
  decide (2 ≤ r.k ∧ r.k % 2 = 0 ∧ 0 < r.C ∧ r.C^2 < r.d) &&
    r.branch && meets r.main r.restSq

end Fourier.Blocks
