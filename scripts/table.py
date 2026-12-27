from pathlib import Path
import math
B = 10**11*16000
D = B**18*math.factorial(18)
def val(i):
    r = min(i,16000-i)
    sg = 1 if i<=8000 else -1
    x = (314159265360 if sg==1 else 314159265358)*r
    v = D-sg*sum((-1)**j*x**(2*j)*(D//(B**(2*j)*math.factorial(2*j))) for j in range(10 if sg==1 else 7))
    return v*10**10//D+1
def code(i,j):
    if j==i+1:
        return hex(sum(val(i*1024+k)<<(36*k) for k in range(min(1024,16001-i*1024))))
    k=(i+j)//2
    return f'(if t < {k*1024} then\n {code(i,k)} else\n {code(k,j)})'
s="""module
public import Fourier.Phase2.Grid
@[expose] public section
namespace Fourier.Grid

def page (t : Nat) : Nat :=
 """+code(0,16)+"""

def readLoss (t : Nat) := (page t >>> (36*(t%1024))) % 68719476736

def fast (n : Nat) :=
  let r := n%32000
  readLoss (min r (32000-r))

def fastTotal (m : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, j => c * fast (m*j) + fastTotal m cs (j+1)

def fastEndpoint (m : Nat) : Bool :=
  test ((m*312500 + 100)*scale) (fastTotal m packed 1) 7

def checks (P : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | k+1 => P (start+k) && checks P start k

def correct (t : Nat) : Bool := readLoss t == loss t

theorem checks_spec (P : Nat → Bool) (a n : Nat) (h : checks P a n = true)
    (m : Nat) (ha : a ≤ m) (hb : m < a+n) : P m = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checks, Bool.and_eq_true_iff] at h
    by_cases e : m = a+n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

set_option maxHeartbeats 100000000
set_option maxRecDepth 4096
"""
Path('Fourier/Phase2/Table.lean').write_text(s+'\nend Fourier.Grid\n')
