from pathlib import Path
from math import factorial
import json
W=json.load(open('data/fourier_certificate.json'))['weights']
def packed(j):return sum((cs[j] if j<len(cs) else 0)*10**(21*k) for k,cs in enumerate(W))
s='''module
public import Fourier.Phase2.Weights
@[expose] public section
namespace Fourier.Grid
open Fourier.Poly

def radix : Nat := 10^21
def scale : Nat := 10000000000
def denom : Nat := 16000*100000000000
def column (j : Nat) : List (List Nat) → Nat
  | [] => 0
  | cs :: rest => cs[j]?.getD 0 + radix * column j rest

def packed : List Nat := [
  '''+',\n  '.join(str(packed(j)) for j in range(60))+''']

theorem packed_correct : packed = (List.range 60).map (fun j => column j weights) := by
  decide +kernel

'''
for n in [12,18]:
 c=[str(factorial(n)//factorial(k))+' * denom^'+str(n-k)+' * p^'+str(k) for k in range(0,n+1,2)]
 positive,negative=(c[::2],c[1::2]) if n==12 else (c[1::2],c[2::2])
 if n==12: positive=[c[0]]+positive
 s+='def loss'+str(n)+' (p : Nat) : Nat :=\n  (('+ ' +\n    '.join(positive)+') -\n    ('+' +\n    '.join(negative)+')) * scale / ('+str(factorial(n))+' * denom^'+str(n)+') + 1\n\n'
s+='''
def loss (m : Nat) : Nat :=
  let r := m % 32000
  let t := min r (32000 - r)
  if t ≤ 8000 then loss18 (t * 314159265360)
  else loss12 ((16000 - t) * 314159265358)

def total (m : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, j => c * loss (m*j) + total m cs (j+1)

def test (bound v : Nat) : Nat → Bool
  | 0 => true
  | k+1 => decide (v % radix ≤ bound) && test bound (v/radix) k

def endpoint (m : Nat) : Bool :=
  test ((m*312500 + 100) * scale) (total m packed 1) 7

def checkRange (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => endpoint (start+n) && checkRange start n

end Fourier.Grid
'''
Path('Fourier/Phase2/Grid.lean').write_text(s)
