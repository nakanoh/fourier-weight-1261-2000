module
public import Fourier.Phase3.Item
public import Fourier.Phase3.Cap
public import Fourier.Phase3.Lookup
public import Fourier.Phase3.Window
public import Fourier.Phase3.Radial
public import Fourier.Phase3.Sharp

/-! All arithmetic in this evaluator is over natural numbers. A nonzero
hint gives a squared distance in units of 10^(-10), two prefix windows,
a window for the squared length, and optional Cauchy trial scales. -/
@[expose] public section
namespace Fourier.Batch
open Cert

def span (p : ℕ → Bool) (l : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => p (l+i) && span p l i

def testLabel (b : Box) (n j R hints h k : ℕ) : Bool :=
  let u := (j*j+25*(4*h+k))*10000000000
  let c := Lookup.cap h k
  let t := (hints >>> (20*(13*h+k/2))) % 1048576
  (decide (0 < c) && decide (10*j*c+25*R ≤ u)) ||
    decide (10*j*Cap.upper b n h k t+25*R ≤ u)

def sweep (b : Box) (n j R hints hl hu ll lu dl du : ℕ) : Bool :=
  let left := max hl ((dl-lu+2)/3)
  let right := min hu (min (du/4) ((du-ll)/3))
  span (fun h =>
    let lo := (max (ll-h) (dl-4*h)+1)/2
    let hi := (min (lu-h) (du-4*h))/2
    span (fun k => testLabel b n j R hints h (2*k)) lo (hi+1-lo))
    left (right+1-left)

def gauss (R : ℕ) : ℕ :=
  Fixed.upper (Sharp.piNum^2 * R) (2 * Sharp.piDen^2 * 10000000000) 25 / 100000000 + 1

def near (b : Box) (n j R hints hl hu ll lu dl du : ℕ) : Bool :=
  decide (j ≤ 60) && decide (j*b.hi 0 < 12500000) &&
    decide (25*R ≤ (60-j)^2*10000000000) &&
    Window.check b j hl hu ll lu && Radial.check j R dl du &&
    sweep b n j R hints hl hu ll lu dl du

def test (b : Box) (n j d w : ℕ) : Bool :=
  bif Nat.ble d 0 then true else
  bif Nat.ble w 0 then Nat.ble (d + Sharp.bound b n j) 100000000 else
  let R := w % 68719476736
  let a := w >>> 36
  Nat.ble (d + gauss R) 100000000 &&
    near b n j R (a >>> 48) (a%256) ((a>>>8)%256) ((a>>>16)%256)
      ((a>>>24)%256) ((a>>>32)%256) ((a>>>40)%256)

def run (b : Box) (n : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | j, v, w :: ws => test b n j (v%base) w && run b n (j+1) (v/base) ws

def verify (p : Item) (ws : List ℕ) : Bool :=
  decide (p.n ≤ 8) && (ws.length == (coeffs p.row).length) && run p.box p.n 1 p.v ws

def batch : List Item → List (List ℕ) → Bool
  | [], [] => true
  | p :: ps, w :: ws => verify p w && batch ps ws
  | _, _ => false

end Fourier.Batch
