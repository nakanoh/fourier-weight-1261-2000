module
public import Fourier.Phase3.Arithmetic

/-! A leaf and its intervals in 20-bit little-endian fields. -/
@[expose] public section
namespace Fourier.Batch
open Fourier.Cert

structure Item where
  lo : Nat
  hi : Nat
  n : Nat
  row : Nat
  v : Nat
  deriving BEq, ReflBEq, LawfulBEq

def Item.box (p : Item) : Cert.Box :=
  ⟨p.n, fun i => if i < p.n then (p.lo >>> (20*i)) % 1048576 else 0,
    fun i => (p.hi >>> (20 * min i p.n)) % 1048576⟩

end Fourier.Batch
