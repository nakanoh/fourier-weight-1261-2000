from pathlib import Path
def combine(vals):
    if len(vals)==1:return vals[0]
    i=len(vals)//2
    return '(join_valid\n      '+combine(vals[:i])+'\n      '+combine(vals[i:])+')'
text="""module
public import Fourier.Phase3.Chunks
public import Fourier.Phase3.Cases
public import Fourier.Phase3.Sound
public import Fourier.Reduction

/-! Every item is tied to the original leaf and to the selected product witnesses. -/
@[expose] public section
namespace Fourier.Batch
open Cert

set_option maxRecDepth 8192
set_option maxHeartbeats 500000000

theorem gathered : gather certificate witnesses root = items := by
  have h : (gather certificate witnesses root == items) = true := by decide +kernel
  exact eq_of_beq h

def ItemsValid {m : ℕ} (a : Fin m → ℝ) (ps : List Item) : Prop :=
  ∀ p ∈ ps, InBox a p.box → Poly.ValidDigits a (coeffs p.row) 1 p.v

theorem join_valid {m : ℕ} {a : Fin m → ℝ} {ps qs : List Item}
    (l : ItemsValid a ps) (r : ItemsValid a qs) : ItemsValid a (ps ++ qs) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (l p) (r p)

theorem every_item {m : ℕ} (a : Fin m → ℝ) (s : Ready a) : ItemsValid a items :=
  """+combine([f'(batch_sound a s inputs{i:03d} hints{i:03d} verified{i:03d})' for i in range(88)])+"""

end Fourier.Batch

namespace Fourier
open Batch Cert

theorem product_control : ProductControl := by
  intro m a hm hn ha hs hc _ hp hu hrow
  have s : Ready a := ⟨hm,hn,ha,hs,hc,hp,hu,hrow⟩
  apply gather_sound a hm ha hs certificate witnesses root valid_splits arithmetic_ok
    (fun _ => le_rfl) (fun _ => Nat.zero_le _)
  rw [gathered]
  exact every_item a s

end Fourier
"""
Path("Fourier/Phase3/Complete.lean").write_text(text)
