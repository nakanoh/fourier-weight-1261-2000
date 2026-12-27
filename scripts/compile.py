"""Deterministic transcription. Run from the repository root, then rebuild."""
from pathlib import Path
import json
cert = json.loads(Path("data/fourier_certificate.json").read_bytes())
it = iter(cert["tree"])
chunks = []

def emit():
    item = next(it)
    if item is None:
        return ".leaf", 1
    i, t = item
    assert type(i) is int and type(t) is int and i >= -1 and t > 0
    l, nl = emit()
    r, nr = emit()
    s = f"(.fork {i+1} {t} {l} {r})"
    if nl + nr < 55:
        return s, nl + nr
    name = f"part{len(chunks)}"
    chunks.append(f"def {name} : Tree := {s}\n")
    return name, 1

s, _ = emit()
assert not list(it)
out = """module
public import Fourier.Phase3.Tree
@[expose] public section
namespace Fourier.Cert
set_option maxRecDepth 4096
set_option maxHeartbeats 20000000
"""
out += "".join(chunks) + f"def certificate : Tree := {s}\n"
out += """
theorem size_certificate : nodes certificate = 8369 := by decide +kernel
theorem leaf_count : leaves certificate = 4185 := by decide +kernel
theorem valid_splits : wellFormed certificate 0 = true := by decide +kernel

theorem certificate_tally : tally certificate root =
    3928 + 47*10000 + 157*10000^2 + 49*10000^3 + 4*10000^4 := by decide +kernel

theorem certificate_sound {x : Nat → Nat} (hx : Allowed x) {Q : Prop}
    (h : AllOpen (fun b => Fits x b → Q) certificate root) : Q :=
  tree_sound hx certificate root
    (fun i => ⟨Nat.zero_le _, Nat.le_trans (hx.desc 0 i (Nat.zero_le _)) hx.cap⟩) h

end Fourier.Cert
"""
Path("Fourier/Phase3/Data.lean").write_text(out)
w = cert['weights']
assert all(type(x) is int and x > 0 for row in w for x in row)
out = """module
@[expose] public section
namespace Fourier.Poly

def weights : List (List Nat) := 
  [""" + ",\n   ".join(str(xs) for xs in w) + "]\n"
out += """
def moment : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, j => c*j*j + moment cs (j+1)

theorem degrees : weights.map List.length = [24,30,36,40,46,54,60] := by decide +kernel
theorem positive_coefficients : weights.all (fun cs => cs.all (0 < ·)) = true := by decide +kernel
theorem quadratic_moments : weights.all (fun cs => moment cs 1 ≤ 62000000000) = true := by
  decide +kernel
theorem total_mass : weights.all (fun cs => cs.sum ≤ 2500000000) = true := by decide +kernel
end Fourier.Poly
"""
Path('Fourier/Phase2/Weights.lean').write_text(out)
