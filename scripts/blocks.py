"""Translate the uploaded score rows to literal Lean data. No proof inputs computed here."""
import json
from pathlib import Path

project = Path(__file__).resolve().parents[1]
rows = json.loads((project/'data/fourier_certificate.json').read_text())['scores']
assert len(rows) == 309
assert all(len(x) == 4 and all(type(t) is int for t in x) for x in rows)
assert len({(h,k) for h,k,c,e in rows}) == len(rows)
keys = {(0,k) for k in range(6,145,2)}
keys.update((h,k) for h in range(1,16) for k in range(2,65-4*h,2) if (h,k)!=(2,2))
assert keys == {(h,k) for h,k,c,e in rows}
out = [
    'module', 'public import Fourier.Phase1.Blocks',
    '', '-- Generated from data/fourier_certificate.json by scripts/blocks.py.',
    '@[expose] public section', 'namespace Fourier.Blocks', '', 'set_option maxHeartbeats 4000000', ''
]
chunks = []
for start in range(0,len(rows),12):
    name = f'rows{start:03}'
    chunks.append(name)
    chunk = rows[start:start+12]
    literals = ',\n   '.join(f'⟨{h}, {k}, {c}, {e}⟩' for h,k,c,e in chunk)
    out += [f'def {name} : List Row :=', f'  [{literals}]', '',
        f'theorem {name}_ok : {name}.all Row.check = true := by decide +kernel','']
out += ['def rows : List Row :=', '  ' + ' ++\n  '.join(chunks), '',
    'theorem rows_count : rows.length = 309 := by decide +kernel', '',
    'theorem rows_ok : rows.all Row.check = true := by',
    '  simp only [rows, List.all_append, Bool.and_true, ' + ',\n    '.join(f'{c}_ok' for c in chunks) + ']', '',
    'theorem checked {r : Row} (hr : r ∈ rows) : r.check = true :=',
    '  List.all_eq_true.mp rows_ok r hr','', 'end Fourier.Blocks','']
(project/'Fourier/Phase1/BlocksData.lean').write_text('\n'.join(out))
