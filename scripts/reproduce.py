"""Check data provenance and rebuild generated sources in isolation. Python 3.10+."""
from pathlib import Path
import json, hashlib, sys, tempfile, subprocess, shutil
from collections import Counter

root = Path(__file__).resolve().parents[1]
source = root/"data"/"fourier_certificate.json"
digest = hashlib.sha256(source.read_bytes()).hexdigest()
assert digest == "fd950509815f9920df719758b67e36f77c895c76e30f1852127c219dead971fb"
print(source.name,source.stat().st_size,"bytes",digest,flush=True)
cert = json.loads(source.read_bytes())
print("Block counts",dict(Counter("h=0" if h==0 else "k=2" if k==2 else "e>0" if e>0
                                  else f"e={e}" for h,k,c,e in cert["scores"])),flush=True)
with tempfile.TemporaryDirectory() as name:
    tmp = Path(name)
    for p in ["scripts","data"]:
        shutil.copytree(root/p,tmp/p)
    for i in range(1,4):
        (tmp/f"Fourier/Phase{i}").mkdir(parents=True)
    for script in ("compile","blocks","grid","table","endpoints","witnesses","chunks","join"):
        subprocess.run([sys.executable,f"scripts/{script}.py"],cwd=tmp,check=True)
    generated = sorted((tmp/"Fourier").rglob("*.lean"))
    assert len(generated) == 102
    for p in generated:
        rel = p.relative_to(tmp)
        if p.read_bytes() != (root/rel).read_bytes():
            sys.exit(f"Difference in {rel}. Witness proposal uses platform math functions.")
        print("Identical",rel)
