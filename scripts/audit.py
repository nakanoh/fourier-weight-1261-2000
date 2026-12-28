"""Check every named theorem and lemma, then check the concrete target in Statements."""
from pathlib import Path
import collections, re, subprocess, sys
from declarations import sources, module, entries, printed

log = Path("logs")
log.mkdir(exist_ok=True)
header = ["module", "import Fourier"]
commands, names = [], []
private_count = 0
for source in sources:
    decls = list(entries(source))
    if any(priv for key, priv in decls):
        header.append("import all " + module(source))
    for key, priv in decls:
        commands.append("#print axioms " + key)
        names.append(printed(source, key, priv))
        private_count += int(priv)
assert len(set(names)) == len(names)
audit = Path("Audit.lean")
audit.write_text("\n".join(header + [""] + commands) + "\n")
forbidden = re.compile(r'\b(?:sorry|admit|native_decide|unsafe|axiom|implemented_by)\b')
files = sources + [Path("Solution.lean"),Path("Challenge.lean"),audit,Path("Statements.lean")]
assert set(files) == set(Path(".").glob("*.lean")) | set(Path("Fourier").rglob("*.lean"))
hits = [f"{p} line {i} {m[0]}" for p in files for i,s in enumerate(p.read_text().splitlines(),1)
        for m in forbidden.finditer(s) if not (p == Path("Challenge.lean") and s == "  sorry")]
(log/"tokens.log").write_text(f"Lean sources scanned / {len(files)}\nPattern / {forbidden.pattern}\n"
                              f"Matches / {len(hits)}\n" + "\n".join(hits))
if hits:
    sys.exit("Forbidden Lean tokens found")

def run(src, dest):
    r = subprocess.run(["lake","env","lean",str(src)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (log/dest).write_text(r.stdout)
    if r.returncode or "warning:" in r.stdout or "error:" in r.stdout:
        sys.exit("Check logs/"+dest)
    return r.stdout

allowed = {'propext','Classical.choice','Quot.sound'}
text = run(audit, "axioms.log")
found = re.findall(r"^'(.+)' (?:depends on axioms|does not depend on any axioms)",text,re.M)
if found != names:
    sys.exit(f"Reported names differ. Expected but absent: {sorted(set(names)-set(found))[:8]}")
sets = re.findall(r"depends on axioms:\s*\[([^\]]*)\]",text)
none = text.count('does not depend on any axioms')
deps = collections.Counter(name.strip() for s in sets for name in s.split(','))
if len(sets)+none != len(commands) or (deps.keys()-allowed):
    sys.exit("Unexpected or missing dependencies")
statements = run("Statements.lean","statements.log")
wanted = re.findall(r"^#print axioms (\S+)",Path("Statements.lean").read_text(),re.M)
for key in wanted:
    m = re.search(r"^'"+re.escape(key)+r"' depends on axioms:\s*\[([^\]]*)\]",statements,re.M)
    if not m or {x.strip() for x in m[1].split(',')} != allowed:
        sys.exit("Unexpected dependencies for "+key)
assert "Books.AnalysisOfBooleanFunctions.goal1261 : Books.AnalysisOfBooleanFunctions.Goal1261" in statements
assert "Fourier.slice_control : Fourier.SliceControl" in statements
assert "Fourier.product_control : Fourier.ProductControl" in statements
assert "<not imported>" not in statements and "?m." not in statements
summary = (f"Lean project modules / {len(sources)}\n"
           f"Public theorem/lemma declarations / {len(commands)-private_count}\n"
           f"Private theorem/lemma declarations / {private_count}\n"
           f"Total named theorem/lemma declarations / {len(commands)}\n"
           f"Independent of axioms / {none}\n"
           + "".join(f"{k} / {v}\n" for k,v in sorted(deps.items()))
           + "Other dependencies / 0\nForbidden tokens / 0\n"
           + f"Statements.lean / passed, {len(wanted)} additional dependency checks\n")
(log/"summary.log").write_text(summary)
print(summary,end='')
