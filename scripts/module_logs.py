"""Extract per-module records from a fresh Lake build and the raw audit."""
from pathlib import Path
import re
from declarations import sources, module, entries, printed

logs = Path('logs')
out = logs/'modules'
out.mkdir(exist_ok=True)
build = (logs/'build.log').read_text()
assert "Build completed successfully" in build and 'warning:' not in build and 'error:' not in build
built = {m[1]:m[0] for m in re.finditer(r'^.* Built (Fourier(?:\.\w+)*) \(.*\)$',build,re.M)}
audit = (logs/'axioms.log').read_text().splitlines()
statements = {}
for line in audit:
    m = re.match(r"^'(.+)' (?:depends on axioms|does not depend on any axioms)",line)
    if m:
        key = m[1]
        assert key not in statements
        statements[key] = line
    else:
        statements[key] += '\n'+line
count = 0
for p in sources:
    name = module(p)
    block = [built[name],'']
    for key, private in entries(p):
        block.append(statements.pop(printed(p,key,private)))
        count+=1
    (out/(name+'.log')).write_text('\n'.join(block)+'\n')
assert not statements and len(built) == len(sources)
print(len(built),"modules",count,"named theorem/lemma declarations")
