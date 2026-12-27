"""Inventory all theorem and lemma declarations in the project's Lean files."""
from pathlib import Path
import re

sources = sorted(Path('Fourier').rglob('*.lean')) + [Path('Fourier.lean')]
decl = re.compile(r'^(?:@\[.*?\] )?(?:(private|public) )?(?:theorem|lemma) ([^\s:(]+)')

def module(p):
    return '.'.join(p.with_suffix('').parts)

def entries(p):
    scopes = []
    for line in p.read_text().splitlines():
        if line.startswith('namespace '):
            scopes.append(line.split()[1])
        if line.startswith('end ') and scopes and scopes[-1] == line.split()[1]:
            scopes.pop()
        m = decl.match(line)
        if m:
            yield '.'.join(scopes + [m[2]]), m[1]=='private'
        elif re.match(r'^\s*(?:@\[.*?\]\s+)?(?:(?:private|public|protected|noncomputable)\s+)*(?:theorem|lemma)\b', line):
            raise ValueError(f"Unmatched declaration {p}: {line[:100]}")

def printed(p, key, private):
    return (f"_private.{module(p)}.0." if private else "") + key
