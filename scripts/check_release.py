"""Check the tracked submission before building and after verification."""
import json
import re
import subprocess
import tomllib
from pathlib import Path


def require(condition, message):
    if not condition:
        raise SystemExit(message)


files = [Path(p) for p in subprocess.check_output(
    ["git", "ls-files", "-z"], text=True).split("\0") if p]
lean = [p for p in files if p.suffix == ".lean"]
manifest = Path("SHA256SUMS")
for name in ("README.md", "LICENSE", "formalization.yaml", "lakefile.toml",
             "Challenge.lean", "Solution.lean", "comparator.json", "SHA256SUMS"):
    require(Path(name) in files, f"Missing {name}")

temporary = re.compile(
    r"(^|/)(\.lake|\.elan|\.ssh|\.gnupg|__pycache__|\.env(?:\..*)?|\.netrc|"
    r"\.git-credentials|credentials(?:\.json)?|hosts\.yml|id_(?:rsa|ed25519)|"
    r"\.DS_Store|node_modules|\.cache|tmp|temp)(/|$)|"
    r"(~|\.(?:swp|bak|tmp|pyc|olean(?:\.private|\.server)?|ilean|pem|key|p12|pfx|bundle))$",
    re.I)
secret = re.compile(
    rb"-----BEGIN (?:[A-Z0-9 ]*?)PRIVATE KEY-----|"
    rb"\b(?:gh[pousr]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{40,}|"
    rb"(?:AKIA|ASIA)[A-Z0-9]{16}|sk-(?:proj-)?[A-Za-z0-9_-]{32,})\b|"
    rb"https?://[^/\s:@]+:[^/\s@]+@")
for path in files:
    require(path.is_file() and not path.is_symlink(), f"Not a regular file: {path}")
    require(not temporary.search(path.as_posix()), f"Unexpected tracked path: {path}")
    require(not secret.search(path.read_bytes()), f"Possible credential in {path}")
print(f"Scanned {len(files)} tracked files for credentials and temporary files")

listed = [line.split("  ", 1)[1] for line in manifest.read_text().splitlines()]
require(sorted(listed) == sorted(str(p) for p in files if p != manifest),
        "SHA256SUMS must cover each other tracked file exactly once")
require("Apache License" in Path("LICENSE").read_text() and
        "Version 2.0" in Path("LICENSE").read_text(), "Expected Apache-2.0")
lake = tomllib.loads(Path("lakefile.toml").read_text())
require(not lake.get("allowNonModules") and
        not any(lib.get("allowNonModules") for lib in lake["lean_lib"]),
        "Non-module mode is forbidden")
prefix = "Books.AnalysisOfBooleanFunctions.Palomar."
names = [prefix + "goal1261", prefix + "degree_1_weight_1261_2000"]
config = json.loads(Path("comparator.json").read_text())
require(config == dict(challenge_module="Challenge", solution_module="Solution",
                       theorem_names=names,
                       permitted_axioms=["propext", "Quot.sound", "Classical.choice"]),
        "Comparator configuration differs from the two original targets")
metadata = Path("formalization.yaml").read_text()
require(re.findall(r'^  - lean: "([^"]+)"$', metadata, re.M) == names,
        "Declaration list in formalization.yaml differs from comparator.json")

forbidden = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b")
challenge = Path("Challenge.lean")
for path in lean:
    data = path.read_bytes()
    lines = data.decode().splitlines()
    require(lines and lines[0] == "module", f"Missing module header: {path}")
    require(len(lines) <= (1000 if path == challenge else 10000), f"Too long: {path}")
    if path == challenge:
        require(len(data) <= 100 * 1024, "Challenge exceeds 100 KiB")
        require(lines.count("  sorry") == 2, "Expected two statement placeholders")
        print(f"Challenge: {len(lines)} lines, {len(data)} bytes")
    for i, line in enumerate(lines, 1):
        if path == challenge and line == "  sorry":
            continue
        require(not forbidden.search(line), f"Forbidden token: {path}:{i}")
print(f"{len(lean)} Lean modules, zero forbidden tokens outside the two placeholders")
