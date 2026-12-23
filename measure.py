"""Check the Lake source tree, axiom transcript, and optional Li reference tree."""
from pathlib import Path
import re
import sys
import tomllib

HERE = Path(__file__).resolve().parent
sources = {
    ".".join(p.relative_to(HERE).with_suffix("").parts): p
    for p in HERE.rglob("*.lean")
    if all(not part.startswith(".") for part in p.relative_to(HERE).parts)
}
code = {m: p.read_text() for m, p in sources.items()}
lake = tomllib.loads((HERE / "lakefile.toml").read_text())
assert [entry["name"] for entry in lake["require"]] == ["mathlib"]
imports = {
    m: set(re.findall(r"^(?:(?:public|private) )?import\s+(?:all\s+)?([\w.]+)", s, re.M))
    for m, s in code.items()
}
for module, dependencies in imports.items():
    missing = {d for d in dependencies if d.split(".")[0] not in {"Mathlib", "Lean", "Init", "Std"}}
    assert missing <= sources.keys(), (module, missing - sources.keys())

reachable = {"Audit", *lake["defaultTargets"]}
pending = list(reachable)
while pending:
    for module in imports[pending.pop()] & sources.keys() - reachable:
        reachable.add(module)
        pending.append(module)
assert reachable == sources.keys(), ("unreachable source files", sources.keys() - reachable)
print(f"{len(sources)} Lean sources reachable from the Lake targets and audit. Mathlib is the only direct package requirement.")

def significant(s, check=False):
    level = 0
    for line_no, line in enumerate(s.splitlines(), 1):
        kept = ''
        for t in re.split(r'(/-|-\/|--)', line):
            if t == '/-':
                level += 1
            elif level and t == '-/':
                level -= 1
            elif level == 0:
                if t == '--':
                    break
                kept += t
        kept = kept.strip()
        if check:
            assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b', kept), (line_no, kept)
        if kept and not re.match(r'^(?:module|(?:(?:public|private) )?import|open|namespace|end|section|'
                                 r'noncomputable section|@\[expose\] public section)(?:\s|$)', kept):
            yield line_no, re.sub(r'\s+', '', kept)


def triples(s):
    code = list(significant(s))
    for i in range(len(code) - 2):
        yield tuple(t for _, t in code[i:i+3]), code[i][0], code[i+2][0]


for module, source in code.items():
    list(significant(source, check=True))

expected = {"propext", "Classical.choice", "Quot.sound"}
audit = (HERE / "audit.log").read_text()
axioms = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", audit, re.M)
commands = set(re.findall(r"^#print axioms (\S+)$", code["Audit"], re.M))
assert commands <= {name for name, _ in axioms}, commands - {name for name, _ in axioms}
for name, names in axioms:
    assert set(names.split(", ")) - {""} <= expected, (name, names)
print(f"Axiom transcript covers {len(commands)} requested declarations with only standard axioms.")

if len(sys.argv) > 1:
    original = Path(sys.argv[1]).resolve(strict=True)
    ref = {
        p.relative_to(original): p.read_text()
        for p in original.rglob("*.lean")
        if all(not part.startswith(".") for part in p.relative_to(original).parts)
    }
    paths = {p.relative_to(HERE) for p in sources.values()}
    shared_paths = paths & ref.keys()
    assert shared_paths <= {Path("Audit.lean")}, shared_paths
    if shared_paths:
        assert code["Audit"] != ref[Path("Audit.lean")]
    print(f"Checked {len(ref)} reference Lean sources. No shared library module paths.")

    for name, file in [("NoUniqueSums", "Basic"), ("minimum", "Extremal"), ("m", "Extremal")]:
        pattern = re.compile(r"^def " + name + r" [^\n]*(?:\n  [^\n]*)*", re.M)
        result = pattern.findall(code["SpotProgram.Statement"])
        assert len(result) == 1 and result == pattern.findall(ref[Path("Green27", file + ".lean")]), name
    print("The three shared statement definitions match character for character.")

    index = {}
    for file, source in ref.items():
        for triple, first, last in triples(source):
            index.setdefault(triple, []).append((file, first, last))
    count = 0
    for file, source in code.items():
        for triple, first, last in triples(source):
            for match, lo, hi in index.get(triple, []):
                print(f"3-line overlap {file} {first}-{last} with {match} {lo}-{hi}")
                count += 1
    print(f"{count} normalized three-line matches, including statement text and short Lean idioms.")
