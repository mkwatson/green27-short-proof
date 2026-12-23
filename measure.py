"""Run in the proof directory. Optional arguments are Li's tree and the starting project."""
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOTS = {
    'Green27.Color.prime_lower': 'SpotProgram.PrimeLower',
    'Spot.Blueprint.problem27_by_paths': 'SpotProgram.ColorFinish',
}
files = {f'SpotProgram.{p.stem}': p for p in (HERE / 'SpotProgram').glob('*.lean')}
audit = (HERE / 'audit.log').read_text()
source = {m: p.read_text() for m, p in files.items()}
sources = {*files.values(), HERE / 'SpotProgram.lean', HERE / 'Audit.lean'}
visible = {p for p in HERE.rglob('*.lean')
           if not any(a.startswith('.') for a in p.relative_to(HERE).parts)}
assert sources == visible, ('unaccounted source paths', sources ^ visible)
imports = {}
for m, s in source.items():
    deps = set(re.findall(r'^(?:public )?import\s+(?:all\s+)?([\w.]+)', s, re.M))
    imports[m] = {d for d in deps if not d.startswith('Mathlib.')}
    assert imports[m] <= files.keys(), (m, imports[m] - files.keys())


def closure(m):
    return {m}.union(*(closure(d) for d in imports[m]))


def count(scope):
    return len(scope), sum(len(source[m].splitlines()) for m in scope)


for theorem, entry in ROOTS.items():
    group = closure(entry)
    used = set(re.findall(r'^module ' + re.escape(theorem) + r' (\S+)$', audit, re.M))
    assert group == used, ('module membership mismatch', theorem, group ^ used)
    (decls, modules), = re.findall(
        rf'^Root {re.escape(theorem)} uses (\d+) local declarations from (\d+) modules$', audit, re.M)
    assert int(modules) == len(used)
    assert f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]" in audit.splitlines()
    if entry == 'SpotProgram.PrimeLower':
        assert 'SpotProgram.Statement' not in group
    else:
        assert group == files.keys()
    nc, nl = count(group)
    print(f'NUMERICAL {theorem} uses {decls} local declarations in {nc} modules with {nl} physical lines')
    interface = {m for m in group if 'SpotProgram.Statement' in closure(m)}
    nc, nl = count(interface)
    print(f'NUMERICAL {nc} modules with {nl} lines include or depend on the statement interface',
          *sorted(interface))
print('PROVED  Every proof import resolves to Mathlib or a listed local module.')
print('PROVED  The import and audited declaration module sets agree for both proof roots.')
print('PROVED  Both roots have exactly the axioms propext, Classical.choice and Quot.sound.')
for name in ('NEWPROOF.md', 'PROOF.md'):
    p = HERE / name
    if not p.exists():
        p = HERE.parent / name
    if p.exists():
        s = p.read_text()
        print(f'NUMERICAL {name} has {len(s.splitlines())} lines and {len(s.split())} whitespace-separated tokens')


# Textual check in addition to the import and declaration audits.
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
        if kept and not re.match(r'^(?:module|(?:public )?import|open|namespace|end|section|'
                                 r'noncomputable section|@\[expose\] public section)(?:\s|$)', kept):
            yield line_no, re.sub(r'\s+', '', kept)


def triples(s):
    code = list(significant(s))
    for i in range(len(code) - 2):
        yield tuple(t for _, t in code[i:i+3]), code[i][0], code[i+2][0]


def check_definition(path, name):
    pat = re.compile(r'^def ' + name + r' [^\n]*(?:\n  [^\n]*)*', re.M)
    body, = pat.findall(source['SpotProgram.Statement'])
    original, = pat.findall(path.read_text())
    assert body == original, (name, body, original)
    return len(body.splitlines())


for local in sorted(sources):
    list(significant(local.read_text(), check=True))
print(f'PROVED  No forbidden proof commands found in the {len(sources)} Lean sources.')

if len(sys.argv) > 1:
    prior = Path(sys.argv[1]).resolve(strict=True)
    prior_files = sorted(p for p in prior.rglob('*.lean')
                         if not any(a.startswith('.') for a in p.relative_to(prior).parts))
    assert prior_files
    print('NUMERICAL', len(prior_files), 'reference sources')
    paths = {p.relative_to(prior) for p in prior_files}
    same_paths = {m for m, p in files.items() if p.relative_to(HERE) in paths}
    dependent = {m for m in files if closure(m) & same_paths}
    nc, nl = count(same_paths)
    print(f'NUMERICAL {nc} modules with {nl} physical lines have a reference path')
    nc, nl = count(dependent)
    print(f'NUMERICAL {nc} modules with {nl} physical lines include or import any such file, transitively')
    assert not dependent
    basic = prior / 'Green27' / 'Basic.lean'
    ext = prior / 'Green27' / 'Extremal.lean'
    ndefs = sum(check_definition(path, name) for path, name in
                [(basic, 'NoUniqueSums'), (ext, 'minimum'), (ext, 'm')])
    print(f'NUMERICAL The three original definitions match verbatim in {ndefs} lines')
    index = {}
    for p in prior_files:
        for triple, start, stop in triples(p.read_text()):
            index.setdefault(triple, []).append((p.relative_to(prior), start, stop))
    matched = set()
    for m, s in sorted(source.items()):
        for triple, start, stop in triples(s):
            for name, pos, end in index.get(triple, []):
                matched.add(m)
                print(f'NUMERICAL 3-line overlap  {m} {start}-{stop}   {name} {pos}-{end}')
    print('NUMERICAL', len(matched - {'SpotProgram.Statement'}),
          'modules outside Statement with any normalized three-line match')
    assert matched == {'SpotProgram.Statement'}

if len(sys.argv) > 2:
    start = Path(sys.argv[2]).resolve(strict=True) / 'SpotProgram'
    check_definition(start / 'Blueprint.lean', 'Problem27')
    print('PROVED  The problem statement matches the starting Blueprint verbatim.')
    existing = {m for m, p in files.items() if (start / p.name).exists()}
    def code(s):
        return [line for _, line in significant(s)]
    same = sorted(m for m in existing if code(source[m]) == code((start / files[m].name).read_text()))
    print(f'NUMERICAL {len(files) - len(existing)} new paths, {len(existing)} retained paths')
    print('NUMERICAL Unchanged after normalization', *same)
