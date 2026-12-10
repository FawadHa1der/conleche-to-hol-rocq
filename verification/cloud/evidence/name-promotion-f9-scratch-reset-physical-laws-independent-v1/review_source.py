"""Independent finite retained-source check; no Rocq or original artifacts."""
from pathlib import Path
import hashlib
import json
import re
import stat

R = Path('/workspace/conleche-to-hol-rocq')
D = 'verification/cloud/evidence/name-promotion-f9-scratch-reset-physical-laws-independent-v1/'
A = 'verification/cloud/evidence/name-promotion-f9-scratch-reset-physical-laws-source-v1/'
PINS = {}

def read(path, expected=None, size=None):
    assert path.startswith(('rocq/', 'verification/cloud/')) and str(Path(path)) == path
    assert '..' not in Path(path).parts and Path(path).name != '.env' and Path(path).suffix != '.env'
    p = R / path
    assert p.resolve() == p
    s = p.lstat()
    assert stat.S_ISREG(s.st_mode) and s.st_nlink == 1
    raw = p.read_bytes()
    assert p.lstat() == s
    pin = {'path': path, 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}
    if expected is not None:
        assert pin['sha256'] == expected, path
    if size is not None:
        assert pin['bytes'] == size, path
    if path in PINS:
        assert PINS[path] == pin
    PINS[path] = pin
    return raw

def doc(path, expected=None):
    return json.loads(read(path, expected))

def mask(text):
    """Independent nested-comment/string masking; preserve lines and length."""
    out = list(text)
    depth, quoted, i = 0, False, 0
    while i < len(text):
        if depth:
            if text[i:i+2] == '(*':
                out[i:i+2] = '  '; depth += 1; i += 2; continue
            if text[i:i+2] == '*)':
                out[i:i+2] = '  '; depth -= 1; i += 2; continue
            if text[i] != '\n': out[i] = ' '
        elif quoted:
            if text[i:i+2] == '""':
                out[i:i+2] = '  '; i += 2; continue
            if text[i] == '"': quoted = False
            if text[i] != '\n': out[i] = ' '
        elif text[i:i+2] == '(*':
            out[i:i+2] = '  '; depth = 1; i += 2; continue
        elif text[i] == '"':
            out[i] = ' '; quoted = True
        i += 1
    assert depth == 0 and not quoted
    return ''.join(out)

def write(name, value):
    with (R / (D + name)).open('x') as f:
        json.dump(value, f, indent=2, sort_keys=True); f.write('\n')

manifest = doc(A + 'manifest.json', '7668f7b7a705a32a57ed79026a0b0d83d075d70da31302db7ba333463f014387')
freeze = doc(A + 'freeze.json', '9b1c74c2b66a81fb0d415bd93124ada1150a88255413dc251c6d181908326a70')
terminal = doc('verification/cloud/evidence/name-promotion-f9-scratch-reset-physical-laws-source-terminal-v1.json',
    '602c2fd0c3be7b0f59581892b6fc60585e35d72a045ac9a699747935351d70d3')
assert type(terminal['tool_result']['exit_code']) is int and terminal['tool_result']['exit_code'] == 0
assert len(manifest['files']) == freeze['files_rechecked'] == 15
for path, row in manifest['files'].items(): read(path, row['sha256'], row['bytes'])
inputs = doc(A + 'input-pins.json', '7f76399305e29045063ae8358850d00195f32edf89c38d9d30985f25e4cc1146')
assert len(inputs['files']) == 598
for path, row in inputs['files'].items(): read(path, row['sha256'], row['bytes'])
closure = doc(A + 'dependencies.json', 'e78ca8d22bac2dcf4a568b3e92426f30e647d6f40f4b8c8e61d0686dc7385094')
assert len(closure['modules']) == closure['module_count'] == 587
targets = ['AguaLArenaScratchReset' + s for s in ['SlotLaws', 'NameFrame', 'PoolLaws']]
assert closure['targets'] == targets
pattern = re.compile(r'\bFrom\s+(ConLeche|Stdlib|Coq)\s+Require\s+(?:Import|Export)\s+([\w.\s]+?)\.(?=\s|$)')
graph = {}
for module, row in closure['modules'].items():
    assert row['path'] == 'rocq/' + module + '.v', 'No original or generated source resolution permitted'
    text = mask(read(row['path'], row['sha256'], row['bytes']).decode())
    found = []
    for m in pattern.finditer(text):
        if m[1] == 'ConLeche': found.extend(m[2].split())
    assert not re.search(r'\b(?:Require|Load)\b', pattern.sub('', text))
    assert sorted(set(found)) == row['imports']
    graph[module] = sorted(set(found))
assert sum(map(len, graph.values())) == 5366 == closure['edge_count']
visited, active, order = set(), set(), []
def visit(module):
    assert module not in active, 'dependency cycle'
    if module in visited: return
    active.add(module)
    for dep in graph[module]: visit(dep)
    active.remove(module); visited.add(module); order.append(module)
for target in targets: visit(target)
assert visited == set(graph)
seen = set()
for module in closure['order']:
    assert module not in seen and set(graph[module]) <= seen
    seen.add(module)
assert seen == visited
execution = doc('verification/cloud/name-promotion-f9-scratch-reset-execution-source-v1.json')
assert len(execution['source_files']) == 7
for path, row in execution['source_files'].items(): read(path, row['sha256'], row['bytes'])

anchors = []
proofs = 0
for module in targets:
    path = 'rocq/' + module + '.v'
    raw = read(path); text = mask(raw.decode()); lines = raw.splitlines(keepends=True)
    assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Parameter|Parameters|Abort|Conjecture)\b', text)
    declarations = list(re.finditer(r'\b(?:Definition|Lemma|Theorem)\s+([A-Za-z0-9_]+)', text))
    for i, m in enumerate(declarations):
        ending = declarations[i+1].start() if i+1 < len(declarations) else text.index('End ' + module + '.')
        first = text[:m.start()].count('\n') + 1
        last = text[:ending].count('\n')
        segment = b''.join(lines[first-1:last])
        anchors.append({'path': path, 'declaration': m[1], 'first_line': first, 'last_line': last,
                        'sha256': hashlib.sha256(segment).hexdigest()})
    n = len(re.findall(r'\bProof\.', text)); assert n == len(re.findall(r'\bQed\.', text)); proofs += n
assert proofs == 35
slot = read('rocq/' + targets[0] + '.v').decode()
pool = read('rocq/' + targets[2] + '.v').decode()
assert 'NameStores graph m -> ResetNameConstructor c ->' in slot
assert 'PoolOK m -> RecordSliceLive m(W 0)offset length ->' in pool
assert 'step p k scratchTop s=Ok(r,t)' in pool
assert 'CoreModeOK' not in mask(pool)
assert 'Definition poolWithoutPT0 := Mem(fun _=>[])' in pool
assert 'PoolOK poolWithoutPT0 /\\ bound(W 0)(words poolWithoutPT0(tier0 62))=false.' in pool
drafts = doc(A + 'initial-drafts/manifest.json')
for name, row in drafts['files'].items(): read(A + 'initial-drafts/' + name, row['sha256'], row['bytes'])
assert len(drafts['files']) == 3
for path, pin in list(PINS.items()): read(path, pin['sha256'], pin['bytes'])
write('source-check-results.json', {'schema': 'f9_physical_laws_independent_source_checks_v1',
    'source_only': True, 'input_pins_checked': 598, 'author_manifest_members_checked': 15,
    'module_count': len(graph), 'edge_count': sum(map(len, graph.values())),
    'closure_reconstructed_independently': True, 'closure_is_provisional_not_coqdep': True,
    'all_seven_execution_sources_unchanged': True, 'new_proof_scripts': proofs,
    'initial_drafts_preserved': 3, 'new_module_assumption_tokens_absent': True,
    'actual_compiler_kernel_or_original_access': False, 'execution_authorization': False,
    'proof_acceptance': False, 'full_port_complete': False})
write('source-anchors.json', {'schema': 'f9_physical_laws_independent_source_anchors_v1', 'anchors': anchors,
    'source_only': True, 'proof_acceptance': False, 'full_port_complete': False})
write('retained-input-pins.json', {'schema': 'f9_physical_laws_independent_input_pins_v1',
    'files': [PINS[p] for p in sorted(PINS)], 'all_rehashed_unchanged': True,
    'source_only': True, 'full_port_complete': False})
print(json.dumps({'source_modules': 587, 'source_edges': 5366, 'input_pins': 598,
    'all_seven_execution_sources_unchanged': True, 'new_uncompiled_proof_scripts': 35,
    'source_declaration_anchors': len(anchors), 'source_only': True, 'full_port_complete': False}))
