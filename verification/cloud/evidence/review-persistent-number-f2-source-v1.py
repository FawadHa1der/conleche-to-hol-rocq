#!/usr/bin/env python3
"""Independent F2 source review; exclusive new evidence, no proof execution."""
import hashlib
import json
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
GENERATED = Path('/workspace/.proof-native/linux-generated')
UPSTREAM = Path('/workspace/upstream-con-agua')
DEST = CLOUD / 'evidence/persistent-number-f2-independent-source-v1'
NAMES = ['AguaLArenaPersistentNumberActual', 'AguaLArenaNameNumberPromotionBracket',
         'AguaLArenaPersistentNumberPoolFrame', 'AguaLArenaPersistentNumberPromotion']

def guard(event, args):
    if event in ('subprocess.Popen', 'os.system', 'os.fork', 'os.posix_spawn', 'os.exec'):
        raise AssertionError('process execution forbidden in source checker')
    if event in ('os.scandir', 'os.listdir') and args and isinstance(args[0], (str, bytes, os.PathLike)):
        assert '/workspace/.proof-native' not in os.fsdecode(args[0]), 'native directory scan forbidden'
    if event == 'open' and args and isinstance(args[0], (str, bytes, os.PathLike)):
        path = Path(os.fsdecode(args[0]))
        assert path.suffix not in ('.vo', '.vos', '.vok', '.glob', '.o', '.a', '.so', '.exe', '.cmo', '.cmx')
        if '/workspace/.proof-native' in str(path):
            assert path.is_relative_to(GENERATED) and path.suffix == '.v', 'native non-source read forbidden'
sys.addaudithook(guard)

def allowed(path):
    return (path.is_relative_to(ROOT) or
            (path.is_relative_to(UPSTREAM) and path.suffix == '.lean') or
            (path.is_relative_to(GENERATED) and path.suffix == '.v'))

def sha(path):
    path = Path(path)
    assert allowed(path), path
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load(path):
    return json.loads(Path(path).read_bytes())

def write(path, value):
    with path.open('x') as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write('\n')

def code_only(text):
    out = list(text)
    i = depth = 0
    string = False
    while i < len(text):
        pair = text[i:i+2]
        if depth:
            if pair == '(*':
                out[i:i+2] = '  '; depth += 1; i += 2
            elif pair == '*)':
                out[i:i+2] = '  '; depth -= 1; i += 2
            else:
                out[i] = '\n' if text[i] == '\n' else ' '; i += 1
        elif string:
            if pair == '""':
                out[i:i+2] = '  '; i += 2
            else:
                if text[i] == '"': string = False
                out[i] = '\n' if text[i] == '\n' else ' '; i += 1
        elif pair == '(*':
            out[i:i+2] = '  '; depth = 1; i += 2
        elif text[i] == '"':
            out[i] = ' '; string = True; i += 1
        else:
            i += 1
    assert not depth and not string
    return ''.join(out)

def imports(text):
    lexical = code_only(text)
    matches = re.findall(r'\bFrom\s+ConLeche\s+Require\s+(?:Import|Export)\s+((?:[A-Za-z_][A-Za-z0-9_]*\s*)+)\.(?=\s|$)', lexical)
    assert len(matches) == len(re.findall(r'\bFrom\s+ConLeche\s+Require\b', lexical))
    return sorted(set(word for block in matches for word in block.split()))

assert not DEST.exists()
candidate_path = CLOUD / 'evidence/persistent-number-f2-source-v1/manifest.json'
expected = {
    candidate_path: '495b851be581aadf66ed74d55d802c52b4c79744269df9ee47ea4c6f381d2d48',
    CLOUD / 'persistent-number-f2-source-preparation-v1.json': 'a2fe4ca031c1889c543e1c40b73122f18ff1f30d26e7be72bf879890583699c3',
    CLOUD / 'persistent-number-f2-linux-dependencies-v1.json': '5ecfe7880e927e7d1341b16c06acfe4e5ad46801497dcfa0d8245f97429fb8e4',
    CLOUD / 'persistent-number-f2-linux-source-pins-v1.json': '40ee84d16c5b2424a9ec973facac3ebfb45fe5192f1649a47c9653d38078a780',
    CLOUD / 'persistent-name-f1-root-source-review-v1.json': '927b8a734e0d325be16262f393f3e66835dcddc805661a63bbdf9da8e154492d',
}
for path, digest in expected.items():
    assert sha(path) == digest, path
manifest = load(candidate_path)
prep = load(CLOUD / 'persistent-number-f2-source-preparation-v1.json')
old = load(CLOUD / 'persistent-name-f1-linux-dependencies-v1.json')
older = load(CLOUD / 'persistent-string-promotion-linux-dependencies-v1.json')
new = load(CLOUD / 'persistent-number-f2-linux-dependencies-v1.json')
oldpins = load(CLOUD / 'persistent-name-f1-linux-source-pins-v1.json')
newpins = load(CLOUD / 'persistent-number-f2-linux-source-pins-v1.json')
root_review = load(CLOUD / 'persistent-name-f1-root-source-review-v1.json')
controls = load(CLOUD / 'evidence/persistent-number-f2-source-v1/bound-controls-before.json')
assert controls == load(CLOUD / 'evidence/persistent-number-f2-source-v1/bound-controls-after.json')
frozen_sources = load(CLOUD / 'evidence/persistent-number-f2-source-v1/closure-source-before.json')
assert frozen_sources == load(CLOUD / 'evidence/persistent-number-f2-source-v1/closure-source-after.json')
assert len(root_review['checked_inputs']) == root_review['checked_files'] == 801
assert all(controls[path] == digest for path, digest in root_review['checked_inputs'].items())
before = {str(path): digest for path, digest in expected.items()}
for path, digest in controls.items():
    assert sha(path) == digest, path
    before[path] = digest
for relative, digest in manifest['files'].items():
    path = ROOT / relative
    assert sha(path) == digest, relative
    before[str(path)] = digest
before[str(Path(__file__).resolve())] = sha(Path(__file__).resolve())
assert len(old['modules']) == old['module_count'] == len(old['order']) == 696
assert len(new['modules']) == new['module_count'] == len(new['order']) == 739
assert new['order'][:696] == old['order']
assert new['order'][:694] == older['order']
assert new['targets'] == old['targets'] + NAMES
assert new['targets'][:len(older['targets'])] == older['targets']
assert all(new['modules'][name] == row for name, row in old['modules'].items())
assert all(new['modules'][name] == row for name, row in older['modules'].items())
assert oldpins == {name: row['sha256'] for name, row in old['modules'].items()}
assert newpins == {name: row['sha256'] for name, row in new['modules'].items()}
extra = set(new['modules']) - set(old['modules'])
existing = [name for name in new['order'][696:] if name not in NAMES]
assert len(extra) == 43 and len(existing) == 39
assert extra == set(existing) | set(NAMES)
assert existing == prep['added_existing_prerequisites']
assert [name for name in new['order'] if name in NAMES] == NAMES == prep['added_new_modules_in_order']
for source_control in (new, manifest, prep):
    assert source_control['proof_acceptance'] is False
    assert source_control['full_port_complete'] is False
assert prep['ready'] is False and prep['execution_authorization'] is False

edges = 0
seen = set()
parsed = {}
for name in new['order']:
    row = new['modules'][name]
    path = (ROOT / row['path']).resolve(strict=True)
    assert path.suffix == '.v' and allowed(path), path
    actual = sha(path)
    assert actual == row['sha256'] == frozen_sources[str(path)], name
    parsed[name] = imports(path.read_text())
    assert parsed[name] == row['imports'], name
    assert set(parsed[name]) <= seen, name
    seen.add(name)
    edges += len(parsed[name])
    before[str(path)] = actual
assert edges == 7282
visited = set()
order = []
def visit(name):
    if name in visited: return
    visited.add(name)
    for child in parsed[name]: visit(child)
    order.append(name)
for name in new['targets']: visit(name)
assert order == new['order'] and visited == set(new['modules'])

statements = load(CLOUD / 'evidence/persistent-number-f2-source-v1/declaration-statements.json')
checks = []
for name, expected_count in zip(NAMES, [6, 4, 4, 1]):
    path = ROOT / 'rocq' / (name + '.v')
    body = path.read_text()
    lexical = code_only(body)
    assert path.read_bytes() == (CLOUD / 'evidence/persistent-number-f2-source-v1/sources' / (name + '.v')).read_bytes()
    assert not re.search(r'\b(?:Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Abort|admit|admitted|exact_no_check|vm_cast_no_check|native_cast_no_check)\b', lexical)
    assert len(re.findall(r'\bProof\.', lexical)) == len(re.findall(r'\bQed\.', lexical)) == expected_count
    exported = re.findall(r'(?m)^(?:Theorem|Lemma)\s+(\w+)\b', lexical)
    assert len(exported) == expected_count
    assert re.findall(r'(?m)^Print Assumptions ([\w.]+)\.', lexical) == [name + '.' + item for item in exported]
    assert set(exported) == set(statements[name]['statements'])
    for theorem in exported:
        row = statements[name]['statements'][theorem]
        independently_extracted = re.search(r'(?ms)^(?:Theorem|Lemma)\s+' + theorem + r'\b.*?(?=\nProof\.)', body).group(0)
        assert row['text'] == independently_extracted
        assert hashlib.sha256(row['text'].encode()).hexdigest() == row['sha256']
    assert len(body.splitlines()) == statements[name]['line_count']
    checks.append({'path': str(path), 'sha256': sha(path), 'lines': len(body.splitlines()),
                   'proofs': expected_count, 'direct_imports': parsed[name], 'exports': exported,
                   'full_print_assumptions_coverage': True, 'forbidden_source_token_scan_clear': True,
                   'frozen_statement_hashes_match': True, 'archive_equals_current_source': True})
assert sum(row['lines'] for row in checks) == 449

bracket = (ROOT / 'rocq/AguaLArenaNameNumberPromotionBracket.v').read_text()
generated_path = GENERATED / 'AguaCheckerSourcePart040.v'
generated = generated_path.read_text()
local_body = re.search(r'Definition piNNumBody :=(.*?)\.\nDefinition exactPiNNum', bracket, re.S).group(1)
actual_body = re.search(r'Definition AguaCheckerSourceFn1281 : AguaL.fundecl :=(.*?)\.\nDefinition', generated, re.S).group(1)
def constructor_tokens(text):
    text = re.sub(r'AguaL\.|%(?:nat|Z)', '', text)
    return re.findall(r'"[^"]*"|[A-Za-z_]\w*|\d+|[^\s()]', text)
assert constructor_tokens('FunDecl 2 4 ' + local_body) == constructor_tokens(actual_body)
assert '("pi_nnum",AguaCheckerSourceFn1281)' in generated
generated_excerpt = re.search(r'Definition AguaCheckerSourceFn1281.*?(?=Definition AguaCheckerSourceFn1282)', generated, re.S).group(0)
assert hashlib.sha256(generated_excerpt.encode()).hexdigest() == '579cd6c2cece286acbfd6047e7424633d633d7892cf8bb52719babdd26f91c91'

anchor_ranges = {
    'AguaL.v': [(122, 133), (201, 204)],
    'AguaLArenaTypedNamePromotionWF.v': [(23, 42), (84, 94)],
    'AguaLArenaTypedNameProjection.v': [(37, 61), (183, 190)],
    'AguaLArenaTypedNameNumberKeys.v': [(24, 45), (60, 116)],
    'AguaLArenaTypedNameNumberProjection.v': [(24, 34), (70, 89)],
    'AguaLTypedNameNumberInternModel.v': [(26, 85)],
    'AguaLTypedNameNumberInternExecution.v': [(26, 46), (155, 174)],
    'AguaLArenaNameStores.v': [(16, 20), (34, 46)],
    'AguaLArenaNameReflag.v': [(130, 158), (192, 209)],
    'AguaLArenaTypedNamePersistentOps.v': [(20, 40), (135, 169)],
    'AguaLArenaTypedNamePersistentWF.v': [(102, 132)],
    'AguaLArenaTypedNamePersistentDenotation.v': [(19, 84)],
    'AguaLArenaTypedNamePersistentOverlays.v': [(19, 95)],
    'AguaLArenaProtectedMemory.v': [(8, 14)],
    'AguaLArenaProtectedObservations.v': [(11, 13), (36, 51)],
    'AguaLArenaPool.v': [(25, 29)],
    'AguaLArenaPoolGrow0.v': [(179, 200)],
    'AguaLArenaNameStringSlices.v': [(114, 122)],
    'AguaLArenaNameLiveSliceFrame.v': [(228, 234)],
}
anchors = []
def add_anchors(path, ranges, **metadata):
    lines = path.read_text().splitlines(keepends=True)
    excerpts = []
    for first, last in ranges:
        assert first <= last <= len(lines), (path, first, last, len(lines))
        content = ''.join(lines[first-1:last])
        excerpts.append({'start_line': first, 'end_line': last, 'text': content,
                         'sha256': hashlib.sha256(content.encode()).hexdigest()})
    anchors.append({'path': str(path), 'sha256': sha(path), 'excerpts': excerpts, **metadata})
for filename, ranges in anchor_ranges.items():
    add_anchors(ROOT / 'rocq' / filename, ranges)
add_anchors(generated_path, [(8, 9), (70, 70)], constructor_token_sequence_matches=True,
            full_program_lookup_not_proved=True)
for filename, digest, ranges in [
    ('Promote.lean', '74ff2b90042c8274919f974e982e9167be57abe9e74c362355f852484f7367bd', [(145, 149)]),
    ('PromotePi.lean', '3a452753dc1e7fc23e20c95852aca8ecef126395db292ebfa4274f436c0e59eb', [(50, 73), (197, 200), (350, 377)]),
]:
    path = UPSTREAM / 'ConAgua/Arena' / filename
    assert sha(path) == digest
    add_anchors(path, ranges, pinned_commit='25e131275d8e9df910c725eb770326f10a25a04e',
                git_blob_sha256_independently_read_before_checker=digest,
                current_checkout_equals_pinned_blob=True)

DEST.mkdir()
write(DEST / 'inputs-before.json', before)
write(DEST / 'source-checks.json', {
    'schema': 'persistent_number_f2_independent_source_checks_v1',
    'candidate_manifest_sha256': sha(candidate_path),
    'inherited_root_review_input_count': 801, 'all_inherited_root_review_inputs_match': True,
    'bound_control_inventory_count': len(controls), 'all_bound_controls_match': True,
    'prior694_and696_module_rows_order_targets_and_source_hashes_unchanged': True,
    'new739_plan_source_hashes_and_independently_parsed_imports_match': True,
    'targets_old_prefix_plus_exact_four_new': True,
    'source_modules': 739, 'local_import_edges': edges, 'added_local_import_edges': edges - 6692,
    'added_existing_prerequisites': existing, 'added_new_modules_in_order': NAMES,
    'new_source_lines': 449, 'new_proof_scripts': 15,
    'new_module_checks': checks, 'semantic_dependency_anchors': anchors,
    'fn1281_expanded_constructor_tokens_match': True,
    'fn1281_named_chunk_entry_matches': True,
    'actual_coqdep_compiler_kernel_check_performed': False,
    'proof_acceptance': False, 'execution_authorization': False, 'full_port_complete': False,
})
after = {path: sha(path) for path in before}
assert after == before
write(DEST / 'inputs-after.json', after)
print(json.dumps({'checked_input_paths': len(before), 'bound_controls': len(controls),
                  'inherited_root_inputs': 801, 'source_modules': 739, 'local_import_edges': edges,
                  'new_lines': 449, 'new_proof_scripts': 15, 'proof_acceptance': False}))
