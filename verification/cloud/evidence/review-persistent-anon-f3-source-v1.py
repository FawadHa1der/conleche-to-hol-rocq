#!/usr/bin/env python3
"""Independent F3 source review; exclusive new evidence, no proof execution."""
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
DEST = CLOUD / 'evidence/persistent-anon-f3-independent-source-v1'
NAMES = ['AguaLArenaPersistentAnonExecution', 'AguaLArenaPersistentAnonActual',
         'AguaLArenaNameAnonPromotionBracket', 'AguaLArenaPersistentAnonPoolFrame',
         'AguaLArenaPersistentAnonPromotion']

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
expected = {
 'evidence/persistent-anon-f3-source-v1/manifest.json': '0b9ac5af1a3c23aea72967f97133e108f5e5092fa94fbd46eb9f19ff987146c2',
 'persistent-anon-f3-source-preparation-v1.json': '395063fac5fc30cfca4dd1438cee9fe52870531dd5264d68622298e8b672d6c4',
 'persistent-anon-f3-linux-dependencies-v1.json': '76ba9613aa13593f2f0d654d20674eb687eb6606547ac2c50fcd64852302fe30',
 'persistent-anon-f3-linux-source-pins-v1.json': 'e5b63986f8fccc781f7a6f24a0bc85d7d647f2759d01c32287822bed8e2aeb3b',
 'persistent-number-f2-root-source-review-v1.json': '82662b50005cbb2a54f42f6dddf37074368866ddbe14e3c23550d2cd6f7cda2d',
}
before = {}
for name, digest in expected.items():
 path = CLOUD / name
 assert sha(path) == digest, path
 before[str(path)] = digest
manifest = load(CLOUD / 'evidence/persistent-anon-f3-source-v1/manifest.json')
prep = load(CLOUD / 'persistent-anon-f3-source-preparation-v1.json')
new = load(CLOUD / 'persistent-anon-f3-linux-dependencies-v1.json')
old = load(CLOUD / 'persistent-number-f2-linux-dependencies-v1.json')
oldpins = load(CLOUD / 'persistent-number-f2-linux-source-pins-v1.json')
newpins = load(CLOUD / 'persistent-anon-f3-linux-source-pins-v1.json')
root_review = load(CLOUD / 'persistent-number-f2-root-source-review-v1.json')
controls = load(CLOUD / 'evidence/persistent-anon-f3-source-v1/bound-controls-before.json')
assert controls == load(CLOUD / 'evidence/persistent-anon-f3-source-v1/bound-controls-after.json')
frozen_sources = load(CLOUD / 'evidence/persistent-anon-f3-source-v1/closure-source-before.json')
assert frozen_sources == load(CLOUD / 'evidence/persistent-anon-f3-source-v1/closure-source-after.json')
assert len(root_review['checked_inputs']) == root_review['checked_files'] == 865
assert all(controls[path] == digest for path, digest in root_review['checked_inputs'].items())
for path, digest in controls.items():
 assert sha(path) == digest, path
 before[path] = digest
for name, digest in manifest['files'].items():
 path = ROOT / name
 assert sha(path) == digest, path
 before[str(path)] = digest
before[str(Path(__file__).resolve())] = sha(Path(__file__).resolve())
assert len(new['modules']) == new['module_count'] == len(new['order']) == 751
assert len(old['modules']) == old['module_count'] == len(old['order']) == 739
for old_name, count in [('persistent-number-f2-linux-dependencies-v1.json',739),
                        ('persistent-name-f1-linux-dependencies-v1.json',696),
                        ('persistent-string-promotion-linux-dependencies-v1.json',694)]:
 prior = load(CLOUD / old_name)
 assert len(prior['order']) == count
 assert new['order'][:count] == prior['order']
 assert new['targets'][:len(prior['targets'])] == prior['targets']
 assert all(new['modules'][name] == row for name, row in prior['modules'].items())
assert new['targets'] == old['targets'] + NAMES
assert oldpins == {name: row['sha256'] for name, row in old['modules'].items()}
assert newpins == {name: row['sha256'] for name, row in new['modules'].items()}
extra = set(new['modules']) - set(old['modules'])
existing = [name for name in new['order'][739:] if name not in NAMES]
assert len(extra) == 12 and len(existing) == 7
assert extra == set(existing) | set(NAMES)
assert existing == prep['added_existing_prerequisites']
assert [name for name in new['order'] if name in NAMES] == NAMES == prep['added_new_modules_in_order']
for value in (new, manifest, prep):
 assert value['proof_acceptance'] is False and value['full_port_complete'] is False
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
assert edges == 7447
visited = set()
order = []
def visit(name):
 if name in visited: return
 visited.add(name)
 for child in parsed[name]: visit(child)
 order.append(name)
for name in new['targets']: visit(name)
assert order == new['order'] and visited == set(new['modules'])
statements = load(CLOUD / 'evidence/persistent-anon-f3-source-v1/declaration-statements.json')
checks = []
for name, count in zip(NAMES,[3,5,4,4,1]):
 path = ROOT / 'rocq' / (name + '.v')
 body = path.read_text(); lexical = code_only(body)
 assert path.read_bytes() == (CLOUD / 'evidence/persistent-anon-f3-source-v1/sources' / (name + '.v')).read_bytes()
 assert not re.search(r'\b(?:Admitted|Axiom|Axioms|Parameter|Parameters|Conjecture|Abort|admit|admitted|exact_no_check|vm_cast_no_check|native_cast_no_check)\b',lexical)
 assert len(re.findall(r'\bProof\.',lexical)) == len(re.findall(r'\bQed\.',lexical)) == count
 exported = re.findall(r'(?m)^(?:Theorem|Lemma)\s+(\w+)\b',lexical)
 assert len(exported) == count
 assert re.findall(r'(?m)^Print Assumptions ([\w.]+)\.',lexical) == [name+'.'+item for item in exported]
 assert set(exported) == set(statements[name]['statements'])
 for theorem in exported:
  row = statements[name]['statements'][theorem]
  extracted = re.search(r'(?ms)^(?:Theorem|Lemma)\s+'+theorem+r'\b.*?(?=\nProof\.)',body).group(0)
  assert row['text'] == extracted and hashlib.sha256(extracted.encode()).hexdigest() == row['sha256']
 assert len(body.splitlines()) == statements[name]['line_count']
 checks.append({'path':str(path),'sha256':sha(path),'lines':len(body.splitlines()),'proofs':count,
  'direct_imports':parsed[name],'exports':exported,'full_print_assumptions_source_coverage':True,
  'forbidden_source_token_scan_clear':True,'frozen_statements_and_archive_bytes_match':True})
assert sum(row['lines'] for row in checks) == 562
bracket = (ROOT/'rocq/AguaLArenaNameAnonPromotionBracket.v').read_text()
generated_path = GENERATED/'AguaCheckerSourcePart040.v'
generated = generated_path.read_text()
local_body = re.search(r'Definition piNAnonBody :=(.*?)\.\nDefinition exactPiNAnon',bracket,re.S).group(1)
actual_body = re.search(r'Definition AguaCheckerSourceFn1280 : AguaL.fundecl :=(.*?)\.\nDefinition',generated,re.S).group(1)
def constructor_tokens(text):
 text = re.sub(r'AguaL\.|%(?:nat|Z)','',text)
 return re.findall(r'"[^"]*"|[A-Za-z_]\w*|\d+|[^\s()]',text)
assert constructor_tokens('FunDecl 0 2 '+local_body) == constructor_tokens(actual_body)
assert '("pi_nanon",AguaCheckerSourceFn1280)' in generated
excerpt = re.search(r'Definition AguaCheckerSourceFn1280.*?(?=Definition AguaCheckerSourceFn1281)',generated,re.S).group(0)
assert hashlib.sha256(excerpt.encode()).hexdigest() == '4366b9e2929360b1c1dddcffc97f9d6b556bb7e0911c43ea3457fa6f2ab493bb'
anchor_symbols = {
 'AguaLArenaTypedNamePromotionWF.v':['NPromotionWFAt'],
 'AguaLArenaTypedNameLevelStore.v':['nTableGet','nStoreView'],
 'AguaLArenaTypedNameOperations.v':['nTableFind','nTableSizeOf','nStoreDerOfView'],
 'AguaLArenaTypedNameInternTables.v':['nFreshHandle'],
 'AguaLArenaTypedInternProjection.v':['anonymous_find_projection','anonymous_push_projection'],
 'AguaLArenaNullaryFind.v':['NullaryFindResult'],
 'AguaLArenaNullaryInternCode.v':['nullaryInternBody'],
 'AguaLArenaProbeIndexBounds.v':['store_probe_hit_index_bounds'],
 'AguaLArenaSchema.v':['schema_handle_fit'],
 'AguaLArenaNullaryInternModel.v':['nullary_handle_zero'],
 'AguaLArenaAnonCallStores.v':['anon_call_stores_persistent'],
 'AguaLArenaAnonCallObservation.v':['anonAfter'],
 'AguaLArenaNullaryPushBody.v':['nullary_push_body'],
 'AguaLArenaTypedNamePersistentOps.v':['n_persistent_checked_from_off'],
 'AguaLArenaTypedNamePersistentWF.v':['n_persistent_checked_spec'],
 'AguaLArenaTypedNamePersistentDenotation.v':['n_persistent_checked_denote_old','n_persistent_checked_rank_old'],
 'AguaLArenaTypedNamePersistentOverlays.v':['n_persistent_checked_numbers_fit','n_persistent_checked_strings_valid'],
 'AguaLArenaNameReflag.v':['typed_name_stores_reflag'],
 'AguaLArenaNameStringSlices.v':['other_constructor_name_string_slices'],
}
anchors = []
for filename, symbols in anchor_symbols.items():
 path = ROOT/'rocq'/filename;body = path.read_text();parts = []
 for symbol in symbols:
  start = re.search(r'(?m)^(?:Definition|Record|Theorem|Lemma)\s+'+symbol+r'\b',body)
  assert start is not None,(filename,symbol)
  stop = re.search(r'(?m)^(?:Definition|Record|Theorem|Lemma|End|Print Assumptions)\b',body[start.end():])
  end = start.end()+stop.start() if stop else len(body)
  text = body[start.start():end]
  parts.append({'symbol':symbol,'start_line':body.count('\n',0,start.start())+1,
                'text':text,'sha256':hashlib.sha256(text.encode()).hexdigest()})
 anchors.append({'path':str(path),'sha256':sha(path),'declarations':parts})
upstream = []
for filename,digest,first,last in [
 ('Promote.lean','74ff2b90042c8274919f974e982e9167be57abe9e74c362355f852484f7367bd',134,138),
 ('PromotePi.lean','3a452753dc1e7fc23e20c95852aca8ecef126395db292ebfa4274f436c0e59eb',321,348)]:
 path = UPSTREAM/'ConAgua/Arena'/filename;assert sha(path)==digest
 text = ''.join(path.read_text().splitlines(keepends=True)[first-1:last])
 upstream.append({'path':str(path),'sha256':digest,'source_commit':'25e131275d8e9df910c725eb770326f10a25a04e',
  'pinned_blob_comparison_inherited_from_f2_independent_review':True,
  'start_line':first,'end_line':last,'text':text,'excerpt_sha256':hashlib.sha256(text.encode()).hexdigest()})
DEST.mkdir()
write(DEST/'inputs-before.json',before)
write(DEST/'source-checks.json',{
 'schema':'persistent_anon_f3_independent_source_checks_v1',
 'candidate_manifest_sha256':expected['evidence/persistent-anon-f3-source-v1/manifest.json'],
 'inherited_root_review_input_count':865,'all_inherited_inputs_match':True,
 'bound_control_inventory_count':len(controls),'all_bound_controls_match':True,
 'prior739_696_694_module_rows_order_targets_and_source_hashes_preserved':True,
 'source_modules':751,'local_import_edges':7447,'added_local_import_edges':165,
 'source_hashes_and_independent_import_parser_and_topological_traversal_match':True,
 'added_existing_prerequisites':existing,'added_new_modules_in_order':NAMES,
 'new_source_lines':562,'new_proof_scripts':17,'new_module_checks':checks,
 'fn1280_expanded_constructor_tokens_and_named_chunk_entry_match':True,
 'semantic_dependency_anchors':anchors,'pinned_upstream_source_anchors':upstream,
 'coqdep_compiler_kernel_hol_or_native_executed':False,'proof_acceptance':False,
 'execution_authorization':False,'full_port_complete':False})
after={path:sha(path) for path in before};assert after==before
write(DEST/'inputs-after.json',after)
print(json.dumps({'checked_input_paths':len(before),'bound_controls':len(controls),
 'inherited_root_inputs':865,'source_modules':751,'local_import_edges':7447,
 'new_source_lines':562,'new_proof_scripts':17,'proof_acceptance':False}))
