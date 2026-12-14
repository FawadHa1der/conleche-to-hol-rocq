"""Verify concrete source placement using bounded metadata and pure derivation.

Only the reviewed pure builder executes. Placed operational files are read as
source bytes; no operational module, provider, capture or proof executes.
"""
import ast
import copy
import datetime
import hashlib
import json
import math
import re
import sys
from pathlib import Path

I = Path(__file__).parent
Q = I.parent
E = Q.parent
C = E.parent
R = C.parent.parent
A = E / 'persistent-string-promotion-v13-g7-coherent-route-root-v1'
checked = {}
sizes = {}
checks = []
def digest(raw):
    return hashlib.sha256(raw).hexdigest()
def read(path, h=None, size=None):
    with Path(path).open('rb') as stream:
        raw = stream.read(16 * 2**20 + 1)
    actual = digest(raw)
    assert len(raw) <= 16 * 2**20 and (h is None or actual == h) and (size is None or len(raw) == size), str(path)
    assert str(path) not in checked or checked[str(path)] == actual
    checked[str(path)] = actual
    sizes[str(path)] = len(raw)
    return raw
def yes(label, value):
    assert value, label
    checks.append(label)
def strict(raw):
    def pairs(rows):
        out = {}
        for k, v in rows:
            assert k not in out
            out[k] = v
        return out
    def reject(value):
        raise AssertionError('nonfinite JSON token')
    def floating(value):
        value = float(value)
        assert math.isfinite(value)
        return value
    return json.loads(raw.decode('utf-8'), object_pairs_hook=pairs, parse_constant=reject, parse_float=floating)
def encoded(doc):
    return (json.dumps(doc, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()
def ref(path):
    return {'path': str(path), 'sha256': checked[str(path)]}

root_path = C / 'persistent-string-promotion-v13-g7-coherent-route-builder-root-source-review-v1.json'
root_raw = read(root_path, 'f8af40445fcffc6d04e186ffc353845fe763e67b6beeeaf09f6e7ab25680188d')
root = strict(root_raw)
generation_raw = read(A / 'generation.json', 'b9db2f3829c68602b3b97d4b02b131392dadbaadedbeb57ca334917fa1316a98', 5602)
generation = strict(generation_raw)
yes('root source review schema issuer and positive scope', root['schema'] == 'promotion_v13_g7_coherent_route_builder_root_source_review_v1' and root['issuer'] == 'root' and root['source_review_passed'] is True and root['blocking_findings'] == [] and root['all_four_held_bytes_rederived_exactly'] is True)
yes('root source review grants no placement runtime or combined authority', all(root[k] is False for k in ['actual_targets_written', 'canonical_source_clearance_issued', 'combined_source_sufficiency_passed', 'execution_authorization', 'runtime_admission', 'proof_acceptance', 'full_port_complete']))
yes('generation joins exact prior root source review', generation['schema'] == 'promotion_v13_g7_coherent_route_actual_source_generation_v1' and generation['issuer'] == 'root' and generation['builder_root_source_review'] == ref(root_path))
yes('generation grants no execution or combined source clearance', all(generation[k] is False for k in ['canonical_source_clearance_issued', 'combined_source_sufficiency_passed', 'full_capture_or_provider_or_proof_executed', 'output_source_modules_compiled_or_executed', 'execution_authorization', 'runtime_admission', 'proof_acceptance', 'full_port_complete']))
yes('generation count and bytes exact four751528', generation['actual_source_files_written'] == 4 and generation['actual_source_bytes_written'] == 751528)
loaded = {p: read(p, h) for p, h in root['checked_files'].items()}
yes('root map exactly20 bounded metadata leaves', len(loaded) == 20 == generation['source_review_metadata_files_rehashed'])
inputs = strict(loaded[root['placement_inputs']['path']])
peer = strict(loaded[root['independent_source_review']['path']])
yes('root generation and source API select exact builder', root['selected_builder'] == generation['selected_builder'] == inputs['selected_builder'] == {'path': str(Q / 'build.draft01.py'), 'sha256': '0a0a685ddc4fb03bfeb919e05afa5e5df6a548bbbe472aa969fc014527c8b372'})
yes('generation and root select exact placement inputs', generation['placement_inputs'] == root['placement_inputs'] == {'path': str(Q / 'placement-inputs.json'), 'sha256': 'c0932508e89326de7ad2c5c31dbeb53abb3e56a2142e30082de3f8b9580e6961'})
yes('root binds selected independent review with combined scope pending', root['independent_source_review'] == {'path': str(Q / 'independent-v1/review-v2.json'), 'sha256': '283af0a698d0077d8f3a6892cd9f7d26efaed09d6252c2d1dfe04c1756c862f3'} and peer['source_API_review_passed'] is True and peer['combined_source_sufficiency_passed'] is False and peer['blocking_findings'] == [])
metadata = {p: loaded[p] for p in inputs['input_metadata']}
yes('actual nine input byte descriptors agree across records', generation['input_metadata'] == inputs['input_metadata'] == {p: {'sha256': digest(b), 'bytes': len(b)} for p, b in metadata.items()} and len(metadata) == inputs['input_count'] == 9 and sum(map(len, metadata.values())) == inputs['input_bytes'] == 991739)

author_manifest = strict(loaded[str(Q / 'source-manifest.json')])
author_freeze = strict(loaded[str(Q / 'freeze.json')])
peer_manifest = strict(loaded[str(Q / 'independent-v1/source-manifest.json')])
peer_freeze = strict(loaded[str(Q / 'independent-v1/freeze.json')])
yes('author freeze binds exact author source manifest', author_freeze['source_manifest'] == ref(Q / 'source-manifest.json') and author_manifest['selected_builder'] == root['selected_builder'] and author_freeze['selected_builder'] == root['selected_builder'])
yes('peer freeze and manifest bind exact selected review and source', {k: peer_freeze['source_manifest'][k] for k in ['path', 'sha256']} == ref(Q / 'independent-v1/source-manifest.json') and peer_manifest['selected_review'] == peer_freeze['selected_review'] == root['independent_source_review'] and peer_freeze['selected_builder'] == peer['builder'])
yes('offline author and peer seals retain incomplete combined authority', author_freeze['combined_source_map_authority_complete'] is False and author_manifest['future_combined_map_sufficiency_and_old_review_scope_audit_pending'] is True and peer_freeze['combined_source_sufficiency_passed'] is peer_manifest['combined_source_sufficiency_passed'] is False)
expected_root_map = {p: row['sha256'] for p, row in inputs['input_metadata'].items()}
expected_root_map.update({inputs['selected_builder']['path']: inputs['selected_builder']['sha256'], root['placement_inputs']['path']: root['placement_inputs']['sha256'], root['independent_source_review']['path']: root['independent_source_review']['sha256']})
for p in [Q / 'source-manifest.json', Q / 'freeze.json', Q / 'independent-v1/source-manifest.json', Q / 'independent-v1/freeze.json']:
    expected_root_map[str(p)] = checked[str(p)]
expected_root_map.update({row['path']: row['sha256'] for row in inputs['held_outputs'].values()})
yes('root checked map is exact input/source/seal/held20 union', expected_root_map == root['checked_files'] and len(expected_root_map) == 20)

receipts = {n: strict(read(A / n)) for n in ['placement-tool-return.json', 'source-review-v2-tool-return.json', 'source-review-tool-return.json']}
python = '/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
for filename, script, chunk, code in [('placement-tool-return.json', 'place.py', '26ae4b', 0), ('source-review-v2-tool-return.json', 'review-v2.py', '3c6b16', 0), ('source-review-tool-return.json', 'review.py', 'f34cad', 1)]:
    receipt = receipts[filename]
    yes('retained actual receipt invocation and terminal: ' + script, receipt['tool'] == 'exec_command' and receipt['arguments']['cmd'] == python + ' -I -B verification/cloud/evidence/persistent-string-promotion-v13-g7-coherent-route-root-v1/' + script and receipt['arguments']['workdir'] == str(R) and receipt['result']['chunk_id'] == chunk and receipt['result']['exit_code'] == code and 'session_id' not in receipt['result'])
placed_terminal = strict(receipts['placement-tool-return.json']['result']['output'].encode())
yes('actual26ae4b stdout pins exact generation content', placed_terminal['source_generation'] == {'path': str(A / 'generation.json'), 'sha256': digest(generation_raw), 'bytes': len(generation_raw)} and placed_terminal['actual_source_files_written'] == 4 and placed_terminal['actual_source_bytes_written'] == 751528 and all(placed_terminal[k] is False for k in ['runtime_admission', 'proof_acceptance', 'full_port_complete']))
root_terminal = strict(receipts['source-review-v2-tool-return.json']['result']['output'].encode())
yes('actual3c6b16 stdout pins exact root clearance and20 rehashes', root_terminal['path'] == str(root_path) and root_terminal['sha256'] == digest(root_raw) and root_terminal['checked_pin_count'] == 20 and root_terminal['rederived_files'] == 4 and root_terminal['rederived_bytes'] == 751528 and root_terminal['actual_targets_written'] is root_terminal['runtime_admission'] is root_terminal['full_port_complete'] is False)
old_review_source = read(A / 'review.py')
new_review_source = read(A / 'review-v2.py')
before, after = b"'independent-v1/manifest.json'", b"'independent-v1/source-manifest.json'"
yes('retained root retry changes only missing manifest filename', old_review_source.count(before) == 1 and old_review_source.replace(before, after) == new_review_source and 'FileNotFoundError' in receipts['source-review-tool-return.json']['result']['output'] and '/independent-v1/manifest.json' in receipts['source-review-tool-return.json']['result']['output'])
place_source = read(A / 'place.py')
for name, source in [('placement', place_source), ('root review', new_review_source)]:
    compile_calls = [n for n in ast.walk(ast.parse(source)) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == 'compile']
    yes(name + ' retained source compiles only builder bytes', len(compile_calls) == 1 and isinstance(compile_calls[0].args[0], ast.Name) and compile_calls[0].args[0].id == 'builder')
yes('placement source exclusively writes returned files and two evidence records', "outputs = {p: save(Path(p), raw) for p, raw in derived['files'].items()}" in place_source.decode() and "save(O / 'pure-derivation.json', encoded(derived['report']))" in place_source.decode() and "save(O / 'generation.json', encoded(record))" in place_source.decode())
times = [datetime.datetime.fromisoformat(v) for v in [root['recorded_utc'], generation['started_utc'], generation['finished_utc']]]
yes('recorded review precedes placement start and finish in UTC', all(v.utcoffset() == datetime.timedelta(0) for v in times) and times[0] <= times[1] <= times[2])
derivation_ref = generation['pure_derivation']
derivation_raw = read(derivation_ref['path'], derivation_ref['sha256'], derivation_ref['bytes'])
derivation = strict(derivation_raw)
yes('generation pure report descriptor is exact retained9277 bytes', derivation_ref == {'path': str(A / 'pure-derivation.json'), 'sha256': 'fcfc21727c7dd5bbf57a3c6a4f5c5dd3d2801215d36a30a841aa799e74a3ca75', 'bytes': 9277})

guarded = False
forbidden = []
def audit(event, args):
    if guarded and (event == 'open' or event.startswith(('os.', 'subprocess.', 'socket.', 'ctypes.'))):
        forbidden.append(event)
        raise AssertionError('pure source builder attempted a side effect: ' + event)
sys.addaudithook(audit)
builder_source = loaded[inputs['selected_builder']['path']]
guarded = True
ns = {'__name__': 'independent_concrete_placement_pure_builder'}
exec(compile(builder_source, inputs['selected_builder']['path'], 'exec'), ns)
yes('builder fixed input domain exact observed metadata', {r['path']: r['sha256'] for r in ns['FIXED'].values()} == {p: row['sha256'] for p, row in inputs['input_metadata'].items()})
snapshot = dict(metadata)
derived = ns['build'](metadata)
yes('pure rederivation leaves supplied dictionary and bytes unchanged', metadata == snapshot)
yes('pure report matches retained entire report byte for byte', derived['report'] == derivation and encoded(derived['report']) == derivation_raw)
yes('pure files exactly four reviewed target keys and751528 bytes', set(derived['files']) == set(generation['actual_outputs']) == set(root['rederived_output_content']) and len(derived['files']) == 4 and sum(map(len, derived['files'].values())) == 751528)
yes('pure calls trigger no forbidden side-effect event', forbidden == [])
guarded = False

actual_sources = {}
for role, held in inputs['held_outputs'].items():
    path = held['proposed_target_path']
    actual = read(path, held['sha256'], held['bytes'])
    actual_sources[role] = {'path': path, 'sha256': digest(actual), 'bytes': len(actual)}
    yes('actual/held/pure byte equality: ' + role, actual == loaded[held['path']] == derived['files'][path])
    yes('generation/root/report exact output descriptor joins: ' + role, generation['actual_outputs'][path] == actual_sources[role] and root['rederived_output_content'][path] == {'sha256': held['sha256'], 'bytes': held['bytes']} and derivation['predicted_output_content'][role] == actual_sources[role])
yes('all actual source outputs sum to751528', sum(row['bytes'] for row in actual_sources.values()) == 751528)
actual_plan = strict(derived['files'][actual_sources['plan']['path']])
old_plan = strict(metadata[ns['FIXED']['old_plan']['path']])
expected_inputs = dict(old_plan['source_inputs'])
expected_inputs[actual_sources['helper']['path']] = actual_sources['helper']['sha256']
yes('placed plan has allold892 plus exact operationalhelper only', actual_plan['source_inputs'] == expected_inputs and len(old_plan['source_inputs']) == 892 and len(expected_inputs) == 893)
yes('placed plan all18 actual anchors null; readiness and authority false', len(actual_plan['actual_anchors']) == 18 and all(v is None for v in actual_plan['actual_anchors'].values()) and all(actual_plan[k] is False for k in ['ready', 'execution_authorization', 'compiler_launch_authorized', 'proof_acceptance', 'full_port_complete']))
yes('all future authority slots remain null in derivation', all(derivation[k] is None for k in ['actual_target_placement_record', 'canonical_helper_source_clearance', 'future_materializer_source_and_reviews']) and derivation['future_combined_root']['sha256'] is derivation['future_combined_peer']['sha256'] is None)
yes('derivation cannot become runtime authority after source placement', all(derivation[k] is False for k in ['future_combined_or_runtime_clearance_issued', 'provider_or_source_module_executed', 'execution_authorization', 'runtime_admission', 'proof_acceptance', 'full_port_complete']))
yes('five new repair provenance paths remain offline', len(derivation['offline_helper_clearance_provenance']) == 5 and all(ref['path'] not in actual_plan['source_inputs'] for ref in derivation['offline_helper_clearance_provenance'].values()))
read(Path(__file__))
concrete_pins = {row['path']: row['sha256'] for row in actual_sources.values()}
offline_pins = {p: h for p, h in checked.items() if p not in concrete_pins}
yes('active concrete checked map is exactly four placed source leaves', len(concrete_pins) == 4 and set(concrete_pins).isdisjoint(offline_pins) and concrete_pins | offline_pins == checked)
report = {
    'schema': 'promotion_v13_g7_concrete_route_placement_independent_review_v1',
    'source_placement_review_passed': True, 'blocking_findings': [],
    'builder': inputs['selected_builder'], 'builder_root_source_review': ref(root_path),
    'source_generation': {**ref(A / 'generation.json'), 'bytes': len(generation_raw)},
    'pure_derivation': derivation_ref, 'placement_inputs': root['placement_inputs'],
    'placement_tool_receipt': {**ref(A / 'placement-tool-return.json'), 'actual_chunk_id': '26ae4b', 'exit_code': 0},
    'root_review_tool_receipt': {**ref(A / 'source-review-v2-tool-return.json'), 'actual_chunk_id': '3c6b16', 'exit_code': 0},
    'retained_failed_root_review': {**ref(A / 'source-review-tool-return.json'), 'actual_chunk_id': 'f34cad', 'exit_code': 1, 'cause': 'Initial root review named independent-v1/manifest.json; selected retry changed only that literal to source-manifest.json.'},
    'input_metadata': inputs['input_metadata'], 'input_count': 9, 'input_bytes': 991739,
    'actual_source_outputs_read': actual_sources, 'actual_source_output_count': 4, 'actual_source_output_bytes': 751528,
    'all_actual_held_and_rederived_bytes_equal': True,
    'all_retained_pure_derivation_bytes_equal': True,
    'checks': checks, 'check_count': len(checks), 'checked_files': dict(sorted(concrete_pins.items())),
    'offline_audit_checked_files': dict(sorted(offline_pins.items())),
    'checked_files_scope': 'Exactly the four placed operational source contents. All builder, held, nine-input, root, generation, receipt and audit provenance is separate offline_audit_checked_files; it must not be recursively promoted into runtime selection.',
    'checked_metadata_byte_count': sum(sizes.values()),
    'audit_guard_events': forbidden,
    'observation_scope': 'Bounded source/metadata byte reads authenticate the four placed contents and retained receipt joins. No selected payloads were read or statted. Historical preservation is checked only for the pinned source/metadata leaves read here; no broader history rescan occurred.',
    'execution_scope': 'Only the selected pure builder executed. Root placement/review scripts were parsed, never invoked; actual helper/outer/guard bytes were read, never compiled or executed.',
    'combined_source_authority_scope': 'Source placement does not establish combined-source sufficiency. The901 component is not a complete combined root map; the separate original/current/historical authority audit remains required.',
    'actual_target_writes_by_this_review': False,
    'canonical_source_clearance_issued': False, 'combined_source_sufficiency_passed': False,
    'future_combined_clearance_issued': False, 'runtime_admission': False,
    'execution_authorization': False, 'proof_credit': False, 'proof_acceptance': False, 'full_port_complete': False,
}
raw = encoded(report)
with (I / 'review.json').open('xb') as stream:
    stream.write(raw)
print(json.dumps({'review_sha256': digest(raw), 'checks': len(checks), 'metadata_pins': len(checked), 'actual_source_bytes': 751528, 'source_placement_review_passed': True, 'combined_source_sufficiency_passed': False, 'full_port_complete': False}, sort_keys=True))
