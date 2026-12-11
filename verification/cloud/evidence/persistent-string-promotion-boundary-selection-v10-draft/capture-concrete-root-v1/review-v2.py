"""Root review of concrete capture bytes; no runtime source or issuer is run."""
import ast
import datetime
import hashlib
import json
import sys
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
D = E / 'persistent-string-promotion-boundary-selection-v10-draft'
O = Path(__file__).parent
P = D / 'capture-concrete-independent-v1'
G = D / 'capture-packet-generation-v1'
H = E / 'persistent-string-promotion-boundary-preparation-source-v9'
EXTERNAL = {'/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1/20261210T193131-f8900a0be951401b86b5876538ddcc53/receipt.json': '44dd063a918cc1e5935c83691cf2aff100ac5c40d34c3f5d51041d56856aafb9'}
buffers = {}
checked = {}


def raw(p, expected=None):
    p = Path(p)
    assert p.is_relative_to(C) or (str(p) in EXTERNAL and expected == EXTERNAL[str(p)])
    assert p.is_file() and not p.is_symlink()
    b = p.read_bytes()
    assert len(b) <= 32 * 2**20
    h = hashlib.sha256(b).hexdigest()
    assert expected is None or h == expected, str(p)
    assert str(p) not in checked or checked[str(p)] == h
    checked[str(p)] = h
    buffers[str(p)] = b
    return b


def doc(p, expected=None):
    return json.loads(raw(p, expected))


def ref(p):
    return {'path': str(p), 'sha256': checked[str(p)]}


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()


def save(p, value):
    b = encode(value)
    with p.open('xb') as f:
        f.write(b)
    return {'path': str(p), 'sha256': hashlib.sha256(b).hexdigest()}


assert sys.flags.isolated and sys.dont_write_bytecode
peer = doc(P / 'review.json', '633c4cf6ea213d9dfbe5f26c2c413aad771fa4d2505b8be05aeba6993a67f5cb')
assert peer['source_review_passed'] is True and peer['blocking_findings'] == []
assert peer['rederivation_check_count'] == 321
for k in ('execution_authorization', 'runtime_admission', 'proof_acceptance', 'full_port_complete'):
    assert peer[k] is False
manifest = doc(P / 'manifest.json', 'bc9b90ec9e3030269aa03629071286c8201f2e2a46991752388049aad0477619')
assert manifest['file_count'] == len(manifest['files']) == 75
for p, h in manifest['files'].items():
    raw(p, h)
assert sum(len(buffers[p]) for p in manifest['files']) == manifest['bytes']
doc(P / 'freeze.json', '770df77a12c6fab40b4fb67366a43563522aa380dd99c20c9e84fd33c40f6f33')
for p, h in peer['offline_checked_files'].items():
    raw(p, h)
derivation = doc(peer['exact_six_output_rederivation']['path'], peer['exact_six_output_rederivation']['sha256'])
reader = doc(peer['capture_issuer_reader_analysis']['path'], peer['capture_issuer_reader_analysis']['sha256'])
boundary = doc(peer['boundary_materializer_reader_analysis']['path'], peer['boundary_materializer_reader_analysis']['sha256'])
runtime = peer['proposed_runtime_checked_files']
assert runtime == derivation['proposed_runtime_checked_files'] == reader['recommended_complete_operational_capture_root_checked_files'] == boundary['candidate_runtime_source_map']
assert len(runtime) == 10
assert all(runtime.get(p) == h for p, h in reader['strict_reader_required_checked_files_subset'].items())
assert len(reader['strict_reader_required_checked_files_subset']) == 7
assert boundary['existing_mat_source_review_map_count_already_in_SC'] == 30
assert boundary['binding_and_history_must_enter_later_actual_acceptance_map_and_U'] is True
assert boundary['all_explicit_selected_map_authorities_remain_whole'] is True
assert boundary['static_check_count'] == 65

generation = doc(G / 'source-generation.json', '908680e5e0aa73e14fb7458566af2844f861f7a30def833fef4823223e2864ff')
params = doc(G / 'parameters.json', generation['parameters']['sha256'])
conservation = doc(G / 'pure-conservation.json', generation['pure_conservation']['sha256'])
for p, h in generation['checked_source_metadata'].items():
    raw(p, h)
source = generation['source']
assert source['sha256'] == '39fba8d1d8358ec4d28ea47c0f87941eb549a281ca401d2d36d3683b7ebcc6c9'
wrapper_root = doc(generation['root_source_review']['path'], generation['root_source_review']['sha256'])
assert wrapper_root['source_review_passed'] is True and wrapper_root['blocking_findings'] == []
assert wrapper_root['source'] == source
namespace = {'__name__': '_root_reviewed_pure_capture_packet', '__file__': source['path']}
exec(compile(raw(source['path'], source['sha256']), source['path'], 'exec', dont_inherit=True, optimize=0), namespace)
files, reproduced = namespace['build_packet'](params, buffers)
assert encode(reproduced) == encode(conservation)
expected = {str(H / p) for p in ('prepare.py', 'command-template.json', 'root-request-template.json', 'terminal-collection-contract.json', 'acceptance/confirm-preparation.candidate.py')}
expected.add(str(E / 'persistent-string-promotion-boundary-preparation-acceptance-contract-v10.json'))
assert set(files) == set(generation['outputs']) == expected and len(files) == 6
for p, b in files.items():
    output = generation['outputs'][p]
    assert output['path'] == p and output['bytes'] == len(b)
    assert b == raw(p, output['sha256'])
    assert runtime[p] == output['sha256']
assert sum(map(len, files.values())) == 47751
assert sum(len(raw(p, h)) for p, h in runtime.items()) == 4200380
assert generation['six_source_and_inert_template_files_written'] is True
assert generation['operational_request_or_acceptance_issued'] is False
assert generation['preparation_or_provider_or_runtime_main_called'] is False
for k in ('actual_runtime_main_called', 'binding_or_history_generation_called', 'actual_preparation_accepted', 'execution_authorization', 'proof_acceptance', 'full_port_complete'):
    assert conservation[k] is False
for k in ('exact_baseline_interpreter_loader_preserved', 'full11_terminal_contract_preserved', 'late_runner_review_sha_and_issued_time_still_null', 'actual_command_request_and_request_hash_still_null'):
    assert conservation[k] is True
tool_collection = doc(G / 'tool-return.json')
assert tool_collection['tool'] == 'exec_command'
tool_return = tool_collection['result']
assert tool_return['exit_code'] == 0 and tool_return['chunk_id'] == '6cdd78'
assert json.loads(tool_return['output'])['outputs'] == generation['outputs']

request = json.loads(files[str(H / 'root-request-template.json')])
command = json.loads(files[str(H / 'command-template.json')])
terminal = json.loads(files[str(H / 'terminal-collection-contract.json')])
acceptance = json.loads(files[str(E / 'persistent-string-promotion-boundary-preparation-acceptance-contract-v10.json')])
future_root = C / 'persistent-string-promotion-boundary-preparation-root-source-review-v9.json'
assert len(request) == 10 and request['issued_utc'] is None
assert request['runner_root_source_review'] == {'path': str(future_root), 'sha256': None}
assert len(command['argv']) == 9 and command['argv'][-1] is None
assert command['argv'][5] == str(H / 'prepare.py')
assert command['argv'][6] == command['argv'][7] == runtime[str(H / 'prepare.py')]
assert len(terminal['collection_fields']) == 11 and len(acceptance['exact_fields']) == 24
direct = peer['separate_required_runtime_data_inputs']
assert direct == derivation['separate_direct_authenticated_runtime_inputs'] == boundary['separate_required_runtime_inputs']
assert direct == {params[k]['path']: params[k]['sha256'] for k in ('binding', 'selected_history')}
assert sum(len(raw(p, h)) for p, h in direct.items()) == 3377761
binding = doc(params['binding']['path'], params['binding']['sha256'])
assert len(binding['input_refs']) == 15714
assert all(binding['input_refs'].get(p) == h for p, h in runtime.items() if p not in expected)
assert not (set(expected) & set(binding['input_refs']))
for p in (H / 'prepare.py', H / 'acceptance/confirm-preparation.candidate.py'):
    ast.parse(buffers[str(p)], filename=str(p))
capture_text = buffers[str(H / 'prepare.py')].decode()
assert "runner_review=strict_json(metadata_read(request['runner_root_source_review']))" in capture_text
assert "binding_raw=metadata_read(request['binding'])" in capture_text
assert "source_review(runner_review,{str(SELF):source_sha,str(MATERIALIZER):MATERIALIZER_SHA,str(MATERIALIZER_REVIEW):MATERIALIZER_REVIEW_SHA,HISTORICAL_SUMMARY_SOURCE['path']:HISTORICAL_SUMMARY_SOURCE['sha256'],HISTORICAL_SUMMARY_POLICY['path']:HISTORICAL_SUMMARY_POLICY['sha256']}" in capture_text
assert "all(value['checked_files'].get(p)==d for p,d in pins.items())" in capture_text
raw(Path(__file__))
stamp = datetime.datetime.now(datetime.timezone.utc).isoformat()
audit = {'schema': 'promotion_v13_capture_concrete_root_offline_review_v1', 'issuer': 'root', 'recorded_utc': stamp,
         'checked_files': dict(sorted(checked.items())), 'independent_source_review': ref(P / 'review.json'),
         'source_generation': ref(G / 'source-generation.json'), 'source_review_passed': True, 'blocking_findings': [],
         'all_six_generated_bytes_and_conservation_reproduced': True, 'independent_rederivation_checks': 321,
         'capture_and_boundary_reader_inventories_checked': True, 'runtime_map': runtime,
         'separate_required_runtime_data_inputs': direct,
         'map_scope': 'Offline audit provenance. Runtime source clearance is the explicit ten-leaf map; separate direct runtime inputs and all named authority maps remain mandatory in final U.',
         'runtime_source_or_issuer_executed': False, 'runtime_admission': False, 'execution_authorization': False,
         'proof_acceptance': False, 'full_port_complete': False}
audit_ref = save(O / 'offline-review.json', audit)
record = {'schema': 'persistent_string_promotion_boundary_preparation_root_source_review_v9', 'issuer': 'root',
          'recorded_utc': stamp, 'source_review_passed': True, 'blocking_findings': [],
          'checked_files': dict(sorted(runtime.items())), 'source': ref(H / 'prepare.py'),
          'command_template': ref(H / 'command-template.json'),
          'acceptance_helper': ref(H / 'acceptance/confirm-preparation.candidate.py'),
          'independent_source_review': ref(P / 'review.json'), 'offline_root_source_review': audit_ref,
          'exact_six_file_pure_rederivation_passed': True, 'exact_loader_to_main_arguments_verified': True,
          'full11_terminal_and_closed24_acceptance_contracts_preserved': True,
          'separate_required_runtime_data_inputs': direct,
          'later_U_obligations': 'Retain both direct binding/history inputs, the entire actual preparation acceptance checked map, all explicitly selected shallow source maps and finite control directories. This ten-leaf source map does not replace those obligations.',
          'checked_files_scope': 'All six generated capture source/templates plus MAT source/root and summary source/policy; offline authorship provenance is separately bound.',
          'expected_input_count': 15714, 'expected_input_bytes': 1879111469,
          'count_cap': 16384, 'unchanged_total_byte_cap': 2147483648, 'unchanged_leaf_byte_cap': 268435456,
          'all_writers_must_be_quiescent_during_actual_reads': True,
          'actual_capture_performed': False, 'actual_full_preparation_accepted': False,
          'concrete_request_issuer_review_still_required': True, 'final_physical_and_phase_admission_passed': False,
          'compiler_launch_authorized': False, 'execution_authorization': False, 'proof_acceptance': False,
          'full_port_complete': False}
root_ref = save(future_root, record)
print(json.dumps({'root_source_review': root_ref, 'offline_root_review': audit_ref,
                  'offline_source_metadata_count': len(checked), 'runtime_checked_files': len(runtime),
                  'concrete_sources_reproduced': len(files), 'runtime_admission': False,
                  'full_port_complete': False}, sort_keys=True))
