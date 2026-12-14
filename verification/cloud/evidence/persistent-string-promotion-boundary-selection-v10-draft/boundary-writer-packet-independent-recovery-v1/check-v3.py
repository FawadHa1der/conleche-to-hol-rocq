"""Independent bounded source review; fictional metadata and held bytes only."""
import ast
import copy
import hashlib
import io
import json
import sys
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
E = R / 'verification/cloud/evidence'
D = E / 'persistent-string-promotion-boundary-selection-v10-draft'
H = D / 'boundary-writer-packet-source-v1'
HERE = Path(__file__).parent
SOURCE = H / 'build.draft02.py'
SOURCE_SHA = '94992ab45e7ee89abb1a6e048ae742625edb9df2ae19f8971a85a1e97e8a44da'
checks = []
checked = {}
rejections = []

def yes(value, label):
    assert value, label
    checks.append(label)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def read(path, expected):
    yes(path.suffix in {'.py', '.json', '.md', '.txt'}, 'named source/metadata extension ' + str(path))
    raw = path.read_bytes()
    yes(len(raw) <= 16 * 2**20, 'bounded source/metadata leaf ' + str(path))
    yes(sha(raw) == expected, 'exact frozen metadata/source SHA ' + str(path))
    checked[str(path)] = expected
    return raw

def put(metadata, path, value):
    raw = (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()
    metadata[str(path)] = raw
    return {'path': str(path), 'sha256': sha(raw)}

def reject(call, label, expected_text=None):
    try:
        call()
    except (ValueError, TypeError, KeyError, AssertionError) as error:
        if expected_text is not None:
            yes(expected_text in str(error), label + ' exact refusal class')
        checks.append(label)
        rejections.append({'case': label, 'exception': type(error).__name__, 'message': str(error)})
    else:
        raise AssertionError('unexpectedly accepted: ' + label)

def definitions(raw):
    text = raw.decode()
    return {n.name: ast.get_source_segment(text, n) for n in ast.parse(text).body
            if isinstance(n, (ast.FunctionDef, ast.ClassDef))}

def assignment(raw, name):
    nodes = [n.value for n in ast.parse(raw).body if isinstance(n, ast.Assign)
             and any(isinstance(t, ast.Name) and t.id == name for t in n.targets)]
    yes(len(nodes) == 1, 'one source assignment ' + name)
    return nodes[0]

source = read(SOURCE, SOURCE_SHA)
manifest = json.loads(read(H / 'manifest.json', '6e15531bf70197cbc90fb9384e676fec2b959e7325a5f9370a456386e3aed226'))
freeze = json.loads(read(H / 'freeze.json', '00b8c3db7a14f9d488045180dd5828ec8acdce2384ab33bb546a695cf0bd94b5'))
yes(manifest['file_count'] == len(manifest['files']) == 95, 'exact finite author manifest count')
for path, digest in manifest['files'].items():
    read(Path(path), digest)
yes(manifest['source'] == {'path': str(SOURCE), 'sha256': SOURCE_SHA}, 'manifest selects draft02')

fixture_path = H / 'test_build.draft03.py'
fixture_raw = read(fixture_path, '0b457af1add65d1f71078c93ce451c88f05f883b2f84f955dc679305e6a181df')
read(D / 'capture-packet-source-v1/test_build.py', '017d82e94aa53bcbaf113e9fce2d5303cb23c1f82253f601955045f2b3dcb1bf')
read(D / 'binding-source-v1/test_build_v2.py', 'bcdc6d18f06c33adc808db30a616b8db268a8c38a5ab7a880aa5ff5c6ff73c04')
marker = "\nboundary_files,boundary_report=ns['build_boundary'](boundary_parameters,metadata)"
yes(fixture_raw.decode().count(marker) == 1, 'one bounded fixture setup cut before boundary call and author checks/output')

# Reuse only the frozen fictional fixture construction; its old ancestry rows
# deliberately have invented lengths. An IO fence prevents all fixture writes.
fixture_reads = set()
original_io_open = io.open
def read_only_open(file, mode='r', *args, **kwargs):
    yes(mode in ('r', 'rb'), 'fixture read-only open mode')
    path = Path(file)
    yes(str(path) in checked and path.suffix in {'.py', '.json', '.md', '.txt'}, 'fixture opens only manifest-authenticated source/metadata including one exact external historical receipt')
    fixture_reads.add(str(path))
    return original_io_open(file, mode, *args, **kwargs)

# No consumer module is compiled for execution: ast.parse calls produce ASTs,
# but executing generated prepare/review/materialize/collector code is forbidden.
executed_code_files = set()
audit_active = True
def execution_fence(event, args):
    if audit_active and event == 'exec':
        filename = args[0].co_filename
        assert not any(filename.endswith('/' + name) for name in
                       ('prepare.py', 'review.py', 'materialize.py', 'materialize_boundary.py', 'collector.py', 'issue-capsule.py', 'confirm-boundary.py'))
        executed_code_files.add(filename)
sys.addaudithook(execution_fence)
io.open = read_only_open
fixture = {'__name__': '_independent_fictional_setup', '__file__': str(fixture_path)}
try:
    exec(compile(fixture_raw.decode().split(marker)[0], str(fixture_path) + '#setup-only', 'exec'), fixture)
finally:
    io.open = original_io_open

api = fixture['ns']
metadata = fixture['metadata']
wp = fixture['writer_parameters']
bp = fixture['boundary_parameters']
paths = fixture['paths']
ancestry = fixture['ancestry']
runtime_dependencies = fixture['runtime_dependencies']
yes(len(ancestry) == 251, 'exact ancestral map count')
yes(len(runtime_dependencies) == 4, 'exact four shared required runtime source dependencies')

# Public APIs receive no filesystem interface. Prohibit reads/writes during calls.
def no_io_open(*args, **kwargs):
    raise AssertionError('pure source API attempted filesystem I/O')
io.open = no_io_open
try:
    writer_files, writer_report = api['build_writer'](wp, metadata)
    boundary_files, boundary_report = api['build_boundary'](bp, metadata)
    yes(writer_files == api['build_writer'](wp, metadata)[0], 'writer API deterministic')
    yes(boundary_files == api['build_boundary'](bp, metadata)[0], 'boundary API deterministic')
    yes(len(writer_files) == 5 and len(boundary_files) == 4, 'five writer and four boundary byte buffers only')
    yes(all(type(raw) is bytes for raw in [*writer_files.values(), *boundary_files.values()]), 'immutable held byte buffers')
    for report in (writer_report, boundary_report):
        for key in ('execution_authorization', 'proof_acceptance', 'full_port_complete', 'actual_runtime_main_called', 'concrete_sources_placed', 'final_context_authority_issued'):
            yes(report[key] is False, 'held report false scope ' + key)

    writer = writer_files[paths['writer']['SELF']]
    boundary = boundary_files[paths['boundary']['SELF']]
    sources, required = api['source_tables'](boundary)
    old_sources, old_required = api['source_tables'](metadata[api['BASELINES']['boundary']['path']])
    for path, digest in ancestry.items():
        yes(required.get(path) == digest, 'ancestral runtime control preserved ' + path)
    yes(len(old_required) == 4, 'four old required controls')
    for path, digest in old_required.items():
        yes(required.get(path) == digest, 'old required control preserved ' + path)
    old_closure = json.loads(metadata[api['FIXED']['old_writer_closure']['path']])
    yes(len(old_closure['required_writer_root_checked_files']) == 88, '88 old writer checked pairs')
    yes(len(old_closure['fixed_source_control_pins']) == 6, 'six old writer fixed source controls')
    for group in ('required_writer_root_checked_files', 'fixed_source_control_pins'):
        for path, digest in old_closure[group].items():
            yes(ancestry.get(path) == required.get(path) == digest, 'complete old writer obligation preserved ' + path)

    expected_retargets = {
        'builder': fixture['known']['dependencies']['materializer'],
        'collector': api['FIXED']['collector'], 'scan_template': api['FIXED']['scan_template'],
        'preparation': {'path': fixture['capture']['CAPTURE'] + '/prepare.py', 'sha256': sha(fixture['capture_files'][fixture['capture']['CAPTURE'] + '/prepare.py'])},
        'preparation_template': {'path': fixture['capture']['CAPTURE'] + '/command-template.json', 'sha256': sha(fixture['capture_files'][fixture['capture']['CAPTURE'] + '/command-template.json'])},
        'preparation_contract': {'path': fixture['capture']['CAPTURE'] + '/terminal-collection-contract.json', 'sha256': sha(fixture['capture_files'][fixture['capture']['CAPTURE'] + '/terminal-collection-contract.json'])},
        'preparation_acceptance_contract': {'path': fixture['capture']['ACCEPTANCE_CONTRACT'], 'sha256': sha(fixture['capture_files'][fixture['capture']['ACCEPTANCE_CONTRACT']])},
        'summary_contract': fixture['downstream']['SUMMARY_SOURCE'], 'summary_policy': fixture['downstream']['POLICY'],
    }
    yes(len(sources) == 13, 'exact thirteen boundary source roles')
    for name, value in expected_retargets.items():
        yes(sources[name] == value, 'independently derived current source role ' + name)
    for name in old_sources.keys() - expected_retargets.keys():
        yes(sources[name] == old_sources[name], 'unretargeted source role exact ' + name)
    bootstrap_node = assignment(boundary, 'BOOTSTRAP_SOURCES')
    yes(isinstance(bootstrap_node, ast.Dict) and len(bootstrap_node.keys) == 3, 'exact three-row bootstrap AST')
    bootstrap = {}
    for key_node, hash_node in zip(bootstrap_node.keys, bootstrap_node.values):
        yes(isinstance(key_node, ast.Call) and isinstance(key_node.func, ast.Name) and key_node.func.id == 'str' and len(key_node.args) == 1 and not key_node.keywords, 'bootstrap path has sole str expression')
        path_node = key_node.args[0]
        yes(isinstance(path_node, ast.BinOp) and isinstance(path_node.op, ast.Div) and isinstance(path_node.left, ast.Name) and path_node.left.id in ('E', 'C') and isinstance(path_node.right, ast.Constant) and type(path_node.right.value) is str, 'bootstrap path exact fixed-base slash literal')
        base = E if path_node.left.id == 'E' else R / 'verification/cloud'
        bootstrap[str(base / path_node.right.value)] = ast.literal_eval(hash_node)
    yes(bootstrap == fixture['implementation']['bootstrap_sources'] and len(bootstrap) == 3, 'all three exact bootstrap pins inherited')
    implementation_map = {paths['boundary']['SELF']: sha(boundary), **{v['path']: v['sha256'] for v in sources.values()}, **bootstrap}
    yes(len(implementation_map) == 17 and boundary_report['required_runtime_implementation_pins'] == implementation_map, 'independently recomputed seventeen-member implementation union')
    for name in ('MAX_FILES', 'MAX_LEAF', 'MAX_TOTAL'):
        yes(ast.dump(assignment(writer, name), include_attributes=False) == ast.dump(assignment(metadata[api['BASELINES']['writer']['path']], name), include_attributes=False), 'writer resource bound unchanged ' + name)
    for role, candidate, excluded in [('writer', writer, {'main', 'compare_prepared'}), ('boundary', boundary, {'main', 'replay_preparation'})]:
        old_defs = definitions(metadata[api['BASELINES'][role]['path']])
        new_defs = definitions(candidate)
        for name in old_defs.keys() - excluded:
            yes(new_defs[name] == old_defs[name], 'byte-identical inherited ' + role + ' predicate ' + name)

    for role, files in (('writer', writer_files), ('boundary', boundary_files)):
        directory = str(Path(paths[role]['SELF']).parent)
        command = json.loads(files[directory + '/command-template.json'])
        old_command = json.loads(metadata[api['BASELINES'][role + '_command']['path']])
        key = 'root_request_path' if role == 'writer' else 'capsule_path'
        yes(command['argv'][:5] == old_command['argv'][:5], role + ' complete interpreter/loader bytes preserved')
        yes(command['argv'][5:8] == [paths[role]['SELF'], sha(files[paths[role]['SELF']]), sha(files[paths[role]['SELF']])] and command['argv'][8] is None, role + ' exact source handoff and NULL late hash')
        yes(all(command[k] == old_command[k] for k in old_command.keys() - {'argv', key}), role + ' all other command fields conserved')
        terminal = json.loads(files[directory + '/terminal-collection-contract.json'])
        old_terminal = json.loads(metadata[api['BASELINES'][role + '_terminal']['path']])
        yes(all(terminal[k] == old_terminal[k] for k in old_terminal.keys() - {'collection_path', 'outcome_path'}), role + ' terminal frame unchanged')
        yes(len(terminal['collection_fields']) == 11, role + ' full eleven terminal fields')
    wd = str(Path(paths['writer']['SELF']).parent)
    bd = str(Path(paths['boundary']['SELF']).parent)
    request = json.loads(writer_files[wd + '/root-request-template.json'])
    old_request = json.loads(metadata[api['BASELINES']['writer_request']['path']])
    yes(len(request) == 15 and all(request[k] == old_request[k] for k in request.keys() - {'source'}), 'writer exact fifteen inert fields with source-only delta')
    for key in ('issued_utc', 'root_source_review', 'capsule', 'independent_boundary_review', 'preparation_root_acceptance', 'boundary_root_acceptance'):
        yes(request[key] is None, 'writer NULL late control ' + key)
    yes(writer_files[wd + '/guard-command-template.json'] == metadata[api['FIXED']['guard_template']['path']], 'exact reviewed current guard template bytes')
    capsule = json.loads(boundary_files[bd + '/capsule-template.json'])
    descriptors = {k: v for k, v in capsule.items() if type(v) is dict and set(v) == {'path', 'sha256'}}
    yes(len(capsule) == 20 and len(descriptors) == 11, 'capsule twenty fields and eleven descriptors')
    yes({k for k, v in descriptors.items() if v['sha256'] is not None} == {'source', 'original_binding'}, 'only source and binding hashes fixed')
    yes(capsule['source'] == {'path': paths['boundary']['SELF'], 'sha256': sha(boundary)} and capsule['original_binding'] == bp['binding'], 'exact two fixed capsule descriptors')
    for key in descriptors.keys() - {'source', 'original_binding'}:
        yes(descriptors[key]['sha256'] is None, 'preserved capsule NULL late hash ' + key)
    yes(capsule['input_refs'] == {} and capsule['recorded_utc'] is None and capsule['actual_review_authorized'] is False, 'unissued capsule input map and authority')
    yes(boundary_report['later_context_finalization_required'] == {'writer_post_root_source_review': None, 'writer_issuer_root_source_review': None} and boundary_report['later_context_finalization_is_mandatory_before_authority_issuance'] is True, 'post/issuer context authority explicitly unresolved')

    # Independently remove every demanded output/dependency pair, with each
    # fictional review re-encoded and rehashed to reach semantic validation.
    for role, key in (('capture', 'capture_root_review'), ('writer', 'writer_root_review')):
        root = json.loads(metadata[bp[key]['path']])
        yes(len(root['checked_files']) == (10 if role == 'capture' else 9), role + ' complete source-root fixture map')
        for path in root['checked_files']:
            changed = copy.deepcopy(root); del changed['checked_files'][path]
            bad = dict(metadata); params = copy.deepcopy(bp); params[key] = put(bad, bp[key]['path'], changed)
            reject(lambda params=params, bad=bad: api['build_boundary'](params, bad), role + ' missing required checked pair ' + path, 'complete exact source controls')
        for flag in ('execution_authorization', 'proof_acceptance', 'full_port_complete'):
            changed = copy.deepcopy(root); changed[flag] = True
            bad = dict(metadata); params = copy.deepcopy(bp); params[key] = put(bad, bp[key]['path'], changed)
            reject(lambda params=params, bad=bad: api['build_boundary'](params, bad), role + ' positive source-root authority ' + flag, 'source-only root scope')
        changed = copy.deepcopy(root); changed['issuer'] = 'not-root'
        bad = dict(metadata); params = copy.deepcopy(bp); params[key] = put(bad, bp[key]['path'], changed)
        reject(lambda params=params, bad=bad: api['build_boundary'](params, bad), role + ' non-root source issuer', 'current passed root source')

    # All distinct future artifact and directory cycle classes, not just SELF.
    forbidden = [paths['boundary'][key] for key in ('SELF', 'ROOT_REVIEW', 'CAPSULE', 'REPORT', 'GATE')]
    forbidden += [paths['writer'][key] for key in ('REQUEST', 'BOUNDARY_ACCEPTANCE')]
    forbidden += [paths['boundary']['HERE'] + '/nested/future.json', paths['boundary']['OUT'] + '/nested/future.json', paths['writer']['ATTEMPT'] + '/nested/future.json', str(Path(paths['writer']['BOUNDARY_COLLECTION']).parent) + '/nested/future.json']
    for path in forbidden:
        changed = copy.deepcopy(fixture['writer_root']); changed['checked_files'][path] = '0' * 64
        bad = dict(metadata); params = copy.deepcopy(bp); params['writer_root_review'] = put(bad, bp['writer_root_review']['path'], changed)
        reject(lambda params=params, bad=bad: api['build_boundary'](params, bad), 'static future source/output cycle ' + path, 'no future boundary/writer output or self-hash cycle')
    changed = copy.deepcopy(fixture['writer_root'])
    old_path = next(iter(ancestry)); changed['checked_files'][old_path] = '0' * 64
    bad = dict(metadata); params = copy.deepcopy(bp); params['writer_root_review'] = put(bad, bp['writer_root_review']['path'], changed)
    reject(lambda: api['build_boundary'](params, bad), 'conflicting current map cannot replace ancestry', 'exact control conflict')
    changed = copy.deepcopy(fixture['writer_root'])
    nested_path = paths['boundary']['ROOT_REVIEW']
    changed['offline_audit'] = {'checked_files': {nested_path: '0' * 64}}
    bad = dict(metadata); params = copy.deepcopy(bp); params['writer_root_review'] = put(bad, bp['writer_root_review']['path'], changed)
    _, shallow_report = api['build_boundary'](params, bad)
    yes(nested_path not in shallow_report['complete_current_static_control_pins'], 'nested offline fields are not recursively expanded')

    # Rebuild a fully authenticated fictional input chain with one ancestral
    # declaration removed. No leaf payload or real observation is touched.
    prior = fixture['prior']
    removed = next(path for path in ancestry if path not in prior['pins'])
    modified_pins = dict(fixture['pins']); del modified_pins[removed]
    rows = copy.deepcopy(fixture['rows']); del rows[removed]
    decl = copy.deepcopy(fixture['decl']); decl.update(input_refs=dict(sorted(modified_pins.items())), file_count=len(modified_pins))
    census = copy.deepcopy(fixture['census']); total = largest = envelope = 0
    for path in sorted(modified_pins):
        size = rows[path]['size']; envelope = max(envelope, total + 2 * size); total += size; largest = max(largest, size)
    census.update(rows=rows, file_count=len(modified_pins), physical_bytes=total, largest_leaf_bytes=largest, sorted_first_pass_chunks_plus_join_raw_upper_envelope_bytes=envelope)
    bad = dict(metadata)
    dr = put(bad, fixture['decl_ref']['path'], decl); cr = put(bad, fixture['census_ref']['path'], census)
    provenance = copy.deepcopy(fixture['provenance']); provenance['outputs'].update({'declaration.json': dr, 'stat-census.json': cr})
    pr = put(bad, fixture['provenance_ref']['path'], provenance)
    obs = copy.deepcopy(fixture['obs']); obs.update(declaration=dr, stat_census=cr, provenance=pr, input_count=len(modified_pins), physical_bytes_stat_only=total)
    for ref in (dr, cr, pr): obs['checked_files'][ref['path']] = ref['sha256']
    ob = put(bad, fixture['obs_ref']['path'], obs)
    binding_parameters = copy.deepcopy(fixture['binding_parameters']); binding_parameters['source_observation'] = ob
    binding_raw, history_raw, _ = fixture['binder']['build_records'](binding_parameters, bad)
    params = copy.deepcopy(wp); params['source_observation'] = ob
    for key, raw in (('binding', binding_raw), ('selected_history', history_raw)):
        bad[params[key]['path']] = raw; params[key] = {'path': params[key]['path'], 'sha256': sha(raw)}
    reject(lambda: api['build_writer'](params, bad), 'fully rehashed original selection missing one ancestor', 'all251 ancestral controls retained')
finally:
    io.open = original_io_open
    audit_active = False

yes(not fixture['F'].exists(), 'fictional metadata directory remains absent')
for node in ast.walk(ast.parse(source)):
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
        yes(node.func.attr not in {'read_bytes', 'read_text', 'open', 'write', 'stat', 'lstat', 'main', 'now', 'create_owner', 'make_provider', 'build_records'}, 'selected wrapper has no operational/I/O attribute ' + node.func.attr)
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
        yes(node.func.id not in {'open', 'main'}, 'selected wrapper has no operational/I/O builtin ' + node.func.id)

report = {
    'schema': 'promotion_v13_boundary_writer_packet_independent_source_review_v1',
    'issuer': 'independent-source-review-agent',
    'source': {'path': str(SOURCE), 'sha256': SOURCE_SHA},
    'source_review_passed': True,
    'blocking_findings': [],
    'resolved_draft01_finding': 'Capture and writer roots omitted four runtime source dependencies; selected draft02 rejects all independently rehashed missing pairs.',
    'check_count': len(checks), 'checks': checks, 'semantic_rejections': rejections,
    'checked_files': dict(sorted(checked.items())),
    'author_manifest_file_count': 95,
    'fixture_provenance': 'Frozen author setup reused only for fictional metadata construction; independent output equations, retained predicates and mutations run here.',
    'recovery_reviewer': '/root/boundary_wrapper_recovery',
    'reused_unfinished_independent_checker': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v10-draft/boundary-writer-packet-independent-v1/check.py', 'sha256': '0e5f21a6ab9fc54d319b4b6df2bcdc9c6153290946f1c4f746a5107ffea3b464'},
    'selected_wrapper_author_test_suite_executed': False,
    'nested_frozen_binding_author_fixture_checks_executed': True,
    'nested_author_fixture_assertions_not_counted_as_independent_checks': True,
    'fictional_selected_count': len(fixture['pins']),
    'fictional_ancestral_new_rows_have_invented_one_byte_lengths': True,
    'fixture_source_metadata_read_paths': sorted(fixture_reads),
    'executed_pure_source_code_filenames': sorted(executed_code_files),
    'writer_held_source': writer_report['source'], 'boundary_held_source': boundary_report['source'],
    'required_ancestry_count': 251, 'preserved_old_control_count': 4,
    'implementation_union_count': 17, 'capture_root_map_count': 10, 'writer_root_map_count': 9,
    'final_post_and_issuer_context_authority_still_required': True,
    'actual_selected_payload_contents_read': False,
    'actual_consumer_or_issuer_main_executed': False,
    'held_output_buffers_written': False,
    'runtime_admission': False, 'execution_authorization': False,
    'proof_acceptance': False, 'full_port_complete': False,
}
raw = (json.dumps(report, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()
with (HERE / 'review.json').open('xb') as stream:
    stream.write(raw)
print(json.dumps({'review': str(HERE / 'review.json'), 'sha256': sha(raw), 'checks': len(checks), 'semantic_rejections': len(rejections), 'runtime_main_executed': False, 'held_buffers_written': False}, sort_keys=True))
