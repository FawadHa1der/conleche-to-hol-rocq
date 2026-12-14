"""Bounded metadata-only one-key candidate and regression evidence.

Does not import the operational module, invoke a provider, read an archive or
payload, execute a capture/proof/issuer, or write canonical/actual targets.
"""
import ast
import copy
import difflib
import hashlib
import json
from pathlib import Path

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
EVIDENCE = CLOUD / 'evidence'
OUT = EVIDENCE / 'persistent-string-promotion-v13-g7-anchor-key-repair-source-v1'
SOURCE = EVIDENCE / 'persistent-string-promotion-recovery-gate-source-v13/recovery_operational_v13.py'
SOURCE_SHA = 'e9c7341963134cadde79b32db7d5b793f3361e2fae1c294004fe6cdbad8db588'
CANDIDATE_SHA = 'ce4f8d19603a8aebec602285b1224641dd70be29910693455839c80b878005bd'
POLICY = EVIDENCE / 'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json'
POLICY_SHA = 'de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43'
FUNCTION = 'v13_generation7_template_argv'
OLD = b"V13_G7_ANCHORS['source_root']"
NEW = b"V13_G7_ANCHORS['root_source']"
checks = []
rejections = []
checked = {}


def check(value, label):
    if not value:
        raise AssertionError(label)
    checks.append(label)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def strict(raw):
    def pairs(items):
        result = {}
        for k, v in items:
            if k in result:
                raise ValueError('duplicate JSON key')
            result[k] = v
        return result
    def constant(_):
        raise ValueError('nonfinite JSON')
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=constant)


def read(path, expected, cap=16 * 2**20):
    path = str(path)
    with open(path, 'rb') as stream:
        raw = stream.read(cap + 1)
    check(len(raw) <= cap, 'bounded metadata: ' + path)
    check(sha(raw) == expected, 'authenticated metadata: ' + path)
    if path in checked:
        check(checked[path] == {'sha256': expected, 'bytes': len(raw)}, 'consistent repeated metadata pin')
    checked[path] = {'sha256': expected, 'bytes': len(raw)}
    return raw


def write(name, raw):
    with (OUT / name).open('xb') as stream:
        stream.write(raw)


def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()


def assignments(tree):
    return {n.targets[0].id: n.value for n in tree.body
            if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name)}


base = read(SOURCE, SOURCE_SHA, 2**20)
check(len(base) == 208248 and base.count(OLD) == 1, 'exact original source size and sole erroneous lookup')
candidate = base.replace(OLD, NEW)
check(len(candidate) == len(base) and sha(candidate) == CANDIDATE_SHA, 'exact same-size one-key candidate')
offset = base.index(OLD)
check(candidate[:offset] == base[:offset] and candidate[offset + len(NEW):] == base[offset + len(OLD):], 'all bytes outside sole lookup unchanged')
before, after = ast.parse(base), ast.parse(candidate)
changed = copy.deepcopy(before)
changes = []
for node in ast.walk(changed):
    if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name) and node.value.id == 'V13_G7_ANCHORS' and isinstance(node.slice, ast.Constant) and node.slice.value == 'source_root':
        changes.append(node.lineno)
        node.slice.value = 'root_source'
check(changes == [2196] and ast.dump(changed, include_attributes=True) == ast.dump(after, include_attributes=True), 'entire AST differs only in line2196 dictionary-key value')
check(candidate.count(b"'archive87576.source_root_checked'") == base.count(b"'archive87576.source_root_checked'") == 1, 'root operation tag conserved')
compile(after, '<candidate-parse-only>', 'exec')
check(True, 'candidate full source compiles without execution')

domains = {}
for name, value in assignments(before).items():
    if name.endswith('_ANCHORS') and isinstance(value, ast.Dict):
        domains[name] = set(ast.literal_eval(key) for key in value.keys)
literal_accesses = []
dynamic_accesses = []
parents = {child: parent for parent in ast.walk(before) for child in ast.iter_child_nodes(parent)}
for node in ast.walk(before):
    if not (isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name) and node.value.id in domains):
        continue
    name = node.value.id
    if isinstance(node.slice, ast.Constant):
        literal_accesses.append({'dictionary': name, 'line': node.lineno, 'key': node.slice.value, 'declared': node.slice.value in domains[name]})
        continue
    check(isinstance(node.slice, ast.Name), 'dynamic anchor subscript is a named loop variable')
    parent = node
    while parent in parents:
        parent = parents[parent]
        if isinstance(parent, ast.For) and isinstance(parent.target, ast.Name) and parent.target.id == node.slice.id:
            break
    check(isinstance(parent, ast.For), 'dynamic anchor access has enclosing loop')
    domain = ast.literal_eval(parent.iter)
    check(type(domain) is tuple and all(type(key) is str and key in domains[name] for key in domain), 'finite loop anchor keys all declared')
    dynamic_accesses.append({'dictionary': name, 'line': node.lineno, 'loop_line': parent.lineno, 'keys': list(domain)})
invalid = [row for row in literal_accesses if not row['declared']]
check(len(domains) == 6 and len(literal_accesses) == 112 and len(dynamic_accesses) == 6, 'adjacent six-map static survey is complete within named dictionaries')
check(invalid == [{'dictionary': 'V13_G7_ANCHORS', 'line': 2196, 'key': 'source_root', 'declared': False}], 'only invalid literal anchor key is repaired key')
check(all(node.slice.value in domains[node.value.id] for node in ast.walk(after) if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name) and node.value.id in domains and isinstance(node.slice, ast.Constant)), 'candidate has no undefined literal named-anchor access')

values = assignments(before)
anchors = ast.literal_eval(values['V13_G7_ANCHORS'])
constants = {name: ast.literal_eval(values[name]) for name in ('ROOT', 'PYTHON', 'V13_G7_COLLECTION_SCHEMA', 'V13_G7_OUTCOME_SCHEMA')}
constants['V13_G7_ANCHORS'] = anchors
buffers = {anchors[name]['path']: read(anchors[name]['path'], anchors[name]['sha256']) for name in ('template', 'loader', 'root_source', 'source_peer')}
docs = {name: strict(buffers[anchors[name]['path']]) for name in ('template', 'root_source', 'source_peer')}
policy = strict(read(POLICY, POLICY_SHA))
contexts = policy['G7']['map_contexts']
check(type(contexts) is list, 'G7 map contexts use fixed list schema')
map_rows = []
for name, tag, count, map_sha in (
        ('root_source', 'archive87576.source_root_checked', 3214, '51ed41d0d6efd65359ca6a5a5e42154a9f144ffe7e45c4ae895c14344d9e3efe'),
        ('source_peer', 'archive87576.source_peer_checked', 214, '49de80770db90b9aeb0b75c47b66f2f92aaef49c5873d15ab28558d06d7b369d')):
    rows = [row for row in contexts if row['operation_tag'] == tag]
    check(len(rows) == 1, 'one fixed policy context for ' + tag)
    row = rows[0]
    actual_sha = sha(json.dumps(docs[name]['checked_files'], sort_keys=True, separators=(',', ':'), allow_nan=False).encode())
    check(len(docs[name]['checked_files']) == count and actual_sha == map_sha, 'complete authenticated checked map: ' + tag)
    check(row['source_record'] == anchors[name] and row['source_field'] == 'checked_files' and row['logical_map_entry_count'] == count and row['logical_map_canonical_sha256'] == map_sha, 'fixed policy binds exact descriptor/tag/full map: ' + tag)
    map_rows.append({'tag': tag, 'source_ref': anchors[name], 'entry_count': count, 'canonical_sha256': map_sha})


class Inputs:
    def __init__(self, mutations=None):
        self.mutations = mutations or {}
        self.reads = []
        self.returned_docs = {}
    def raw(self, ref):
        check(ref in [anchors[name] for name in ('template', 'loader', 'root_source', 'source_peer')], 'extracted helper asks only authenticated four metadata leaves')
        self.reads.append(ref['path'])
        raw = buffers[ref['path']]
        check(sha(raw) == ref['sha256'], 'extracted helper metadata bytes match requested hash')
        return raw
    def doc(self, ref):
        doc = strict(self.raw(ref))
        if ref['path'] in self.mutations:
            self.mutations[ref['path']](doc)
        self.returned_docs[ref['path']] = doc
        return doc


def extracted(tree, spy):
    names = {'need', 'exact', 'same', 'flags', FUNCTION}
    selected = [copy.deepcopy(node) for node in tree.body if isinstance(node, ast.FunctionDef) and node.name in names]
    check({node.name for node in selected} == names and len(selected) == 5, 'only target helper and four pure dependencies extracted')
    namespace = dict(constants)
    namespace['v13_representation_checked_map'] = spy
    namespace['__builtins__'] = {name: value for name, value in {'ValueError': ValueError, 'type': type, 'str': str, 'dict': dict, 'set': set, 'list': list, 'all': all, 'zip': zip, 'len': len}.items()}
    exec(compile(ast.Module(body=selected, type_ignores=[]), '<isolated-helper-only>', 'exec'), namespace)
    return namespace[FUNCTION]


calls = []
def spy(*args):
    calls.append(args)

old_function = extracted(before, spy)
new_function = extracted(after, spy)
legacy, history, provider_marker = object(), object(), object()
old_inputs = Inputs()
try:
    old_function(old_inputs, legacy, history, representation_provider=provider_marker)
except KeyError as exc:
    check(exc.args == ('source_root',), 'old extracted helper reproduces exact KeyError')
else:
    raise AssertionError('old helper unexpectedly passed')
check(calls == [], 'old failure precedes every representation map handoff')
new_inputs = Inputs()
result = new_function(new_inputs, legacy, history, representation_provider=provider_marker)
expected = list(docs['template']['argv']); expected[-1] = anchors['root_source']['sha256']
check(result == expected and len(result) == 9, 'repaired helper returns exact nine-token reviewed argv')
check(new_inputs.reads == [anchors[name]['path'] for name in ('template', 'loader', 'root_source', 'source_peer')], 'repaired helper makes exact four bounded metadata reads')
check(docs['template']['argv'][-1] is None, 'original inert template remains unmodified')
check(len(calls) == 2, 'both complete map handoffs observed')
for call, row, name in zip(calls, map_rows, ('root_source', 'source_peer')):
    check(len(call) == 7 and call[0] is new_inputs and call[2] is legacy and call[3] is history and call[4] is provider_marker, 'unchanged map call context identities: ' + name)
    check(call[1] is new_inputs.returned_docs[anchors[name]['path']]['checked_files'] and call[1] == docs[name]['checked_files'] and call[5] == row['tag'] and call[6] == row['source_ref'], 'complete map identity/tag/source_ref forwarded: ' + name)


def reject(name, mutation, label):
    calls.clear()
    inputs = Inputs({anchors[name]['path']: mutation})
    try:
        new_function(inputs, legacy, history, representation_provider=provider_marker)
    except ValueError as exc:
        rejections.append({'case': label, 'exception': type(exc).__name__, 'message': str(exc)})
    else:
        raise AssertionError('negative case unexpectedly passed: ' + label)


for name, field, bad in (
        ('template', 'schema', 'fictional'), ('template', 'cwd', '/fictional'),
        ('template', 'actual_dispatch_performed_by_template', True),
        ('template', 'actual_tool_collection_schema', 'fictional'),
        ('template', 'outer_outcome_schema', 'fictional'), ('template', 'stdout_encoding', 'fictional'),
        ('root_source', 'issuer', 'peer'), ('root_source', 'source_review_passed', False),
        ('root_source', 'actual_preservation_authorized_after_fresh_serial_admission', False),
        ('root_source', 'compiler_launch_authorized', True),
        ('source_peer', 'source_review_passed', False), ('source_peer', 'blocking_findings', ['fictional']),
        ('source_peer', 'execution_authorization', True)):
    reject(name, lambda doc, field=field, bad=bad: doc.__setitem__(field, bad), name + '.' + field)
for name in ('template', 'root_source', 'source_peer'):
    for flag in ('proof_acceptance', 'full_port_complete'):
        reject(name, lambda doc, flag=flag: doc.__setitem__(flag, True), name + '.' + flag)
for name, field in (('root_source', 'independent_review'), ('root_source', 'launcher'), ('root_source', 'worker'), ('source_peer', 'root_launcher'), ('source_peer', 'worker'), ('source_peer', 'recipe')):
    reject(name, lambda doc, field=field: doc[field].__setitem__('sha256', '0' * 64), name + '.' + field + '.sha256')
for name in ('root_source', 'source_peer'):
    for anchor in ('launcher', 'template', 'recipe', 'worker'):
        reject(name, lambda doc, anchor=anchor: doc['checked_files'].pop(anchors[anchor]['path']), name + '.checked_files.omit.' + anchor)
for index in range(9):
    reject('template', lambda doc, index=index: doc['argv'].__setitem__(index, 'fictional'), 'template.argv.' + str(index))
reject('template', lambda doc: doc.__setitem__('extra', False), 'template.extra_field')
check(len(rejections) == 43, '43 semantic rejection fixtures remain active')

outcome_path = EVIDENCE / 'persistent-string-promotion-boundary-preparation-v11/outcome.json'
outcome_sha = 'd4fb63171b388be126092f73e59b0eb6adf84ce8a370e2623c415b447dddad39'
outcome = strict(read(outcome_path, outcome_sha, 2**20))
collection_path = EVIDENCE / 'persistent-string-promotion-boundary-preparation-root-launch-v11/tool-terminal-collection.json'
collection_sha = 'e05b86759fcae1af74df7359c6bd989a1f60b4566b03d2ef585da1da69e05445'
collection = strict(read(collection_path, collection_sha, 2**20))
check(collection['session_id'] == 85836 and collection['direct_tool_terminal_collected'] is True, 'real failed retry terminal session is preserved')
check(outcome['error'] == {'type': 'KeyError', 'message': "'source_root'"} and outcome['captured_input_count'] == 15721 and outcome['captured_input_bytes'] == 1879160269, 'real retry outcome matches exact reproduced defect after first pass')
check(outcome['second_full_read_count'] == 0 and outcome['final_identity_check_count'] == 0 and outcome['fixed_outputs_complete'] is False and outcome['full_production_prepare_returned'] is False and outcome['proof_acceptance'] is False and outcome['full_port_complete'] is False, 'failure carries no completed preparation or proof credit')

# Fixed, finite known dependency metadata only. This is not a recursive closure
# audit, a directory walk, or authorization to retarget any frozen artifact.
mat_path = EVIDENCE / 'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py'
mat = read(mat_path, '5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71', 2**20)
mat_tree = ast.parse(mat)
mat_sources = ast.literal_eval(assignments(mat_tree)['SOURCES'])
check(mat_sources['helper'] == (str(SOURCE), SOURCE_SHA), 'MAT8 directly pins old operational helper')
known_dependencies = []
for role in ('plan', 'guard', 'outer', 'source_root', 'source_peer', 'source_migration'):
    path, expected_sha = mat_sources[role]
    raw = read(path, expected_sha)
    lines = raw.decode().splitlines()
    hits = [i + 1 for i, line in enumerate(lines) if str(SOURCE) in line or SOURCE_SHA in line or 'recovery_operational_v13' in line]
    known_dependencies.append({'role': role, 'path': path, 'sha256': expected_sha, 'helper_reference_lines': hits, 'helper_reference_observed': bool(hits)})
mat_root_path = CLOUD / 'persistent-string-promotion-boundary-builder-root-source-review-v8.json'
mat_root = strict(read(mat_root_path, 'aba1a9306377b4ca93ca66ad98700e3af75688d872bf1d4377a90688fd625188'))
check(mat_root['checked_files'][str(SOURCE)] == SOURCE_SHA, 'MAT8 root source review still binds old helper')
capture_path = EVIDENCE / 'persistent-string-promotion-boundary-preparation-source-v10/prepare.py'
capture = read(capture_path, '78f0b3b4eb7cdfa012a45ffc15b0eb14be448e389ceaaf38d9f003f648748214', 2**20)
check(str(mat_path).encode() in capture and b'5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71' in capture, 'capture source pins current MAT8 source')

candidate_name = 'recovery_operational_v13.candidate.py'
report = {
    'schema': 'promotion_v13_g7_anchor_key_repair_source_regression_v1',
    'source': {'path': str(SOURCE), 'sha256': SOURCE_SHA, 'bytes': len(base)},
    'candidate': {'path': str(OUT / candidate_name), 'sha256': sha(candidate), 'bytes': len(candidate)},
    'change': {'line': 2196, 'old_lookup': OLD.decode(), 'new_lookup': NEW.decode(), 'unchanged_operation_tag': 'archive87576.source_root_checked'},
    'check_count': len(checks), 'checks': checks, 'rejection_count': len(rejections), 'rejections': rejections,
    'literal_anchor_access_count': len(literal_accesses), 'literal_anchor_accesses': literal_accesses,
    'dynamic_anchor_accesses': dynamic_accesses, 'complete_map_stub_handoffs': map_rows,
    'bounded_authenticated_metadata': checked,
    'failed_retry': {'session_id': 85836, 'terminal_collection': {'path': str(collection_path), 'sha256': collection_sha}, 'outcome': {'path': str(outcome_path), 'sha256': outcome_sha}, 'captured_input_count': 15721, 'captured_input_bytes': 1879160269, 'second_full_read_count': 0},
    'finite_known_dependency_metadata': known_dependencies,
    'known_direct_helper_caller': {'path': str(mat_path), 'sha256': sha(mat), 'function': 'prepare', 'call_line': 610, 'helper_entrypoint': 'later_history'},
    'internal_call_chain': ['later_history', 'v13_generation7_collected_pair', FUNCTION],
    'promotion_requirements': [
        'Do not overwrite the canonical helper or failed attempt v11.',
        'Fresh reviewed helper placement and exact descriptor, with dependency pin updates and corresponding source reviews, are required before operational use.',
        'Current MAT8 SOURCES, recovery plan/guard/outer source closure and root/peer source review maps retain the old helper; trace their concrete reader contracts before generating successors.',
        'Current capture pins MAT8. Fresh selected closure, source/stat/binding/capture control generations and admission must cover whichever new dependencies root approves.',
        'All historical source/failure evidence remains immutable and selected when required; no old evidence pruning or history-job invention.',
        'This finite dependency list is observed metadata provenance, not a final recursive dependency-closure audit.'
    ],
    'scope': 'One-key source repair plus bounded metadata and isolated function regression. Recording stub observes exact map, tag and source_ref only; it performs no representation verification.',
    'canonical_source_executed': False, 'provider_executed': False, 'archive_or_payload_read': False,
    'actual_target_writes': False, 'later_history_validated': False, 'full_preparation_validated': False,
    'source_candidate_only': True, 'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False,
}
write(candidate_name, candidate)
write('candidate.diff', ''.join(difflib.unified_diff(base.decode().splitlines(keepends=True), candidate.decode().splitlines(keepends=True), fromfile=str(SOURCE), tofile=str(OUT / candidate_name))).encode())
write('regression.json', encode(report))
print(json.dumps({'candidate_sha256': sha(candidate), 'candidate_bytes': len(candidate), 'checks': len(checks), 'rejections': len(rejections), 'metadata_count': len(checked), 'metadata_bytes': sum(row['bytes'] for row in checked.values()), 'regression_sha256': sha(encode(report)), 'known_dependency_matches': [row['role'] for row in known_dependencies if row['helper_reference_observed']], 'full_port_complete': False}, sort_keys=True))
