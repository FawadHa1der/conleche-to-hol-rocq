"""Pure generation-6 source derivation. No worker, launcher or filesystem calls.

Callers authenticate the frozen source and all supplied metadata separately.
This module only transforms in-memory source strings and declared metadata.
"""
import ast
import difflib

ROOT = '/workspace/conleche-to-hol-rocq'
E = ROOT + '/verification/cloud/evidence'
H = E + '/persistent-string-promotion-generation6-preservation-source-v1'
RH = E + '/persistent-string-promotion-generation6-preservation-root-source-v1'
BUILD = '/workspace/.proof-native/linux-persistent-string-promotion-v6'
OUTER = E + '/persistent-string-promotion-actual-launch-v6'
DEST = E + '/persistent-string-promotion-failure-v6'
JOBS = '/workspace/.proof-native/persistent-string-promotion-generation6-preservation-jobs-v1'
ACTUAL = E + '/persistent-string-promotion-generation6-preservation-actual-v1'
REVIEW = ROOT + '/verification/cloud/persistent-string-promotion-generation6-preservation-root-source-review-v1.json'
FAILED = BUILD + '/evidence/20261211T032913-6120320c20b44887bc618da1bdda1340/receipt.json'
COLLECTION = E + '/persistent-string-promotion-gate-materialization-root-launch-v6/guard-tool-terminal-collection.json'
TEMPLATE = E + '/persistent-string-promotion-recovery-gate-source-v11/guard-command-template.json'
SOURCE = ROOT + '/rocq/AguaLArenaPoolCopy0.v'
SOURCE_SHA = '51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d'
CHUNKS = ['fcfa63', '56550b', '3783ba', 'f9ae8f', 'a367fe', '53318d', '8aa122']


def require(value, message):
    if not value:
        raise ValueError(message)


def assignment_name(node):
    return node.targets[0].id if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name) else None


def same_ast(node):
    return ast.dump(node, include_attributes=False)


def replace_assignments(source, values):
    tree = ast.parse(source)
    lines = source.encode().splitlines(keepends=True)
    offsets = [0]
    for line in lines:
        offsets.append(offsets[-1] + len(line))
    edits = []
    for node in tree.body:
        key = assignment_name(node)
        if key in values:
            edits.append((offsets[node.lineno - 1] + node.col_offset,
                          offsets[node.end_lineno - 1] + node.end_col_offset,
                          (key + ' = ' + values[key]).encode()))
    require(len(edits) == len(values), 'every assignment must occur exactly once')
    result = source.encode()
    for begin, end, replacement in sorted(edits, reverse=True):
        result = result[:begin] + replacement + result[end:]
    return result.decode()


def exact_changes(source, changes):
    result = source
    for before, after in changes.items():
        require(result.count(before) == 1, 'literal source occurrence: ' + before)
        result = result.replace(before, after)
    return result


def derive_worker(source, pins, history_path, history, census, failed_receipt, prior_groups):
    require(type(pins) is dict and pins.get(SOURCE) == pins.get(BUILD + '/AguaLArenaPoolCopy0.v') == SOURCE_SHA,
            'direct failed current/staged SOURCE pins required')
    require(type(history_path) is str and history_path.startswith(E + '/'), 'fixed retained metadata history path')
    require(history['actual_tool_chunks'] == CHUNKS, 'exact seven actual returns')
    require(type(prior_groups) is int and prior_groups > 0, 'exact retained prior group count')
    require(failed_receipt['status'] == 'resource_stopped' and type(failed_receipt['exit_code']) is int
            and failed_receipt['exit_code'] == -15, 'exact signed failed receipt')
    require(failed_receipt['failure'] == 'RuntimeError: wall time cap'
            and failed_receipt['elapsed_seconds'] == 300.14434465199884, 'exact observed wall-time failure')
    require(failed_receipt['policy']['timeout_seconds'] == 300
            and failed_receipt['policy']['rss_cap_bytes'] == 4 * 2**30
            and failed_receipt['policy']['reserve_bytes'] == 7 * 2**30, 'unchanged failed compile policy')
    require(failed_receipt['evidence_files']['command.log'] == 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
            'empty failure log required')
    require(type(history['leaders']) is list and type(history['required_absent_pids']) is list
            and type(history['new_controls']) is list, 'complete history vectors required')
    for key in ('file_count', 'directory_count_including_root', 'regular_file_bytes'):
        require(type(census[key]) is int and census[key] > 0, 'exact metadata census')
    paths = {'BUILD': BUILD, 'OUTER': OUTER, 'DEST': DEST, 'FAILED': FAILED,
             'COLLECTION': COLLECTION, 'TEMPLATE': TEMPLATE, 'HISTORY': history_path}
    values = {key: 'Path(' + repr(value) + ')' for key, value in paths.items()}
    values['PINS'] = '{Path(p):h for p,h in ' + repr(dict(sorted(pins.items()))) + '.items()}'
    result = replace_assignments(source, values)
    old_chunks = ['553b84', '984e11', 'e6968e', '2869e3', 'caf272', 'b973e1', 'e3f27c', 'ce38a1', 'd85c22', '6e8529', 'cc03ef', '29e5a5', '3e57c1', '8642d8', '30a9ee', '136ccb', '29ac59', '65f5d9', '9d0631', 'b0f3c5']
    changes = {
        "collection['session_id']==73700": "collection['session_id']==70628",
        repr(old_chunks): repr(CHUNKS),
        "len(absence['groups'])==351": "len(absence['groups'])==" + str(prior_groups),
        "len(history['leaders'])==466 and len(history['required_absent_pids'])==38 and history['new_controls']==[105111,105113,105114,105115,105205]":
            "len(history['leaders'])==" + str(len(history['leaders'])) + " and len(history['required_absent_pids'])==" + str(len(history['required_absent_pids'])) + " and history['new_controls']==" + repr(history['new_controls']),
        "receipt['elapsed_seconds']==300.10398433799855": "receipt['elapsed_seconds']==300.14434465199884",
        "receipt['stop_action']==[{'pid':105627,'signal':15,'start_ticks':3927349}]": "receipt['stop_action']==" + repr(failed_receipt['stop_action']),
        "==12411": "==" + str(census['file_count']),
        "==718": "==" + str(census['directory_count_including_root']),
        "==99085223": "==" + str(census['regular_file_bytes']),
        "persistent_string_promotion_failed_generation_preservation_v5": "persistent_string_promotion_failed_generation_preservation_v6",
        "'outer_session': 73700": "'outer_session': 70628",
    }
    result = exact_changes(result, changes)
    old_tree, new_tree = ast.parse(source), ast.parse(result)
    old_defs = {n.name: n for n in old_tree.body if isinstance(n, ast.FunctionDef)}
    new_defs = {n.name: n for n in new_tree.body if isinstance(n, ast.FunctionDef)}
    require(set(old_defs) == set(new_defs) and len(old_defs) == 16, 'exact original worker function set')
    for name in old_defs:
        if name != 'main':
            require(ast.get_source_segment(source, old_defs[name]) == ast.get_source_segment(result, new_defs[name]),
                    'unchanged worker function ' + name)
    rest = lambda tree: [same_ast(n) for n in tree.body if assignment_name(n) not in values
                         and not (isinstance(n, ast.FunctionDef) and n.name == 'main')]
    require(rest(old_tree) == rest(new_tree), 'other module AST unchanged')
    begin, end = '    need(not DEST.exists()', "    report = {'schema':"
    require(source[source.index(begin):source.index(end)] == result[result.index(begin):result.index(end)],
            'archive creation/readback/CRC/padding/reinventory bytes unchanged')
    tail = "    need(inventory(controls) == before and sha(archive) == archive_sha, 'final preservation anchors changed')"
    require(tail in source and tail in result, 'final archive anchor recheck unchanged')
    conservation = {'unchanged_non_main_functions': sorted(name for name in old_defs if name != 'main'),
                    'changed_assignments': sorted(values), 'main_literal_changes': changes,
                    'archive_readback_padding_and_reinventory_bytes_identical': True,
                    'other_module_AST_identical': True, 'SOURCE_directly_in_PINS': True,
                    'proof_acceptance': False, 'full_port_complete': False}
    delta = ''.join(difflib.unified_diff(ast.get_source_segment(source, old_defs['main']).splitlines(True),
                                       ast.get_source_segment(result, new_defs['main']).splitlines(True),
                                       fromfile='worker-generation5-main', tofile='worker-generation6-main'))
    return result, conservation, delta


def derive_root_launcher(source, history):
    changes = {
        'generation5': 'generation6',
        "persistent-string-promotion-failure-v5": "persistent-string-promotion-failure-v6",
        "len(history['leaders'])==466 and len(history['required_absent_pids'])==38":
            "len(history['leaders'])==" + str(len(history['leaders'])) + " and len(history['required_absent_pids'])==" + str(len(history['required_absent_pids'])),
        "'complete466/38 history'": repr('complete' + str(len(history['leaders'])) + '/' + str(len(history['required_absent_pids'])) + ' history'),
    }
    require(source.count('generation5') == 8, 'closed generation5 root routes and schemas')
    result = source.replace('generation5', 'generation6')
    result = exact_changes(result, {k: v for k, v in changes.items() if k != 'generation5'})
    old, new = ast.parse(source), ast.parse(result)
    old_defs = {n.name: n for n in old.body if isinstance(n, ast.FunctionDef)}
    new_defs = {n.name: n for n in new.body if isinstance(n, ast.FunctionDef)}
    require(set(old_defs) == set(new_defs) and len(old_defs) == 8, 'exact root launcher function set')
    for name in old_defs:
        if name != 'main':
            require(ast.get_source_segment(source, old_defs[name]) == ast.get_source_segment(result, new_defs[name]),
                    'unchanged launcher function ' + name)
    unchanged = lambda tree: [same_ast(n) for n in tree.body if assignment_name(n) not in {'H', 'O', 'REVIEW'}
                             and not (isinstance(n, ast.FunctionDef) and n.name == 'main')
                             and not (isinstance(n, ast.Expr) and isinstance(n.value, ast.Constant) and isinstance(n.value.value, str))]
    require(unchanged(old) == unchanged(new), 'root launcher other AST unchanged')
    return result, {'literal_changes': changes, 'unchanged_non_main_functions': sorted(k for k in old_defs if k != 'main'),
                    'unchanged_policy': {'timeout_seconds': 600, 'rss_cap_bytes': 2 * 2**30,
                                         'reserve_bytes': 7 * 2**30, 'sampling_seconds': 0.1,
                                         'lock': '/workspace/.proof-linux/proof.lock'},
                    'proof_acceptance': False, 'full_port_complete': False}
