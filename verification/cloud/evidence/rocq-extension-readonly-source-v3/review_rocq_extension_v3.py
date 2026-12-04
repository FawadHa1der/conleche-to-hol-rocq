#!/usr/bin/env python3
"""Read-only evidence review for exactly frozen d68 and 0e7 extensions.

No command execution, object preparation/reuse certificate, acceptance update,
environment modification, or filesystem output. CLI JSON is stdout only.
"""
import sys
sys.dont_write_bytecode = True
import argparse
import hashlib
import json
import math
from pathlib import Path
import re
import stat

CLOUD = Path(__file__).resolve().parent
PINNED = {
    'rocq_extend.py': 'd68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa',
    'rocq_extend_partial_v3.py': '0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417',
    'rocq_partial.py': '5172bd4bfc24d8d70fcff0f4a0382ac4424b2a06a602edb71ac5de16b36ab271',
    'rocq_fresh.py': 'b640fdbc3a6027ef85de1561dd918f8cf225321e6c39f4fd38bc48d046ce826f',
    'rocq_dependencies.py': 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c',
    'linux_job.py': 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
}

def fail(message):
    raise RuntimeError(message)

def sha(path):
    with Path(path).open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()

SELF_SHA = sha(__file__)

def code_guard():
    if sha(__file__) != SELF_SHA:
        fail('read-only verifier source changed')
    for name, digest in PINNED.items():
        if sha(CLOUD / name) != digest:
            fail('frozen verifier helper changed: ' + name)

code_guard()
import rocq_extend as full
import rocq_extend_partial_v3 as partial
code_guard()
ROOT = full.ROOT.resolve()
GIB = 1024 ** 3

def anchor(value):
    if type(value) is not str or re.fullmatch('[0-9a-f]{64}', value) is None:
        fail('explicit complete lowercase SHA256 anchor required')
    return value

def strict_json(text):
    def finite_float(value):
        result = float(value)
        if not math.isfinite(result):
            fail('non-finite JSON number: ' + value)
        return result
    def pairs(items):
        result = {}
        for key, value in items:
            if key in result:
                fail('duplicate JSON key: ' + key)
            result[key] = value
        return result
    return json.loads(text, object_pairs_hook=pairs, parse_float=finite_float,
                      parse_constant=lambda value: fail('non-finite JSON value: ' + value))

def false_flags(row, required=True):
    if type(row) is not dict:
        fail('record must be a JSON object')
    for key in ('proof_acceptance', 'full_port_complete'):
        if (required or key in row) and row.get(key) is not False:
            fail('primitive false flag required: ' + key)

def path_arg(value, audit=None):
    if type(value) is not str or not value:
        fail('nonempty path string required')
    path = Path(value)
    path = path if path.is_absolute() else ROOT / path
    return audit.bind(path) if audit is not None else path.resolve(strict=True)

class Audit:
    """Every observed byte/file-set is rechecked after the full second pass."""
    def __init__(self):
        self.metadata = {}
        self.artifacts = {}
        self.file_sets = []
        self.trees = []
        self.bindings = {}
        self.topologies = []

    @staticmethod
    def binding(path):
        row = path.lstat()
        result = {'resolved': str(path.resolve(strict=True)), 'device': row.st_dev,
                'inode': row.st_ino, 'type': stat.S_IFMT(row.st_mode),
                'link': str(path.readlink()) if stat.S_ISLNK(row.st_mode) else None}
        # Hash reads can update atime; do not bind that. Directory timestamps
        # can change because unrelated siblings change, so bind only topology.
        if not stat.S_ISDIR(row.st_mode):
            result.update(size=row.st_size, mtime_ns=row.st_mtime_ns, ctime_ns=row.st_ctime_ns)
        return result

    def bind(self, path):
        # Keep the spelling supplied by the caller, including symlink ancestors
        # and '..'. Resolving first would discard exactly the aliases we audit.
        path = Path(path).absolute()
        pending = [path]
        visited = set()
        while pending:
            current = pending.pop()
            for node in (current, *current.parents):
                key = str(node)
                if key in visited:
                    continue
                visited.add(key)
                # Previously observed ancestors are checked in the final pass;
                # always recheck the requested leaf and newly observed nodes.
                if key in self.bindings and node != current:
                    continue
                row = self.binding(node)
                if key in self.bindings and self.bindings[key] != row:
                    fail('path binding changed while reviewing: ' + key)
                self.bindings[key] = row
                if row['link'] is not None:
                    target = Path(row['link'])
                    pending.append(target if target.is_absolute() else node.parent / target)
        return Path(self.bindings[str(path)]['resolved'])

    def check_bindings(self):
        for path, expected in self.bindings.items():
            if self.binding(Path(path)) != expected:
                fail('evidence changed; path binding changed before review completed: ' + path)

    @staticmethod
    def topology_paths(directory):
        # pathlib.rglob does not descend through directory symlinks. Walk the
        # lexical paths explicitly and reject cycles, retaining every alias.
        found = set()
        def visit(path, ancestors):
            found.add(path)
            if path.is_dir():
                target = path.resolve(strict=True)
                if target in ancestors:
                    fail('cyclic evidence directory alias')
                for child in path.iterdir():
                    visit(child, ancestors | {target})
        visit(Path(directory), set())
        return found

    def topology(self, directory):
        directory = Path(directory).absolute()
        paths = self.topology_paths(directory)
        for path in paths:
            self.bind(path)
        self.topologies.append((directory, paths))

    def remember(self, path, expected=None, metadata=False):
        path = self.bind(path)
        value = sha(path)
        if expected is not None and value != anchor(expected):
            fail('anchored evidence changed: ' + str(path))
        for known in (self.metadata, self.artifacts):
            if str(path) in known and known[str(path)] != value:
                fail('evidence changed while reviewing: ' + str(path))
        (self.metadata if metadata else self.artifacts)[str(path)] = value
        if metadata and path.suffix == '.json':
            row = strict_json(path.read_text())
            if type(row) is dict:
                false_flags(row, required=False)
        return value

    def json(self, path, expected=None):
        digest = self.remember(path, expected, True)
        result = strict_json(Path(path).read_text())
        if sha(path) != digest:
            fail('JSON changed while reading')
        return result

    def absorb(self, evidence):
        for path, digest in evidence['metadata'].items():
            self.remember(path, digest, True)
        for path, digest in evidence['artifacts'].items():
            self.remember(path, digest)

    def files(self, directory, pattern, expected, directories=False):
        directory = Path(directory)
        self.bind(directory)
        expected = {str(Path(p)) for p in expected}
        actual = {str(p) for p in directory.glob(pattern)}
        if actual != expected or any(not (Path(p).is_dir() if directories else Path(p).is_file()) or Path(p).is_symlink() for p in actual):
            fail('exact evidence/source/object file set differs: ' + str(directory) + '/' + pattern)
        self.file_sets.append((directory, pattern, expected, directories))
        for path in actual:
            self.bind(path)

    def tree(self, directory, expected):
        directory = Path(directory)
        self.bind(directory)
        paths = list(directory.rglob('*'))
        if {str(p) for p in paths if p.is_file()} != expected or any(p.is_symlink() for p in paths):
            fail('exact snapshot tree differs or contains symlink')
        self.trees.append((directory, expected))
        for path in paths:
            self.bind(path)

    def recheck(self):
        self.check_bindings()
        for path, expected in {**self.metadata, **self.artifacts}.items():
            if sha(path) != expected:
                fail('evidence changed before review completed: ' + path)
        for directory, pattern, expected, directories in self.file_sets:
            actual = {str(p) for p in directory.glob(pattern)}
            if actual != expected or any(not (Path(p).is_dir() if directories else Path(p).is_file()) or Path(p).is_symlink() for p in actual):
                fail('file set changed before review completed')
        for directory, expected in self.trees:
            paths = list(directory.rglob('*'))
            if {str(p) for p in paths if p.is_file()} != expected or any(p.is_symlink() for p in paths):
                fail('snapshot tree changed before review completed')
        for directory, expected in self.topologies:
            if self.topology_paths(directory) != expected:
                fail('origin path topology changed before review completed')
        self.check_bindings()

NUMERIC = {'compile_seconds', 'compile_rss_gib', 'audit_seconds', 'audit_rss_gib', 'reserve_gib'}
PATHS = {'plan', 'source_pins', 'prefix', 'build', 'origin_kernel_result', 'partial_result'}
BASE_KEYS = {'plan', 'source_pins', 'prefix', 'build', 'source_root'} | NUMERIC
FULL_KEYS = BASE_KEYS | {'origin_kernel_result', 'origin_kernel_result_sha256', 'origin_identity_sha256'}
PARTIAL_KEYS = BASE_KEYS | {'partial_result', 'partial_result_sha256', 'resource_contract'}

def validate_request(request, is_partial, build, prefix, audit=None):
    if type(request) is not dict or set(request) != (PARTIAL_KEYS if is_partial else FULL_KEYS):
        fail('unexpected request fields or unsupported resume/options')
    for key in NUMERIC:
        value = request[key]
        if type(value) not in (int, float) or not math.isfinite(value) or value <= 0:
            fail('invalid request resource number: ' + key)
    if request['reserve_gib'] < 2:
        fail('request violates frozen Linux minimum reserve')
    if type(request['source_root']) is not list:
        fail('source roots must be an explicit list')
    for value in request['source_root']:
        path_arg(value, audit)
    for key in PATHS & set(request):
        path_arg(request[key], audit)
    for key in request:
        if key.endswith('_sha256'):
            anchor(request[key])
    if path_arg(request['build']) != build or path_arg(request['prefix']) != prefix:
        fail('request build/prefix differs from selected result')
    if is_partial:
        if any(request[key] != value for key, value in partial.PROFILE.items()):
            fail('partial request fixed profile differs')
        if request['resource_contract'] != partial.resource_contract():
            fail('partial resource contract differs')

def parse_launch_argv(argv, is_partial, audit=None):
    if type(argv) is not list or not all(type(v) is str for v in argv) or len(argv) < 2:
        fail('launch plan requires an argv string list')
    driver = 'rocq_extend_partial_v3.py' if is_partial else 'rocq_extend.py'
    # These two recorded producer formats identify no historical Python binary.
    # Support their literal launch tokens only; do not invent path equivalence.
    if argv[0] not in ('python3', 'python') or path_arg(argv[1], audit) != CLOUD / driver:
        fail('launch plan executable/driver differs')
    keys = (PARTIAL_KEYS if is_partial else FULL_KEYS) - {'resource_contract'}
    flags = {'--' + key.replace('_', '-'): key for key in keys}
    result = {'source_root': [], 'compile_seconds': 300, 'compile_rss_gib': 4,
              'audit_seconds': 3600, 'audit_rss_gib': 4 if is_partial else 16, 'reserve_gib': 7}
    seen = set()
    if (len(argv) - 2) % 2:
        fail('launch argv contains an option without value')
    for index in range(2, len(argv), 2):
        flag, value = argv[index:index + 2]
        key = flags.get(flag)
        if key is None or (key in seen and key != 'source_root'):
            fail('unknown or duplicate scalar launch option')
        seen.add(key)
        if key == 'source_root':
            result[key].append(value)
        else:
            result[key] = float(value) if key in NUMERIC else value
    if is_partial:
        result['resource_contract'] = partial.resource_contract()
    if set(result) != (PARTIAL_KEYS if is_partial else FULL_KEYS):
        fail('launch plan missing required options')
    return result

def canonical_request(request):
    return {key: str(path_arg(value)) if key in PATHS else
            [str(path_arg(p)) for p in value] if key == 'source_root' else value
            for key, value in request.items()}

def check_launch(audit, path, expected, is_partial, request, identity):
    if path is None and expected is None:
        if not is_partial:
            fail('full-origin extension requires an externally anchored reviewed launch plan')
        return None
    if path is None or expected is None:
        fail('launch plan and explicit SHA anchor must be supplied together')
    plan = audit.json(path, anchor(expected))
    false_flags(plan)
    parsed = parse_launch_argv(plan.get('command_argv'), is_partial, audit)
    validate_request(parsed, is_partial, path_arg(request['build']), path_arg(request['prefix']), audit)
    if canonical_request(parsed) != canonical_request(request):
        fail('reviewed launch argv differs from anchored actual request')
    fields = {'driver_sha256': identity['driver_sha256'], 'plan_sha256': identity['plan_sha256'],
              'source_pins_sha256': identity['source_pins_sha256']}
    if is_partial:
        fields['partial_certificate_sha256'] = identity['partial_certificate_sha256']
    else:
        fields.update(origin_result_sha256=identity['origin_kernel_result_sha256'],
                      origin_identity_sha256=identity['origin_identity_sha256'])
    if any(plan.get(key) != value for key, value in fields.items()):
        fail('launch plan identity/source/origin hashes differ')
    return {'path': str(Path(path).resolve(strict=True)), 'sha256': expected}

def policy(seconds, rss, reserve):
    row = partial.runner_policy(seconds, rss)
    row['reserve_bytes'] = reserve
    return row

def valid_policy(row):
    if type(row) is not dict:
        fail('resource policy must be an object')
    for key in ('timeout_seconds', 'rss_cap_bytes', 'reserve_bytes', 'sampling_seconds'):
        value = row.get(key)
        if type(value) not in (int, float) or not math.isfinite(value) or value <= 0:
            fail('invalid resource policy primitive')
    if type(row['rss_cap_bytes']) is not int or type(row['reserve_bytes']) is not int or row['reserve_bytes'] < 2 * GIB:
        fail('invalid resource byte limits')
    if row != policy(row['timeout_seconds'], row['rss_cap_bytes'], row['reserve_bytes']):
        fail('unexpected frozen Linux runner policy fields or sampling')

def check_receipt(audit, ref, command, build, inputs, outputs, tool_hash, expected_policy):
    for path in [ref['receipt'], command[0], build, *inputs, *outputs]:
        audit.bind(path)
    evidence = full.Evidence()
    receipt, attempt = full.verify_receipt(ref, command, build, inputs, outputs, tool_hash, evidence)
    evidence.recheck()
    audit.absorb({'metadata': evidence.metadata, 'artifacts': evidence.artifacts})
    false_flags(receipt)
    false_flags(audit.json(attempt / 'request.json'))
    if type(receipt['exit_code']) is not int or receipt['exit_code'] != 0:
        fail('successful child exit must be primitive integer zero')
    valid_policy(receipt.get('policy'))
    if receipt['policy'] != expected_policy:
        fail('receipt differs from independently expected resource policy')
    audit.files(attempt, '*', [attempt / 'receipt.json', *[attempt / name for name in receipt['evidence_files']]])
    return receipt, attempt

def snapshot_index(origin, build):
    result = {}
    base = Path(origin['build'])
    for path, digest in origin['metadata'].items():
        source = Path(path)
        relative = Path('origin') / source.relative_to(base) if source.is_relative_to(base) else \
            Path('external') / (hashlib.sha256(path.encode()).hexdigest() + '-' + source.name)
        result[path] = {'snapshot': str(build / 'origin-evidence' / relative), 'sha256': digest}
    return result

def inherited_policies(audit, origin):
    result = {}
    for path in origin['metadata']:
        if Path(path).name != 'receipt.json':
            continue
        row = audit.json(path, origin['metadata'][path])
        false_flags(row)
        if type(row.get('exit_code')) is not int or row['exit_code'] != 0:
            fail('inherited successful child exit must be primitive integer zero')
        valid_policy(row.get('policy'))
        command = row.get('command')
        if type(command) is not list or not command or not all(type(x) is str for x in command):
            fail('invalid inherited command')
        tool = Path(command[0]).name
        expected = None
        if len(command) == 2 and (tool, command[1]) in {('coqc', '--version'), ('coqc', '-where'), ('ocamlc', '-version')}:
            expected = policy(30, GIB, row['policy']['reserve_bytes'])
        elif tool == 'coqdep':
            expected = policy(120, GIB, row['policy']['reserve_bytes'])
        elif tool == 'coqc' and Path(command[-1]).stem in full.fresh.PUSH + full.fresh.WRITER:
            expected = policy(45, 384 * 1024 ** 2, row['policy']['reserve_bytes'])
        if expected is not None and row['policy'] != expected:
            fail('inherited fixed producer policy differs')
        result[path] = row['policy']
    return result

def verify_completed_extension(result_path, expected_result_sha256, expected_identity_sha256,
                               expected_request_sha256, prefix, launch_plan=None,
                               expected_launch_plan_sha256=None):
    """Read only; all anchors must come from the caller's independent review."""
    for value in (expected_result_sha256, expected_identity_sha256, expected_request_sha256):
        anchor(value)
    code_guard()
    audit = Audit()
    result_path, prefix = audit.bind(result_path), audit.bind(prefix)
    build = result_path.parent
    audit.bind(__file__)
    for name in PINNED:
        audit.bind(CLOUD / name)
    result = audit.json(result_path, expected_result_sha256)
    identity = audit.json(build / 'identity.json', expected_identity_sha256)
    request = audit.json(build / 'request.json', expected_request_sha256)
    false_flags(result)
    false_flags(identity)
    driver = result.get('driver_sha256')
    if driver == PINNED['rocq_extend.py'] and result_path.name == 'extension-result.json':
        is_partial = False
        if identity.get('kind') != 'rocq_extension_v1' or 'schema' in result:
            fail('unsupported full-origin result/identity format')
        status = 'extension_recursive_kernel_check_passed'
    elif driver == PINNED['rocq_extend_partial_v3.py'] and result_path.name == 'partial-extension-result.json':
        is_partial = True
        if result.get('schema') != 'rocq_partial_extension_result_v3' or identity.get('schema') != 'rocq_partial_extension_identity_v3':
            fail('unsupported partial-origin result/identity format')
        status = 'partial_origin_extension_recursive_kernel_check_passed'
    else:
        fail('unsupported result filename or frozen driver')
    if result.get('status') != status or 'exception' in result or result.get('recursive_kernel_checked') is not True:
        fail('complete passed whole-kernel result required')
    if identity.get('driver_sha256') != driver or result.get('identity_sha256') != expected_identity_sha256:
        fail('result/identity anchor linkage differs')
    validate_request(request, is_partial, build, prefix, audit)
    launch = check_launch(audit, launch_plan, expected_launch_plan_sha256, is_partial, request, identity)
    plan_path, pins_path = path_arg(request['plan'], audit), path_arg(request['source_pins'], audit)
    plan = audit.json(build / 'source-plan.json', identity['plan_sha256'])
    pins = audit.json(build / 'source-pins.json', identity['source_pins_sha256'])
    if audit.json(plan_path, identity['plan_sha256']) != plan or audit.json(pins_path, identity['source_pins_sha256']) != pins:
        fail('external/staged source controls differ')
    false_flags(plan)
    order, entries, targets = full.validate_plan(plan)
    if ('module_count' in plan and (type(plan['module_count']) is not int or plan['module_count'] != len(order))) or \
            ('schema' in plan and (type(plan['schema']) is not int or plan['schema'] != 1)):
        fail('source plan schema/count differs')
    if pins != {name: row['sha256'] for name, row in entries.items()}:
        fail('complete exact source pins required')
    roots = [audit.bind(ROOT), *[path_arg(path, audit) for path in request['source_root']]]
    for name in order:
        source = audit.bind(ROOT / entries[name]['path'])
        if not any(source.is_relative_to(root) for root in roots):
            fail('current source outside anchored allowed roots')
        audit.remember(source, entries[name]['sha256'])
        audit.remember(build / (name + '.v'), entries[name]['sha256'])

    def verify_origin():
        if is_partial:
            return partial.verify_origin(path_arg(request['partial_result']), request['partial_result_sha256'], prefix)
        return full.verify_origin(path_arg(request['origin_kernel_result']), request['origin_kernel_result_sha256'],
                                  prefix, request['origin_identity_sha256'])

    origin_result = path_arg(request['partial_result' if is_partial else 'origin_kernel_result'], audit)
    audit.topology(origin_result.parent)
    if is_partial:
        # The explicit certificate anchor binds its preflight, which selects
        # the ultimate original identity. Capture external provenance aliases
        # before frozen helpers canonicalize their Evidence dictionary keys.
        certificate = audit.json(origin_result, request['partial_result_sha256'])
        preflight = audit.json(origin_result.parent / 'preflight.json', certificate['preflight_sha256'])
        original_build = path_arg(preflight['origin_build'], audit)
        original_identity_sha = anchor(certificate['origin_identity_sha256'])
        if preflight['origin_identity_sha256'] != original_identity_sha:
            fail('partial certificate/preflight original identity differs')
        audit.topology(original_build)
    else:
        original_build = origin_result.parent
        original_identity_sha = request['origin_identity_sha256']
    original_identity = audit.json(original_build / 'identity.json', original_identity_sha)
    provenance_records = original_identity['source_provenance']['records']
    if type(provenance_records) is not dict:
        fail('original source provenance records must be an object')
    for path, digest in provenance_records.items():
        if type(path) is not str or not Path(path).is_absolute():
            fail('original producer provenance path must be absolute')
        audit.remember(path, digest, True)
    origin = verify_origin()
    audit.absorb(origin)
    inherited = inherited_policies(audit, origin)
    reused = full.select_reuse(origin['modules'], plan)
    if not reused:
        fail('extension must have a verified reusable subset')
    compiled = [name for name in order if name not in reused]
    snapshots = snapshot_index(origin, build)
    for source, row in snapshots.items():
        audit.remember(source, row['sha256'], True)
        audit.remember(row['snapshot'], row['sha256'], True)
    # Exact regular-file mapping; directory scaffolding carries no evidence.
    expected_snapshots = {row['snapshot'] for row in snapshots.values()}
    audit.tree(build / 'origin-evidence', expected_snapshots)
    inventory = origin if is_partial else origin['identity']
    for relative, digest in inventory['library_sha256'].items():
        audit.remember(prefix / relative, digest)
    for path in full.runtime_paths(prefix).values():
        audit.bind(path)
    index = {'metadata': snapshots, 'origin_artifacts': origin['artifacts']}
    expected_identity = {'driver_sha256': driver, 'plan_sha256': sha(plan_path), 'source_pins_sha256': sha(pins_path),
                         'runtime': full.runtime_paths(prefix), 'library_sha256': inventory['library_sha256'],
                         'tool_sha256': inventory['tool_sha256'], 'reused_modules': sorted(reused), 'compile_modules': compiled,
                         'proof_acceptance': False, 'full_port_complete': False}
    if is_partial:
        index.update(partial_certificate=origin['certificate'], partial_certificate_sha256=origin['certificate_sha256'],
                     partial_preflight_sha256=origin['preflight_sha256'], partial_kernel_receipt=origin['partial_kernel_receipt'],
                     original_build=origin['original_build'], original_identity_sha256=origin['original_identity_sha256'],
                     all_origin_generations_must_remain_unchanged=True)
        expected_identity.update(schema='rocq_partial_extension_identity_v3',
                                 pinned_helpers={**partial.PINNED, **full.FROZEN}, resource_contract=partial.resource_contract(),
                                 request_sha256=expected_request_sha256, partial_certificate_sha256=origin['certificate_sha256'],
                                 partial_preflight_sha256=origin['preflight_sha256'], original_identity_sha256=origin['original_identity_sha256'])
        controls = [build / name for name in ('identity.json', 'request.json', 'source-plan.json', 'source-pins.json', 'origin-index.json')]
        controls += [plan_path, pins_path, Path(origin['certificate']), Path(origin['build']) / 'preflight.json',
                     CLOUD / 'rocq_extend_partial_v3.py', *[CLOUD / name for name in [*partial.PINNED, *full.FROZEN]]]
    else:
        index.update(kernel_result=origin['kernel_result'], kernel_result_sha256=origin['kernel_result_sha256'],
                     origin_identity_sha256=origin['identity_sha256'], origin_build_must_remain_unchanged=True)
        expected_identity.update(kind='rocq_extension_v1', frozen_helpers=full.FROZEN,
                                 origin_kernel_result_sha256=origin['kernel_result_sha256'], origin_identity_sha256=origin['identity_sha256'])
        controls = [build / name for name in ('identity.json', 'source-plan.json', 'source-pins.json', 'origin-index.json')]
        controls += [plan_path, pins_path, Path(origin['kernel_result']), Path(origin['build']) / 'identity.json',
                     CLOUD / 'rocq_extend.py', *[CLOUD / name for name in full.FROZEN]]
    actual_index = audit.json(build / 'origin-index.json', identity['origin_index_sha256'])
    if actual_index != index:
        fail('complete origin snapshot/artifact index differs')
    expected_identity['origin_index_sha256'] = sha(build / 'origin-index.json')
    if identity != expected_identity:
        fail('complete identity reconstruction differs')
    controls = list(dict.fromkeys(audit.bind(path) for path in controls))
    for path in controls:
        audit.remember(path, metadata=True)
    tools = {name: prefix / 'bin' / name for name in ('coqc', 'coqchk', 'coqdep', 'ocamlc')}
    tool_hashes = inventory['tool_sha256']
    full.verify_dependency_receipts(plan, build, prefix, controls, tool_hashes)
    dep_sort = audit.json(build / 'coqdep.json')
    dep_adj = audit.json(build / 'dependency-adjacency.json')
    sorted_order = dep_sort['order']
    reserve = int(request['reserve_gib'] * GIB)
    commands, policies = [], {}
    dep_inputs = [build / (name + '.v') for name in order] + controls
    for label, ref, command in (
        ('coqdep_sort', dep_sort, [str(tools['coqdep']), '-sort', '-R', '.', 'ConLeche'] + [n + '.v' for n in order]),
        ('coqdep_adjacency', dep_adj, [str(tools['coqdep']), '-R', '.', 'ConLeche'] + [n + '.v' for n in order])):
        expected = policy(120, GIB, reserve)
        check_receipt(audit, ref, command, build, dep_inputs, [], tool_hashes['coqdep'], expected)
        commands.append({'label': label, 'receipt': ref['receipt'], 'receipt_sha256': ref['receipt_sha256']})
        policies[label] = expected
    for suffix in ('.v', '.vo'):
        audit.files(build, '*' + suffix, [build / (name + suffix) for name in order])
    audit.files(build / 'compiled', '*.json', [build / 'compiled' / (name + '.json') for name in order])
    audit.files(build / 'copies', '*.json', [build / 'copies' / (name + '.json') for name in reused])
    if is_partial:
        partial.verify_modules(plan, build, origin, reused, tools, controls)
    else:
        full.verify_modules(plan, build, origin, reused, tools, tool_hashes, controls)
    for name in sorted_order:
        marker = audit.json(build / 'compiled' / (name + '.json'))
        false_flags(marker, required=is_partial)
        audit.remember(build / (name + '.vo'), marker['object_sha256'])
        if name in reused:
            false_flags(audit.json(build / 'copies' / (name + '.json'), marker['copy_receipt_sha256']))
            continue
        if is_partial:
            expected = partial.compile_policy(name, entries[name]['sha256'])
        else:
            special = name in full.fresh.PUSH + full.fresh.WRITER
            expected = policy(45 if special else request['compile_seconds'],
                              384 * 1024 ** 2 if special else int(request['compile_rss_gib'] * GIB), reserve)
        inputs = [build / (name + '.v')] + [build / (dep + '.vo') for dep in entries[name]['imports']] + controls
        command = [str(tools['coqc']), '-q', '-R', '.', 'ConLeche', name + '.v']
        check_receipt(audit, marker, command, build, inputs, [build / (name + '.vo')], tool_hashes['coqc'], expected)
        label = 'compile_' + name
        commands.append({'label': label, 'receipt': marker['receipt'], 'receipt_sha256': marker['receipt_sha256']})
        policies[label] = expected
    kernel = result['kernel_receipt']
    command = [str(tools['coqchk']), '-silent', '-o', '-R', '.', 'ConLeche'] + ['ConLeche.' + name for name in targets]
    inputs = [build / (name + suffix) for name in sorted_order for suffix in ('.v', '.vo')] + controls
    expected = policy(request['audit_seconds'], int(request['audit_rss_gib'] * GIB), reserve)
    _, attempt = check_receipt(audit, kernel, command, build, inputs, [], tool_hashes['coqchk'], expected)
    summary = full.fresh.kernel_summary((attempt / 'command.log').read_text())
    commands.append({'label': 'recursive_kernel', 'receipt': kernel['receipt'], 'receipt_sha256': kernel['receipt_sha256']})
    policies['recursive_kernel'] = expected
    if result['commands'] != commands:
        fail('complete terminal command sequence differs')
    audit.files(build / 'evidence', '*/receipt.json', [Path(row['receipt']) for row in commands])
    audit.files(build / 'evidence', '*', [Path(row['receipt']).parent for row in commands], directories=True)
    expected_result = {'status': status, 'driver_sha256': driver, 'proof_acceptance': False, 'full_port_complete': False,
                       'commands': commands, 'targets': targets, 'source_modules': len(order), 'compiled_modules': len(compiled),
                       'reused_modules': len(reused), 'recursive_kernel_checked': True, 'assumption_categories': summary,
                       'kernel_receipt': kernel, 'identity_sha256': expected_identity_sha256}
    if is_partial:
        expected_result.update(schema='rocq_partial_extension_result_v3', resource_contract=partial.resource_contract(),
                               partial_certificate_sha256=origin['certificate_sha256'], partial_preflight_sha256=origin['preflight_sha256'],
                               original_identity_sha256=origin['original_identity_sha256'],
                               scope='fresh partial-origin extension execution only; independent source/correspondence acceptance required')
    else:
        expected_result.update(origin_identity_sha256=origin['identity_sha256'], origin_kernel_result_sha256=origin['kernel_result_sha256'],
                               scope='fresh extension execution evidence only; source/correspondence acceptance remains separate')
    if result != expected_result or any(type(result[k]) is not int for k in ('source_modules', 'compiled_modules', 'reused_modules')):
        fail('whole result reconstruction/counts differ')
    if verify_origin() != origin:
        fail('complete origin changed during review')
    audit.recheck()
    if full.fresh.libraries(prefix) != inventory['library_sha256']:
        fail('complete toolchain inventory changed before review completed')
    code_guard()
    audit.check_bindings()
    return {'schema': 'rocq_completed_extension_readonly_review_v3', 'status': 'execution_evidence_verified',
            'verifier_sha256': SELF_SHA, 'helpers': PINNED, 'driver_sha256': driver, 'build': str(build), 'prefix': str(prefix),
            'anchors': {'result_sha256': expected_result_sha256, 'identity_sha256': expected_identity_sha256,
                        'request_sha256': expected_request_sha256, 'launch_plan': launch},
            'source_plan_sha256': identity['plan_sha256'], 'source_pins_sha256': identity['source_pins_sha256'],
            'targets': targets, 'source_modules': len(order), 'reused_modules': len(reused), 'compiled_modules': len(compiled),
            'commands': commands, 'resource_policies': policies, 'kernel_receipt': kernel, 'assumption_categories': summary,
            'inherited_resource_policies': inherited,
            'inherited_policy_scope': 'Raw inherited policy fields and receipt linkage verified; original configurable CLI resource authorization is not present in b640 identity and is not invented or retrofitted.',
            'metadata_sha256': audit.metadata, 'artifact_sha256': audit.artifacts,
            'path_bindings': audit.bindings,
            'outer_process_exit_status': None, 'compiler_or_kernel_executed': False,
            'proof_acceptance': False, 'full_port_complete': False, 'usable_as_origin': False,
            'scope': 'read-only command/provenance/kernel evidence review; independent mathematical correspondence acceptance remains required'}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('result', 'prefix'):
        parser.add_argument('--' + name, type=Path, required=True)
    for name in ('result-sha256', 'identity-sha256', 'request-sha256'):
        parser.add_argument('--' + name, required=True)
    parser.add_argument('--launch-plan', type=Path)
    parser.add_argument('--launch-plan-sha256')
    args = parser.parse_args()
    report = verify_completed_extension(args.result, args.result_sha256, args.identity_sha256,
                                        args.request_sha256, args.prefix, args.launch_plan, args.launch_plan_sha256)
    print(json.dumps(report, indent=2, sort_keys=True, allow_nan=False))

if __name__ == '__main__':
    main()
