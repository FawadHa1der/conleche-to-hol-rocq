"""Root source-only review of the frozen V3 writer; no runtime entrypoint."""
import ast
import datetime
import hashlib
import json
from pathlib import Path
import stat
import sys

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
P = 'persistent-string-promotion-'
H = E / (P + 'gate-materialization-source-v3')
OLD = E / (P + 'gate-materialization-source-v2')
PEER = C / (P + 'gate-materialization-independent-source-review-v3.json')
OUT = C / (P + 'gate-materialization-root-source-review-v3.json')
SOURCE_SHA = '9847b8bd2c0b364cb9a1580fa7aa763074f0eec42aa5d985d1fbfb5863de7d92'
checked = {}

def read(path, expected=None):
    path = Path(path)
    s = path.lstat()
    assert stat.S_ISREG(s.st_mode) and s.st_nlink == 1
    assert path.resolve(strict=True) == path and s.st_size <= 16 * 2**20
    raw = path.read_bytes()
    d = hashlib.sha256(raw).hexdigest()
    assert expected is None or d == expected, str(path)
    assert (s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns) == tuple(
        getattr(path.lstat(), k) for k in ('st_ino', 'st_size', 'st_mtime_ns', 'st_ctime_ns'))
    checked[str(path)] = d
    return raw

def doc(path, expected=None):
    return json.loads(read(path, expected))

def ref(path):
    return {'path': str(path), 'sha256': checked[str(path)]}

def definitions(source):
    return {n.name: ast.get_source_segment(source, n) for n in ast.parse(source).body
            if isinstance(n, (ast.FunctionDef, ast.ClassDef))}

def main():
    assert len(sys.argv) == 2 and len(sys.argv[1]) == 64
    peer = doc(PEER, sys.argv[1])
    assert peer['schema'] == 'persistent_string_promotion_gate_materialization_independent_source_review_v3'
    assert peer['reviewer'] != 'root' and peer['source_review_passed'] is True
    assert peer['blocking_findings'] == []
    assert all(peer[k] is False for k in ('execution_authorization', 'compiler_launch_authorized', 'proof_acceptance', 'full_port_complete'))
    for p, h in peer['checked_files'].items():
        assert Path(p).is_relative_to(C), 'source/metadata domain only'
        read(p, h)
    manifest = doc(H / 'manifest.json', '1baaff44dea613c01c9e174fe8b8ab381c62f92cebaf177f1482825bdfe8d8b0')
    freeze = doc(H / 'freeze.json', 'ba74cdbb73b4fe40afd8add3d693a4ede9c8751b6e91c59cf0b58bb0bdf44434')
    for p, h in manifest['checked_files'].items():
        raw = read(p, h)
        assert len(raw) == manifest['file_sizes'][p]
    assert freeze['source']['sha256'] == SOURCE_SHA
    old = read(OLD / 'materialize.py', '952e2ccb6da2e62ec218c7ede3e1a439d05260996c68d94828cc438c1e05639e').decode()
    new = read(H / 'materialize.py', SOURCE_SHA).decode()
    assert definitions(old) == definitions(new) and len(definitions(new)) == 32
    allowed = set('SELF ATTEMPT REQUEST ROOT_REVIEW CAPSULE REPORT PREPARATION_ACCEPTANCE BOUNDARY_ACCEPTANCE BOUNDARY_COLLECTION DEST MATERIALIZER MATERIALIZER_SHA MATERIALIZER_REVIEW MATERIALIZER_REVIEW_SHA'.split())
    def filtered(source):
        return [ast.dump(n) for n in ast.parse(source).body if not (
            isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name) and n.targets[0].id in allowed)]
    assert filtered(old) == filtered(new)
    generator_record = doc(H / 'source-generation.json')
    assert set(generator_record['changed_assignments']) == allowed
    actual_assignments = {n.targets[0].id: n.value for n in ast.parse(new).body if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name)}
    for key, value in generator_record['source_parameters'].items():
        node = actual_assignments[key]
        actual = ast.literal_eval(node) if key.endswith('_SHA') else ast.literal_eval(node.args[0])
        assert actual == value
    mat = E / (P + 'boundary-builder-source-v6/materialize_boundary.py')
    read(mat, 'ad1f2a7f47a02e1a6823122e16c463c037ca4bc730fd9c91b0ef1138e47f25cd')
    matroot = C / (P + 'boundary-builder-root-source-review-v6.json')
    mr = doc(matroot, 'e36f17b3559704658800fb9a07eaa101414d656acbb7d10899180b2639f0f280')
    assert mr['source_review_passed'] is True and mr['blocking_findings'] == []
    assert mr['checked_files'][str(mat)] == checked[str(mat)]
    mp = doc(mr['independent_source_review']['path'], mr['independent_source_review']['sha256'])
    assert mp['source_review_passed'] is True and mp['blocking_findings'] == []
    oldcmd = doc(OLD / 'command-template.json')
    cmd = doc(H / 'command-template.json')
    argv = list(oldcmd['argv'])
    argv[5:8] = [str(H / 'materialize.py'), SOURCE_SHA, SOURCE_SHA]
    assert cmd['argv'] == argv and len(argv) == 9 and argv[-1] is None
    expected_cmd = dict(oldcmd, argv=argv, root_request_path=str(C / (P + 'gate-materialization-root-request-v6.json')))
    assert cmd == expected_cmd
    assert argv[4] == read(E / 'hol-completed-audit-failure-preservation-source-v1/exact-source-dispatch-guard.py.txt').decode()
    assert hashlib.sha256(argv[4].encode()).hexdigest() == '3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'
    read(H / 'guard-command-template.json', '9ba19598bf58b01a1821e2e7848db6d96f6cdd03a782589e48074c811920ed1b')
    terminal = doc(H / 'terminal-collection-contract.json')
    assert terminal['poll_fields'] == ['tool', 'arguments', 'tool_result', 'recorded_utc']
    expected_terminal = doc(OLD / 'terminal-collection-contract.json')
    expected_terminal['collection_path'] = str(E / (P + 'gate-materialization-root-launch-v6/tool-terminal-collection.json'))
    expected_terminal['outcome_path'] = str(E / (P + 'gate-materialization-v6/outcome.json'))
    assert terminal == expected_terminal
    request = doc(H / 'root-request-template.json')
    expected_request = doc(OLD / 'root-request-template.json')
    expected_request['source'] = ref(H / 'materialize.py')
    assert request == expected_request
    contract = E / (P + 'boundary-preparation-acceptance-contract-v7.json')
    doc(contract, 'f283b7bcb1758d04bdf91f05b6483842cce416a0492d85058abd04c99a2b4e0c')
    read(Path(__file__).resolve())
    result = {
        'schema': 'persistent_string_promotion_gate_materialization_root_source_review_v3',
        'issuer': 'root', 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'source': ref(H / 'materialize.py'), 'independent_source_review': ref(PEER),
        'source_review_passed': True, 'blocking_findings': [], 'checked_files': dict(sorted(checked.items())),
        'changed_assignments': sorted(allowed), 'changed_existing_definitions': [],
        'other_existing_definitions_unchanged': True,
        'exact_loader_to_main_source_hash_handoff_verified': True,
        'current_acceptance_contract': ref(contract), 'old_acceptance_contract_is_historical': True,
        'actual_gate_issued': False, 'actual_process_scan_performed': False,
        'execution_authorization': False, 'compiler_launch_authorized': False,
        'proof_acceptance': False, 'full_port_complete': False,
    }
    raw = (json.dumps(result, sort_keys=True, indent=2) + '\n').encode()
    OUT.open('xb').write(raw)
    print(json.dumps({'review': str(OUT), 'sha256': hashlib.sha256(raw).hexdigest(), 'checked_files': len(checked), 'source_review_passed': True, 'full_port_complete': False}))

if __name__ == '__main__':
    main()
