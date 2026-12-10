"""Repository-only recovery audit of the interrupted, frozen E7 V6 request.

Never dispatches a capture, opens an installed source/provider, or invokes Lean.
Historical inode identities are retained as history; current byte identities
are checked independently across this recovery read.
"""
from pathlib import Path
import ast
import collections
import contextlib
import copy
import datetime
import hashlib
import io
import json
import os
import socket
import stat
import subprocess
import sys
import types
import zlib
from unittest.mock import patch

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT = C / 'evidence/native-explicit-e7-frontier-recovery-v6'
PINS = {}
DENIED = []

def require(value, message):
    if not value:
        raise ValueError(message)

def identity(st):
    return [st.st_dev, st.st_ino, st.st_mode, st.st_nlink, st.st_size,
            st.st_mtime_ns, st.st_ctime_ns]

def bind(path, expected=None, size=None, retain=False):
    path = Path(path)
    require(path.is_absolute() and path.is_relative_to(C) and path.resolve() == path,
            'only canonical repository inputs')
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and before.st_nlink == 1,
            'regular single-link repository input')
    h = hashlib.sha256(); n = 0; parts = []
    with path.open('rb') as stream:
        require(identity(os.fstat(stream.fileno())) == identity(before), 'opened identity')
        while chunk := stream.read(1024 * 1024):
            h.update(chunk); n += len(chunk)
            if retain:
                parts.append(chunk)
        require(identity(os.fstat(stream.fileno())) == identity(before), 'read identity')
    require(identity(path.lstat()) == identity(before), 'path identity')
    row = {'bytes': n, 'sha256': h.hexdigest(), 'identity': identity(before)}
    require(expected is None or row['sha256'] == expected, 'hash mismatch: ' + str(path))
    require(size is None or row['bytes'] == size, 'size mismatch: ' + str(path))
    require(str(path) not in PINS or PINS[str(path)] == row, 'changed recovery input')
    PINS[str(path)] = row
    return b''.join(parts) if retain else row

def strict(raw):
    def pairs(items):
        out = {}
        for key, value in items:
            require(key not in out, 'duplicate JSON key')
            out[key] = value
        return out
    def reject(_):
        raise ValueError('nonfinite JSON value')
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=reject)

def read(path, expected=None):
    return strict(bind(path, expected, retain=True))

def save(name, value):
    with (OUT / name).open('x') as stream:
        json.dump(value, stream, indent=2, sort_keys=True, allow_nan=False)
        stream.write('\n')

def deny(name):
    def stop(*args, **kwargs):
        DENIED.append(name)
        raise RuntimeError('prohibited pure operation: ' + name)
    return stop

@contextlib.contextmanager
def pure():
    names = ['builtins.open', 'io.open', 'os.open', 'os.stat', 'os.lstat',
             'os.listdir', 'os.scandir', 'os.walk', 'os.readlink', 'os.mkdir',
             'os.makedirs', 'os.unlink', 'os.rename', 'os.replace', 'os.chmod',
             'os.link', 'os.symlink', 'subprocess.Popen', 'subprocess.run',
             'subprocess.call', 'os.system', 'os.fork', 'os.posix_spawn',
             'os.kill', 'os.killpg', 'os.waitpid', 'socket.socket',
             'socket.create_connection']
    with contextlib.ExitStack() as stack:
        for name in names:
            stack.enter_context(patch(name, side_effect=deny(name)))
        yield

def load(name, raw):
    module = types.ModuleType(name)
    module.__file__ = str(C / (name + '.py'))
    sys.modules[name] = module
    exec(compile(raw, module.__file__, 'exec'), module.__dict__)
    return module

def import_rows(header):
    return [{'name': '.'.join(i.name), 'exported': i.exported,
             'meta': i.meta, 'all': i.all} for i in header.imports]

def graph_check(frontier, headers, companion_model):
    nodes = frontier['nodes']
    require(set(nodes) == set(headers), 'complete known header set')
    expected_edges = []
    for name, header in headers.items():
        row = nodes[name]
        require(row['module_header'] == header.is_module and row['prelude'] == header.prelude,
                'header mode')
        require(row['ordered_imports'] == import_rows(header), 'ordered header imports')
        for index, imp in enumerate(import_rows(header)):
            expected_edges.append({'from': name, 'index': index, **imp})
        if name != 'NativeExplicitAuditV1':
            require(row['full_private_source_requirement'] is True and row['hasData'] is True
                    and row['importAll'] is True and row['irPhases'] == 'all'
                    and row['needsIR'] is True, 'private requirements')
    edge_key = lambda r: (r['from'], r['index'])
    require(sorted(expected_edges, key=edge_key) == sorted(frontier['edges'], key=edge_key),
            'complete exact ordered edge records')
    reached = {'NativeExplicitAuditV1'}
    meta = {'NativeExplicitAuditV1': False}
    pending = collections.deque(['NativeExplicitAuditV1'])
    while pending:
        name = pending.popleft()
        if name not in headers:
            continue
        for imp in import_rows(headers[name]):
            child = imp['name']; new_meta = meta[name] or imp['meta']
            if child not in reached or (new_meta and not meta[child]):
                reached.add(child); meta[child] = new_meta or meta.get(child, False)
                pending.append(child)
    missing = reached - set(headers)
    require(set(headers) <= reached, 'unreachable known header')
    require(sorted(missing) == frontier['missing_source_names'], 'exact stopped frontier')
    require(all(nodes[n]['needsIRTrans'] is meta[n] for n in nodes), 'meta fixed point')
    require(frontier['parser_blockers'] == {}, 'parser blocker')
    companions = {r['module']: r for r in frontier['companions']}
    require(len(companions) == len(frontier['companions']) and
            set(companions) == set(nodes) - {'NativeExplicitAuditV1'}, 'companion coverage')
    for name, row in companions.items():
        require(row['source_private_requirement_model'] == companion_model(nodes[name]['module_header']),
                'companion model')
        require(row['actual_provider_root'] is None and row['actual_companion_bytes_or_hashes'] is None,
                'unobserved provider')
        require(row['compiled_ModuleData_isModule_and_imports_must_match_source'] is True,
                'compiled/source correspondence obligation')
    require(frontier['source_header_closure_complete'] is False and
            frontier['compiled_metadata_or_provider_closure_complete'] is False,
            'closure remains open')
    for flag in ['actual_runtime_acceptance', 'proof_acceptance', 'full_port_complete']:
        require(frontier[flag] is False, 'acceptance remains false')
    # Source-header acyclicity is checked separately from the reachability fixed point.
    counts = {n: 0 for n in nodes}
    children = collections.defaultdict(list)
    for row in expected_edges:
        if row['name'] in nodes:
            counts[row['name']] += 1; children[row['from']].append(row['name'])
    ready = collections.deque(n for n, count in counts.items() if count == 0); seen = 0
    while ready:
        node = ready.popleft(); seen += 1
        for child in children[node]:
            counts[child] -= 1
            if counts[child] == 0:
                ready.append(child)
    require(seen == len(nodes), 'source header cycle')
    return {'known_nodes': len(nodes), 'ordered_edges': len(expected_edges),
            'missing_sources': len(missing), 'meta_reachable_nodes': sum(meta[n] for n in nodes),
            'known_graph_acyclic': True}

def main():
    OUT.mkdir(exist_ok=False)
    bind(Path(__file__).absolute())
    request_path = C / 'native-explicit-e7-source-acquisition-request-v6.json'
    request = read(request_path, '66077982445cde7efad850b9ddaf1ef2a0be3d9b68ff424f0e262833a213053b')
    man_path = C / 'evidence/native-explicit-e7-source-design-v5/acquisition-request-manifest.json'
    manifest = read(man_path, '303b5432294fbd9cb4ce7118cac4cd703b268fb46be1704d11dd256dc07defc0')
    for path, row in manifest['files'].items():
        bind(path, row['sha256'], row['bytes'])
    inputs = read(request['input_pin_ledger']['path'], request['input_pin_ledger']['sha256'])
    historical_identity_differences = []
    for path, row in inputs.items():
        current = bind(path, row['sha256'], row['bytes'])
        if current['identity'] != row['identity']:
            historical_identity_differences.append(path)
    require(len(inputs) == 3891, 'complete frozen input ledger')
    frontier = read(request['stopped_frontier']['path'], request['stopped_frontier']['sha256'])
    proposal = read(request['proposal']['path'], request['proposal']['sha256'])
    selected = read(request['selected_inventory_rows']['path'], request['selected_inventory_rows']['sha256'])
    encoded = bind(request['inventory']['path'], request['inventory']['sha256'], 901086, True)
    z = zlib.decompressobj(31); decoded = z.decompress(encoded, 64 * 1024**2 + 1)
    require(len(decoded) <= 64 * 1024**2 and z.eof and not z.unused_data and not z.unconsumed_tail,
            'bounded one-member inventory metadata')
    inventory = strict(decoded)
    require(len(decoded) == 3523201, 'exact decoded metadata length')
    prior = set(); successful = []
    expected_results = {1: '391831f31cbdda21a5767aaf1a0f238d6657d133aad7ddf585acd99ff3533a9f',
                        3: '0e240a80e70806d21197d3078ee962c02a239378379a41f0080c3e704aafe895',
                        4: '8b5820faf8d280b488a97ece632ece04872a3bed23e66799409f4db717cd5904',
                        5: 'a3b58c1431020fd09524932df5e6953536fca2aef83a83476073df534b58113c'}
    for version, digest in expected_results.items():
        base = C / f'evidence/native-explicit-e7-source-capture-v{version}'
        result = read(base / 'result.json', digest)
        clearance = read(base / 'root-clearance.json', result['root_clearance_sha256'])
        old_request = read(base / 'request.json', result['request_sha256'])
        require(clearance['source_only_capture_authorized'] is True and
                result['all_source_bytes_and_identities_unchanged'] is True and
                result['all_exclusive_plain_snapshots_rehashed'] is True,
                'successful capture source authority')
        old_manifest = read(base / 'manifest.json')
        for name, row in old_manifest['files'].items():
            bind(base / name, row['sha256'], row['bytes'])
        require(set(result['files']) == {r['module'] for r in old_request['files']}, 'capture leaf set')
        prior.update(r['original_absolute_path'] for r in old_request['files'])
        successful.append({'version': version, 'files': result['file_count'], 'bytes': result['bytes'],
                           'result_sha256': digest})
    require(len(prior) == 1401, 'successful prior distinct leaf count')
    rows = request['files']
    require(len(rows) == 367 and sum(r['bytes'] for r in rows) == 2676683, 'V6 exact finite size')
    require(rows == proposal['files'] and proposal['authorized'] is False and proposal['executed'] is False,
            'unchanged finite proposal')
    require(len({r['module'] for r in rows}) == 367 and
            {r['module'] for r in rows} == set(frontier['missing_source_names']), 'finite frontier equality')
    require(prior.isdisjoint(r['original_absolute_path'] for r in rows), 'no recapture of prior leaves')
    for row in rows:
        relative = row['module'].replace('.', '/') + '.lean'
        require(row['relative_source'] == relative and row['destination_relative'] == 'sources/nightly/' + relative,
                'exact module source leaf')
        require(row['original_absolute_path'] == request['recorded_source_root'] + relative,
                'exact recorded source path')
        require('..' not in Path(relative).parts and not Path(relative).is_absolute(), 'safe relative leaf')
        key = 'lean-4.37.0-nightly-2026-10-20-linux/src/lean/' + relative
        require(row['inventory_key'] == key and selected[key] == inventory[key], 'exact inventory row')
        require(row['bytes'] == inventory[key]['size'] and row['sha256'] == inventory[key]['sha256'],
                'inventory size and hash')
        incoming = [e for e in frontier['edges'] if e['name'] == row['module']]
        require(row['known_incoming_edges'] == incoming and incoming and
                row['reason'] == 'concrete_import_frontier' and row['current_source_observed'] is False,
                'exact incoming-edge reason')
    require(request['fresh_destination'] == str(C / 'evidence/native-explicit-e7-source-capture-v6'),
            'exclusive V6 destination descriptor')
    require(not Path(request['fresh_destination']).exists(), 'V6 capture already exists')
    require(request['authorized'] is False and request['executed'] is False and
            request['full_port_complete'] is False, 'inert request')
    source5 = bind(C / 'evidence/capture-native-explicit-e7-source-v5.py',
                   '0b7edc620bf201deba291de44735d5503a039adea04a75a5216bbbbc2648187a', retain=True)
    source6 = bind(C / 'evidence/capture-native-explicit-e7-source-v6.py',
                   'dfc06a0e15d567e7fed0da30e03bcdc1abef3c875c3f331250daca49c69c7fc2', retain=True)
    expected6 = source5.decode().replace('v5', 'v6').replace('618', '367').replace('7382441', '2676683').replace(
        '2543c5385e2c3066e477e9eeefc34504c9663d6353738db5236c7a395f59bbec',
        '66077982445cde7efad850b9ddaf1ef2a0be3d9b68ff424f0e262833a213053b')
    require(source6.decode() == expected6, 'only exact V5 to V6 constants changed')
    ast.parse(source6)
    anchor_path = C / 'evidence/native-explicit-e7-private-source-anchors-v1.json'
    anchors = read(anchor_path, '14f8479b6c1de8e41fbb32a28e6a1e42fd9fcf0d49d97faa216b2a542ddc1a35')
    for row in anchors['anchors']:
        raw = bind(row['path'], row['source_sha256'], retain=True)
        span = b''.join(raw.splitlines(keepends=True)[row['first_line'] - 1:row['last_line']])
        require(hashlib.sha256(span).hexdigest() == row['span_sha256'] and span.decode() == row['text'],
                'exact frontend/private source span')
    buffers = {}
    for name, row in frontier['nodes'].items():
        if row['source_class'] == 'project_source':
            base = 'native-explicit-header-census-v1' if row['package'] == 'conagua' else 'native-explicit-projection-input-capture-v1'
            path = C / 'evidence' / base / 'sources' / row['package'] / row['source_relative']
        else:
            path = Path(row['snapshot'])
        require('native-explicit-e7-source-capture-v2' not in str(path), 'failed V2 source excluded')
        buffers[name] = bind(path, row['source_sha256'], retain=True)
    core_raw = bind(C / 'native_helper_semantics_core_v2.py', retain=True)
    model_raw = bind(C / 'native_explicit_e7_private_requirements_v1.py',
                     '700a1da709db7dc4ad4ae28e1a2c3dbbde16fc9f4956f7928df91bca251281d3', retain=True)
    with pure():
        core = load('e7_recovery_semantics_core', core_raw)
        model = load('e7_recovery_private_model', model_raw)
        headers = {name: core.parse_header(raw) for name, raw in buffers.items()}
        for header in headers.values():
            model.validate_source_header(header.is_module, import_rows(header))
        checked = graph_check(frontier, headers, model.companion_requirements)
        formula_cases = 0
        for parent_meta in [False, True]:
            for exported in [False, True]:
                for meta in [False, True]:
                    for all_flag in [False, True]:
                        actual = model.private_import_step(
                            {'importAll': True, 'isExported': False, 'needsData': True, 'needsIRTrans': parent_meta},
                            {'isExported': exported, 'isMeta': meta, 'importAll': all_flag})
                        require(actual == {'importAll': True, 'isExported': False, 'needsData': True,
                                           'needsIRTrans': parent_meta or meta, 'needsIR': True, 'irPhases': 'all'},
                                'selected private formulas')
                        formula_cases += 1
        refusals = []
        mutations = [('missing_edge', lambda d: d['edges'].pop()),
                     ('duplicate_edge', lambda d: d['edges'].append(copy.deepcopy(d['edges'][0]))),
                     ('changed_import_index', lambda d: d['edges'][0].update(index=999999)),
                     ('omitted_frontier', lambda d: d['missing_source_names'].pop()),
                     ('invented_frontier', lambda d: d['missing_source_names'].append('Invented.Missing')),
                     ('missing_companion', lambda d: d['companions'].pop()),
                     ('invented_provider', lambda d: d['companions'][0].update(actual_provider_root='invented')),
                     ('source_closure_promotion', lambda d: d.update(source_header_closure_complete=True)),
                     ('provider_closure_promotion', lambda d: d.update(compiled_metadata_or_provider_closure_complete=True)),
                     ('runtime_promotion', lambda d: d.update(actual_runtime_acceptance=True)),
                     ('proof_promotion', lambda d: d.update(proof_acceptance=True)),
                     ('full_port_promotion', lambda d: d.update(full_port_complete=True))]
        for label, change in mutations:
            candidate = copy.deepcopy(frontier); change(candidate)
            try:
                graph_check(candidate, headers, model.companion_requirements)
            except ValueError:
                refusals.append(label)
            else:
                raise ValueError('mutation accepted: ' + label)
        try:
            model.validate_source_header(True, [{'name': 'X', 'exported': True, 'meta': False, 'all': True}])
        except ValueError:
            refusals.append('frontend_public_all')
        else:
            raise ValueError('forbidden frontend modifier accepted')
    require(not DENIED, 'no prohibited operations')
    # Recheck all current observed inputs. No prior historical inode assertion is repaired.
    for path, row in list(PINS.items()):
        bind(path, row['sha256'], row['bytes'])
    report = {'schema': 'native_explicit_e7_frontier_recovery_v6',
              'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
              'source_recovery_passed': True, 'blocking_findings': [],
              'request': {'path': str(request_path), 'sha256': PINS[str(request_path)]['sha256']},
              'capture_helper_sha256': hashlib.sha256(source6).hexdigest(),
              'frozen_3891_input_bytes_rechecked': True, 'checked_inputs': len(PINS),
              'historical_identity_differences': historical_identity_differences,
              'historical_identity_differences_not_rewritten_or_used_as_current_identity': True,
              'all_current_read_identities_stable': True, 'successful_capture_chain': successful,
              'failed_V2_sources_unused': True, 'decoded_inventory_bytes': len(decoded),
              'finite_request_files': 367, 'finite_request_bytes': 2676683,
              'prior1401_source_leaves_disjoint': True,
              'graph': checked, 'project_nodes': 536, 'distribution_nodes': 1441,
              'all_known_headers_module_system_except_external_root': all(h.is_module for n, h in headers.items() if n != 'NativeExplicitAuditV1'),
              'source_anchor_count': len(anchors['anchors']),
              'private_formula_cases': formula_cases, 'positive_graph_cases': 1,
              'negative_cases': refusals, 'prohibited_pure_accesses': DENIED,
              'V6_helper_dispatch_or_source_capture_performed': False,
              'root_exact_capture_clearance_still_required': True,
              'source_header_closure_complete': False,
              'actual_provider_or_companion_or_runtime_observed': False,
              'proof_acceptance': False, 'runtime_acceptance': False, 'full_port_complete': False}
    save('checked-inputs.json', PINS)
    save('recovery-report.json', report)
    paths = [OUT / 'checked-inputs.json', OUT / 'recovery-report.json', Path(__file__).absolute()]
    save('manifest.json', {'schema': 'native_explicit_e7_recovery_manifest_v6',
         'files': {str(p): {'bytes': p.stat().st_size, 'sha256': hashlib.sha256(p.read_bytes()).hexdigest()} for p in paths},
         'source_only': True, 'proof_acceptance': False, 'runtime_acceptance': False, 'full_port_complete': False})
    print(json.dumps({'checked_inputs': len(PINS), 'graph': checked, 'request_files': 367,
                      'request_bytes': 2676683, 'historical_identity_difference_count': len(historical_identity_differences),
                      'formula_cases': formula_cases, 'negative_cases': len(refusals),
                      'report_sha256': hashlib.sha256((OUT / 'recovery-report.json').read_bytes()).hexdigest(),
                      'manifest_sha256': hashlib.sha256((OUT / 'manifest.json').read_bytes()).hexdigest(),
                      'full_port_complete': False}), flush=True)

if __name__ == '__main__':
    main()
