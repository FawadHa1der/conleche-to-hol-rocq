"""Seal retained source closure and exact additive paths, never runtime authority."""
from pathlib import Path
import collections
import hashlib
import json
import os
import stat

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
OUT = E / 'native-explicit-e7-literal-source-closure-v18'
SELF = E / 'freeze-native-explicit-e7-literal-source-closure-v18.py'
FIELDS = ('dev', 'ino', 'mode', 'nlink', 'size', 'mtime_ns', 'ctime_ns')


def require(value, message):
    if not value:
        raise ValueError(message)


def identity(s):
    return dict(zip(FIELDS, (s.st_dev, s.st_ino, s.st_mode, s.st_nlink,
                            s.st_size, s.st_mtime_ns, s.st_ctime_ns)))


def relative(p):
    return str(p.relative_to(R))


def canonical(p):
    require(p.is_absolute() and p.resolve() == p, 'noncanonical selected path')
    p.relative_to(R)
    for parent in p.parents:
        require(stat.S_ISDIR(parent.lstat().st_mode), 'nondirectory ancestor')


def digest(p):
    canonical(p)
    a = p.lstat()
    require(stat.S_ISREG(a.st_mode) and a.st_nlink == 1, 'nonregular or linked file')
    require(a.st_size <= 32 * 1024**2, 'source-evidence per-file byte cap')
    h = hashlib.sha256()
    length = 0
    fd = os.open(p, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, 'rb') as f:
        require(identity(os.fstat(f.fileno())) == identity(a), 'opened identity changed')
        while True:
            chunk = f.read(1024**2)
            if not chunk:
                break
            h.update(chunk)
            length += len(chunk)
        require(identity(os.fstat(f.fileno())) == identity(a), 'descriptor changed')
    require(identity(p.lstat()) == identity(a) and length == a.st_size, 'selected leaf changed')
    return {'bytes': length, 'sha256': h.hexdigest()}, identity(a)


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()


def save(name, value):
    raw = value if isinstance(value, bytes) else encoded(value)
    with (OUT / name).open('xb') as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())


def members(p):
    canonical(p)
    s = p.lstat()
    if stat.S_ISREG(s.st_mode):
        require(s.st_nlink == 1 and p.suffix in {'.lean', '.json', '.py', '.log', '.stderr', '.md'},
                'non-source/evidence member')
        return [relative(p)]
    require(stat.S_ISDIR(s.st_mode), 'nonregular selected root')
    result = []
    for q in sorted(p.iterdir()):
        result.extend(members(q))
        require(len(result) <= 10000, 'selected membership cap')
    return result


def run():
    OUT.mkdir(exist_ok=False)
    for p in [C / 'native-explicit-e7-source-acquisition-request-v19.json',
              C / 'native-explicit-e7-source-acquisition-root-clearance-v19.json',
              E / 'capture-native-explicit-e7-source-v19.py',
              E / 'native-explicit-e7-source-capture-v19']:
        require(not p.exists(), 'no future source-acquisition packet at closure')
    bases = [
        (E / 'native-explicit-e7-portable-stage-v1/files.json',
         'ea067ef609318b3465eb7c87e98757eaa5ae7e170e97354e6abb4c1eef8eea89', '542d1ca2'),
        (E / 'native-explicit-e7-portable-stage-v3/files.json',
         '8638399e5a56e34eb048068963386a63ab8d0aa9f7786e3eea60ce19f052c375', '1d509402'),
    ]
    base_files = {}
    base_records = []
    for path, expected, commit in bases:
        row, _ = digest(path)
        require(row['sha256'] == expected, 'exact base file index')
        index = json.loads(path.read_bytes())['files']
        require(not (set(index) & set(base_files)), 'base payload overlap')
        base_files.update(index)
        base_records.append({'path': relative(path), **row, 'root_reported_commit': commit,
                             'payload_file_count': len(index)})
    roots = [SELF, C / 'NATIVE_EXPLICIT_E7_LITERAL_SOURCE_CLOSURE_V18.md']
    for v in range(16, 19):
        roots += [C / f'native-explicit-e7-source-acquisition-root-clearance-v{v}.json',
                  E / f'native-explicit-e7-source-capture-v{v}',
                  E / f'native-explicit-e7-source-capture-v{v}.log',
                  E / f'native-explicit-e7-source-capture-v{v}.stderr',
                  E / f'native-explicit-e7-source-capture-v{v}-tool-collection.json',
                  E / f'derive-native-explicit-e7-source-frontier-v{v}.py',
                  E / f'native-explicit-e7-source-design-v{v}',
                  E / f'native-explicit-e7-source-frontier-successor-source-v{v}.json',
                  E / f'native-explicit-e7-source-frontier-v{v}.log',
                  E / f'native-explicit-e7-source-frontier-v{v}.stderr',
                  E / f'native-explicit-e7-source-frontier-v{v}-tool-collection.json']
    for v in (17, 18):
        roots += [C / f'native-explicit-e7-source-acquisition-request-v{v}.json',
                  E / f'capture-native-explicit-e7-source-v{v}.py']
    roots = sorted(roots)
    require(len(roots) == len(set(roots)), 'duplicate selected root')
    membership = {relative(p): members(p) for p in roots}
    files, identities = {}, {}
    for names in membership.values():
        for name in names:
            require(name not in files and name not in base_files, 'selected payload overlaps history')
            files[name], identities[name] = digest(R / name)
    require(sum(row['bytes'] for row in files.values()) <= 128 * 1024**2, 'packet byte cap')
    authorities = {**base_files, **files}

    def read(p):
        name = relative(p)
        require(name in authorities, 'read outside selected or exact base metadata')
        raw = p.read_bytes()
        require({'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()} == authorities[name],
                'changed authority bytes')
        return json.loads(raw)

    outside_references = {}

    def reference(p, expected):
        path = Path(p)
        name = relative(path) if path.is_absolute() else str(path)
        if name in authorities:
            require(authorities[name]['sha256'] == expected, 'historical authority reference')
        else:
            require(name.startswith('verification/cloud/'), 'outside repository reference')
            require(name not in outside_references or outside_references[name] == expected,
                    'outside reference disagreement')
            outside_references[name] = expected

    capture_rows = []
    for v in range(16, 19):
        base = E / f'native-explicit-e7-source-capture-v{v}'
        request_path = C / f'native-explicit-e7-source-acquisition-request-v{v}.json'
        clearance_path = C / f'native-explicit-e7-source-acquisition-root-clearance-v{v}.json'
        helper_path = E / f'capture-native-explicit-e7-source-v{v}.py'
        request, clearance = read(request_path), read(clearance_path)
        result, manifest = read(base / 'result.json'), read(base / 'manifest.json')
        require(result['request_sha256'] == authorities[relative(request_path)]['sha256'] == clearance['request']['sha256'], 'request binding')
        require(result['root_clearance_sha256'] == authorities[relative(clearance_path)]['sha256'], 'clearance binding')
        require(clearance['helper']['sha256'] == authorities[relative(helper_path)]['sha256'], 'helper binding')
        require(result['file_count'] == request['counts']['total_files'] == clearance['file_count'], 'capture count')
        require(result['bytes'] == request['counts']['total_bytes'] == clearance['total_bytes'], 'capture byte count')
        for name in ['all_exclusive_plain_snapshots_rehashed', 'all_source_bytes_and_identities_unchanged', 'no_dynamic_extension']:
            require(result[name] is True, 'capture guard')
        for name in ['runtime_acceptance', 'proof_acceptance', 'full_port_complete']:
            require(result[name] is False, 'capture acceptance gate')
        require(set(result['files']) == {row['module'] for row in request['files']}, 'capture exact leaves')
        for row in result['files'].values():
            p = Path(row['snapshot'])
            name = relative(p) if p.is_absolute() else str(p)
            require(files[name] == {'bytes': row['bytes'], 'sha256': row['sha256']}, 'retained leaf binding')
        for name, row in manifest['files'].items():
            require(files[relative(base / name)] == row, 'capture manifest binding')
        for name, expected in clearance['checked_files'].items():
            reference(name, expected)
        collection = read(E / f'native-explicit-e7-source-capture-v{v}-tool-collection.json')
        require(collection['collection']['tool_result']['exit_code'] == 0, 'capture exit collection')
        calculation = read(E / f'native-explicit-e7-source-frontier-v{v}-tool-collection.json')
        require(calculation['collection'][-1]['tool_result']['exit_code'] == 0, 'calculation terminal collection')
        capture_rows.append({'version': v, 'files': result['file_count'], 'bytes': result['bytes'],
                             'result_sha256': files[relative(base / 'result.json')]['sha256'],
                             'manifest_sha256': files[relative(base / 'manifest.json')]['sha256']})
    for v in (16, 17):
        for name, row in read(E / f'native-explicit-e7-source-design-v{v}/acquisition-request-manifest.json')['files'].items():
            reference(name, row['sha256'])
    design = E / 'native-explicit-e7-source-design-v18'
    summary = read(design / 'summary.json')
    expected = {'checked_inputs': 4939, 'distribution_nodes': 2424, 'full_port_complete': False,
                'inventory_Lean_source_entries': 2596, 'known_edges': 14263, 'known_nodes': 2961,
                'missing_sources': 0, 'parser_blockers': {}, 'project_nodes': 536,
                'proposal_bytes': 0, 'proposal_files': 0, 'retained_distribution_sources': 2440}
    require(summary == expected, 'exact closed source summary')
    proposal = read(design / 'source-acquisition-proposal.json')
    require(proposal['files'] == [] and proposal['file_count'] == 0 and proposal['bytes'] == 0,
            'empty next acquisition frontier')
    frontier = read(design / 'source-frontier.json')
    require(frontier['source_header_closure_complete'] is True and frontier['missing_source_names'] == [] and
            frontier['parser_blockers'] == {}, 'literal header closure')
    for name in ['compiled_metadata_or_provider_closure_complete', 'actual_runtime_acceptance',
                 'proof_acceptance', 'full_port_complete']:
        require(frontier[name] is False, 'later gate must remain open')
    nodes, edges = frontier['nodes'], frontier['edges']
    require(len(nodes) == 2961 and len(edges) == 14263 and len(frontier['companions']) == 2960, 'graph sizes')
    root = 'NativeExplicitAuditV1'
    require(root in nodes and nodes[root]['module_header'] is False, 'external nonmodule root')
    expected_edges = []
    for name, row in nodes.items():
        for index, imp in enumerate(row['ordered_imports']):
            expected_edges.append({'from': name, 'index': index, **imp})
    key = lambda row: (row['from'], row['index'])
    require(sorted(edges, key=key) == sorted(expected_edges, key=key), 'ordered source-edge consistency')
    adjacency = collections.defaultdict(list)
    indegree = dict.fromkeys(nodes, 0)
    for edge in edges:
        require(edge['from'] in nodes and edge['name'] in nodes, 'closed graph endpoint')
        adjacency[edge['from']].append(edge)
        indegree[edge['name']] += 1
    queue = collections.deque(name for name, degree in indegree.items() if degree == 0)
    visited = []
    while queue:
        name = queue.popleft()
        visited.append(name)
        for edge in adjacency[name]:
            indegree[edge['name']] -= 1
            if indegree[edge['name']] == 0:
                queue.append(edge['name'])
    require(len(visited) == len(nodes), 'literal source import graph acyclic')
    reached = {}
    queue = collections.deque([(root, False)])
    while queue:
        name, meta = queue.popleft()
        if name in reached and (reached[name] or not meta):
            continue
        reached[name] = meta or reached.get(name, False)
        for edge in adjacency[name]:
            queue.append((edge['name'], meta or edge['meta']))
    require(set(reached) == set(nodes), 'every source node root-reachable')
    require(all(nodes[name]['needsIRTrans'] == meta for name, meta in reached.items()), 'source meta fixed point')
    imported = [row for name, row in nodes.items() if name != root]
    require(all(row['full_private_source_requirement'] is True and row['hasData'] is True and
                row['importAll'] is True and row['needsIR'] is True and row['irPhases'] == 'all'
                for row in imported), 'frozen transitive private requirement fields')
    require(all(row['actual_provider_root'] is None and row['actual_companion_bytes_or_hashes'] is None
                for row in frontier['companions']), 'no fabricated actual provider evidence')
    for p in roots:
        require(membership[relative(p)] == members(p), 'selected membership changed')
    for name, row in files.items():
        again, observed = digest(R / name)
        require(again == row and observed == identities[name], 'second hash or identity mismatch')
    save('files.json', {'schema': 'native_explicit_e7_literal_source_closure_files_v18', 'files': files})
    save('identities.json', {'schema': 'native_explicit_e7_literal_source_closure_identities_v18',
                             'fields': list(FIELDS), 'local_observations_only': True, 'files': identities})
    record = {'schema': 'native_explicit_e7_literal_source_closure_v18',
              'scope': 'Literal retained-source closure under frozen parser/model; independent root review pending.',
              'base_packets': base_records, 'successful_additive_captures': capture_rows,
              'root_count': len(roots), 'file_count': len(files), 'bytes': sum(row['bytes'] for row in files.values()),
              'roots': [{'path': name, 'file_count': len(names), 'bytes': sum(files[n]['bytes'] for n in names),
                         'canonical_member_index_sha256': hashlib.sha256(encoded({n: files[n] for n in names})).hexdigest()}
                        for name, names in membership.items()],
              'historical_references_outside_E7_packets_not_read_here': outside_references,
              'summary': summary, 'source_frontier': {'path': relative(design / 'source-frontier.json'),
                                                      **files[relative(design / 'source-frontier.json')]},
              'all_selected_bytes_rehashed_twice': True, 'seven_leaf_identity_fields_unchanged': True,
              'selected_membership_checked_twice': True, 'payload_disjoint_from_base_packets': True,
              'ordered_graph_edges_root_reachability_acyclicity_and_meta_fixedpoint_checked': True,
              'all_imported_module_system_source_headers': all(row['module_header'] for row in imported),
              'source_header_closure_complete': True, 'source_acquisition_stopped': True,
              'no_V19_request_helper_clearance_or_capture': True, 'failed_capture_V2_preserved_and_unused': True,
              'definition_level_semantic_correspondence_complete': False,
              'compiled_metadata_or_provider_closure_complete': False,
              'actual_staging_or_commit_performed': False, 'actual_tool_provider_artifact_process_lock_archive_access': False,
              'root_independent_source_closure_review_complete': False,
              'proof_acceptance': False, 'runtime_acceptance': False, 'full_port_complete': False}
    save('closure.json', record)
    metadata = [relative(OUT / n) for n in ['files.json', 'identities.json', 'closure.json',
                                           'stage-paths.nul', 'stage-paths.txt', 'manifest.json']]
    metadata += [relative(E / n) for n in ['native-explicit-e7-literal-source-closure-v18.log',
                                          'native-explicit-e7-literal-source-closure-v18.stderr',
                                          'native-explicit-e7-literal-source-closure-v18-tool-collection.json']]
    stage_paths = sorted(list(files) + metadata)
    require(len(stage_paths) == len(set(stage_paths)), 'exact stage paths unique')
    require(all('\x00' not in name and '\n' not in name for name in stage_paths), 'path encoding')
    save('stage-paths.nul', b''.join(name.encode() + b'\x00' for name in stage_paths))
    save('stage-paths.txt', ('\n'.join(stage_paths) + '\n').encode())
    print(json.dumps({'payload_roots': len(roots), 'payload_files': len(files), 'payload_bytes': record['bytes'],
                      'stage_file_count': len(stage_paths), 'source_nodes': len(nodes), 'source_edges': len(edges),
                      'checked_frontier_inputs': 4939, 'source_header_closure_complete': True,
                      'definition_level_semantic_correspondence_complete': False,
                      'compiled_metadata_or_provider_closure_complete': False,
                      'runtime_acceptance': False, 'proof_acceptance': False, 'full_port_complete': False}, sort_keys=True))


if __name__ == '__main__':
    run()
