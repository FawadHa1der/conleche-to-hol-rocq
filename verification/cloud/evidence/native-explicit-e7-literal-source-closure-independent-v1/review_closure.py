"""Independent retained-source checks; never executes the historical deriver or a prover."""
import builtins
import collections
import contextlib
import copy
import dataclasses
import hashlib
import io
import json
import math
import os
from pathlib import Path
import re
import socket
import stat
import subprocess
import sys
import tomllib
import types
from unittest.mock import patch
import zlib

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
E = C / 'evidence'
OUT = Path(__file__).resolve().parent
PACK = E / 'native-explicit-e7-literal-source-closure-v18'
DESIGN = E / 'native-explicit-e7-source-design-v18'
CHECKED = {}
BUFFERS = {}
DENIED = []
ROOT_NAME = 'NativeExplicitAuditV1'
GZIP_PATH = C / 'evidence/native-toolchain-v1/install-20261203T230454Z-ud4m4adg/conagua-inventory.json.gz'

def require(value, reason):
    if not value: raise ValueError(reason)

def strict(raw):
    def pairs(rows):
        result = {}
        for key, value in rows:
            require(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=lambda _: (_ for _ in ()).throw(ValueError('nonfinite JSON')))

def identity(s): return [s.st_dev, s.st_ino, s.st_mode, s.st_nlink, s.st_size, s.st_mtime_ns, s.st_ctime_ns]

def bind(path, expected=None, size=None, retain=False):
    p = Path(path)
    if not p.is_absolute(): p = ROOT / p
    require(p.is_relative_to(C) and p.resolve(strict=True) == p, 'repository source/evidence path only')
    require(p.suffix in {'.lean', '.json', '.py', '.toml', '.md', '.log', '.stderr', '.txt', '.nul'} or p == GZIP_PATH, 'source/metadata suffix only')
    a = p.lstat(); require(stat.S_ISREG(a.st_mode) and a.st_nlink == 1, 'regular single-link file')
    h = hashlib.sha256(); n = 0; parts = []
    with p.open('rb') as stream:
        while chunk := stream.read(1048576):
            h.update(chunk); n += len(chunk)
            if retain: parts.append(chunk)
    require(identity(a) == identity(p.lstat()), 'source changed during read')
    row = dict(bytes=n, sha256=h.hexdigest(), identity=identity(a))
    require(expected is None or row['sha256'] == expected, 'digest mismatch ' + str(p))
    require(size is None or n == size, 'byte count mismatch ' + str(p))
    require(str(p) not in CHECKED or CHECKED[str(p)] == row, 'source changed between reads')
    CHECKED[str(p)] = row
    if retain: BUFFERS[str(p)] = b''.join(parts); return BUFFERS[str(p)]
    return row

def read(path, expected=None): return strict(bind(path, expected, retain=True))

def write(name, value):
    raw = (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + '\n').encode()
    p = OUT / name
    with p.open('xb') as stream: stream.write(raw)
    return dict(path=str(p.relative_to(ROOT)), bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest())

def decode_inventory(raw, cap=64*1024**2):
    require(type(raw) is bytes and type(cap) is int and cap >= 0, 'bounded gzip inputs')
    z = zlib.decompressobj(16 + zlib.MAX_WBITS)
    decoded = z.decompress(raw, cap + 1)
    require(len(decoded) <= cap and z.eof and not z.unused_data and not z.unconsumed_tail, 'one-member bounded gzip EOF')
    return strict(decoded), len(decoded)

def deny(*args, **kwargs):
    DENIED.append('forbidden side effect')
    raise RuntimeError('side effect forbidden in pure source-model phase')

@contextlib.contextmanager
def pure():
    names = ['builtins.open', 'io.open', 'os.open', 'os.stat', 'os.lstat', 'os.listdir',
        'os.scandir', 'os.walk', 'os.readlink', 'os.mkdir', 'os.makedirs', 'os.unlink',
        'os.rename', 'os.replace', 'os.system', 'subprocess.Popen', 'subprocess.run',
        'socket.socket', 'socket.create_connection']
    with contextlib.ExitStack() as stack:
        for name in names: stack.enter_context(patch(name, side_effect=deny))
        yield

def load_module(name, raw):
    module = types.ModuleType(name); module.__file__ = '<pinned in-memory source>'
    sys.modules[name] = module
    exec(compile(raw, module.__file__, 'exec'), module.__dict__)
    return module

def imports(header):
    return [dict(name='.'.join(x.name), exported=x.exported, meta=x.meta, all=x.all) for x in header.imports]

def check_graph(nodes, edges, root=ROOT_NAME):
    require(type(nodes) is dict and root in nodes and type(edges) is list, 'graph shape/root')
    outgoing = {name: [] for name in nodes}
    for edge in edges:
        require(type(edge) is dict and set(edge) == {'from', 'index', 'name', 'exported', 'meta', 'all'}, 'closed edge shape')
        require(type(edge['index']) is int and edge['index'] >= 0, 'edge index primitive Nat')
        require(type(edge['from']) is str and type(edge['name']) is str and edge['from'] in nodes and edge['name'] in nodes, 'closed edge endpoints')
        require(all(type(edge[k]) is bool for k in ('exported', 'meta', 'all')), 'edge primitive Bool')
        outgoing[edge['from']].append(edge)
    for name, row in nodes.items():
        expected = [dict(**imp, **{'from': name, 'index': i}) for i, imp in enumerate(row['ordered_imports'])]
        require(outgoing[name] == expected, 'ordered per-source edges including duplicates')
        require(type(row['needsIRTrans']) is bool, 'meta fixed-point primitive Bool')
    # Independent iterative depth-first proof of acyclicity and root reachability.
    colors = {}; finish = []; stack = [(root, False)]
    while stack:
        name, leaving = stack.pop()
        if leaving:
            colors[name] = 2; finish.append(name); continue
        if colors.get(name) == 2: continue
        require(colors.get(name) != 1, 'cycle')
        colors[name] = 1; stack.append((name, True))
        for edge in reversed(outgoing[name]):
            child = edge['name']; require(colors.get(child) != 1, 'cycle edge')
            if colors.get(child) != 2: stack.append((child, False))
    require(set(colors) == set(nodes), 'unreachable source node')
    # Meta truth is reachability from targets of a meta edge, not the author's revisit queue.
    meta = set(); pending = [edge['name'] for edge in edges if edge['meta']]
    while pending:
        name = pending.pop()
        if name in meta: continue
        meta.add(name); pending.extend(edge['name'] for edge in outgoing[name])
    require(all(row['needsIRTrans'] is (name in meta) for name, row in nodes.items()), 'least meta fixed point')
    return dict(nodes=len(nodes), edges=len(edges), root_reachable=len(colors), acyclic=True,
        meta_true=len(meta), meta_false=len(nodes)-len(meta), ordered_edge_indices_checked=True)

def check_private(nodes, companions, model, root=ROOT_NAME):
    require(type(companions) is list and len(companions) == len(nodes)-1, 'complete companion rows')
    require([r['module'] for r in companions] == sorted(set(nodes)-{root}), 'unique sorted companion membership')
    for name, row in nodes.items():
        require(type(row['module_header']) is bool and type(row['prelude']) is bool, 'header primitive Bool')
        for key in ('full_private_source_requirement', 'hasData', 'importAll', 'needsIR'):
            require(type(row[key]) is bool and row[key] is (name != root), 'private transitive field')
        require(row['irPhases'] == (None if name == root else 'all'), 'all IR phases required')
    for row in companions:
        name = row['module']; node = nodes[name]
        expected = dict(module=name, source_sha256=node['source_sha256'],
            module_header_from_retained_source=node['module_header'],
            required_ordered_olean_parts=['olean', 'olean.server', 'olean.private'] if node['module_header'] else ['olean'],
            required_ordered_ir_parts=['ir.sig', 'ir'] if node['module_header'] else None,
            source_private_requirement_model=model.companion_requirements(node['module_header']),
            actual_provider_root=None, actual_companion_bytes_or_hashes=None,
            compiled_ModuleData_isModule_and_imports_must_match_source=True,
            legacy_ir_sig_lookup_and_absence_must_be_observed=not node['module_header'],
            E3_E6_IR_producer=node.get('E3_E6_IR_producer'))
        require(row == expected, 'exact source-model companion requirements and null actual evidence')

def main():
    manifest = read(PACK / 'manifest.json', '726fa2aa1bb3b911365c45b6b2f38ec6eb54f507a240bfe94bc3e51dbafaad2a')
    closure = read(PACK / 'closure.json', 'a0f1f0231111c86e4c76c47e58ef4ae0dbf4e235954534bd885d46a1f51f490b')
    index = read(PACK / 'files.json', '0fbc308024e13fa607a84a9eb04286c9990d476f0aafc848636990a4417587d8')['files']
    for path, row in {**index, **manifest['metadata_files']}.items(): bind(path, row['sha256'], row['bytes'])
    require(len(index) == manifest['payload_file_count'] == 78, 'additive payload count')
    require(sum(r['bytes'] for r in index.values()) == manifest['payload_bytes'] == 38657683, 'payload bytes')
    bases = {}
    for base in closure['base_packets']:
        files = read(base['path'], base['sha256'])['files']
        require(len(files) == base['payload_file_count'] and not set(files)&set(bases), 'base index sizes/disjointness')
        bases.update(files)
    require(not set(index)&set(bases), 'additive payload overlaps history')
    stage = bind(PACK / 'stage-paths.nul', retain=True)
    require(stage.endswith(b'\0'), 'NUL stage list terminal')
    names = stage[:-1].decode().split('\0')
    expected_stage = sorted(set(index)|set(manifest['metadata_files'])|{str((PACK/'manifest.json').relative_to(ROOT))})
    require(names == expected_stage and len(names) == 87, 'exact ordered stage membership')
    require(bind(PACK / 'stage-paths.txt', retain=True) == ('\n'.join(names)+'\n').encode(), 'text/NUL stage list correspondence')
    pins = read(DESIGN / 'input-pins.json')
    require(len(pins) == 4939, 'exact author input count')
    historical_identity_equal = 0
    for path, row in pins.items():
        got = bind(path, row['sha256'], row['bytes'])
        historical_identity_equal += got['identity'] == row['identity']
    require(not any('/native-explicit-e7-source-capture-v2/' in p for p in pins), 'failed capture excluded from frontier inputs')
    frontier = read(DESIGN / 'source-frontier.json', '2b31ef124e68e70ea64cac14eee3a1901af5e82f79ee82504141bf3c37ebf1e5')
    summary = read(DESIGN / 'summary.json')
    require(summary == closure['summary'], 'summary/closure exact binding')
    require(frontier['source_header_closure_complete'] is True and frontier['missing_source_names'] == [] and frontier['parser_blockers'] == {} and frontier['missing_source_companion_requirements'] == {}, 'closed source frontier only')
    for key in ('compiled_metadata_or_provider_closure_complete', 'actual_runtime_acceptance', 'proof_acceptance', 'full_port_complete'):
        require(frontier[key] is False, 'open non-source gate')
    proposal = read(DESIGN / 'source-acquisition-proposal.json')
    require(proposal['files'] == [] and proposal['file_count'] == proposal['bytes'] == 0 and proposal['authorized'] is False and proposal['executed'] is False, 'empty unexecuted next proposal')
    require(read(DESIGN / 'selected-inventory-rows.json') == {}, 'no requested extra source')
    encoded = bind(GZIP_PATH, '085277597d0c720120b81d3876047a82be1f07212e8927134c526f6071f702f4', 901086, retain=True)
    inventory, decoded_bytes = decode_inventory(encoded)
    require(decoded_bytes == 3523201, 'decoded metadata byte count')
    prefix = 'lean-4.37.0-nightly-2026-10-20-linux/src/lean/'
    installed = {}
    for key, row in inventory.items():
        if key.startswith(prefix) and key.endswith('.lean'):
            relative = key[len(prefix):]; name = relative.removeprefix('lake/')[:-5].replace('/', '.')
            require(name not in installed, 'unambiguous distribution module')
            installed[name] = dict(relative=relative, sha256=row['sha256'], bytes=row['size'])
    require(len(installed) == 2596, 'distribution source inventory entries')
    retained = {}
    def retain(relative, row):
        name = relative.removeprefix('lake/')[:-5].replace('/', '.'); expected = installed[name]
        snapshot = Path(row['snapshot']); snapshot = snapshot if snapshot.is_absolute() else ROOT/snapshot
        require(str(snapshot) in pins and '/source-capture-v2/' not in str(snapshot), 'retained successful source pin')
        require(row['sha256'] == expected['sha256'] == pins[str(snapshot)]['sha256'], 'selected inventory/source hash binding')
        require(pins[str(snapshot)]['bytes'] == expected['bytes'], 'selected source byte count')
        retained.setdefault(name, set()).add(str(snapshot))
    provenance = read(E / 'native-tool-observer-interface-v1/source-acquisition.json')
    for row in provenance['sources'].values():
        if row['project'] == 'conagua': retain(row['relative_source'], row)
    for version in range(1,7):
        acquisition = read(E / f'native-explicit-theorem-audit-source-v1/selected-source-acquisition-v{version}.json')
        require(acquisition['inventory']['sha256'] == pins[str(GZIP_PATH)]['sha256'], 'theorem source inventory authority')
        for relative, row in acquisition['files'].items(): retain(relative, row)
    capture_versions = [1]+list(range(3,19))
    for version in capture_versions:
        base = E / f'native-explicit-e7-source-capture-v{version}'
        result = read(base/'result.json'); captured = read(base/'manifest.json')
        require(result['all_source_bytes_and_identities_unchanged'] is True, 'successful capture metadata flag')
        require(len(result['files']) == result['file_count'], 'capture row count')
        for name, row in result['files'].items(): retain(installed[name]['relative'], row)
        for path, row in captured['files'].items():
            p = str(base/path); require(p in pins and pins[p]['sha256'] == row['sha256'] and pins[p]['bytes'] == row['bytes'], 'capture manifest membership binding')
    require(len(retained) == 2440, 'retained distribution source count')
    controls = {n:bind(C/n, pins[str(C/n)]['sha256'], retain=True) for n in ('native_helper_artifact_contract_v2.py','native_helper_semantics_core_v2.py','native_explicit_e7_private_requirements_v1.py')}
    packages = {}
    for key, label in [('conagua','con-agua'),('kraken','kraken')]:
        inv = read(E/f'native-staging-v1/{label}-source-inventory.json')
        base = E/('native-explicit-header-census-v1' if key=='conagua' else 'native-explicit-projection-input-capture-v1')
        sources = {name:bind(base/f'sources/{key}/{name}', sha, retain=True) for name,sha in inv.items() if name.endswith('.lean')}
        config = bind(base/f'sources/{key}/lakefile.toml', inv['lakefile.toml'], retain=True)
        packages[key] = dict(root='SOURCE/'+('con-agua' if key=='conagua' else 'con-agua/.lake/packages/Kraken'), inventory=inv, sources=sources, config=config)
    source_bytes = {}
    for name, node in frontier['nodes'].items():
        if node['source_class'] == 'project_source':
            source_bytes[name] = packages[node['package']]['sources'][node['source_relative']]
        else:
            path = node['snapshot']; require(path in pins, 'source node pin membership')
            if name != ROOT_NAME: require(path in retained[name], 'source node chosen from successful retained captures')
            source_bytes[name] = bind(path, node['source_sha256'], retain=True)
    bindings = read(E/'native-explicit-projection-source-v1/producer-bindings.json')
    with pure():
        cat = load_module('e7_review_catalog', controls['native_helper_artifact_contract_v2.py'])
        core = load_module('e7_review_core', controls['native_helper_semantics_core_v2.py'])
        model = load_module('e7_review_private_model', controls['native_explicit_e7_private_requirements_v1.py'])
        catalog = cat.Catalog('4.37.0-nightly-2026-10-20', packages, [])
        local = {}
        for key, item in catalog.modules.items():
            name = '.'.join(key[1]); require(name not in local, 'unambiguous project ownership'); local[name] = (key,item)
        require(not set(local)&set(installed), 'project/distribution name separation')
        source_classes = collections.Counter()
        for name, node in frontier['nodes'].items():
            source_classes[node['source_class']] += 1
            raw = source_bytes[name]
            require(hashlib.sha256(raw).hexdigest() == node['source_sha256'], 'node bytes/hash')
            header = core.parse_header(raw); imps = imports(header)
            model.validate_source_header(header.is_module, imps)
            require(header.is_module is node['module_header'] and header.prelude is node['prelude'] and imps == node['ordered_imports'], 'independent header replay')
            if node['source_class'] == 'project_source':
                key,item = local[name]
                require(key[0] == node['package'] and item.source == node['source_relative'] and item.digest == node['source_sha256'], 'owned project source identity')
                ident = 'module:'+key[0]+':'+name+':ir'; producer = bindings['workspaces']['conagua'].get(ident)
                require(node['E3_E6_IR_producer'] == (ident if producer else None), 'unchanged E3-E6 producer identity')
                require(node['E3_E6_source_context'] == (producer['effective_context'] if producer else None), 'unchanged E3-E6 context')
        require(source_classes == dict(external_alias_root=1,project_source=536,distribution_source=2424), 'exact source classes')
        require(frontier['nodes'][ROOT_NAME]['module_header'] is False and frontier['nodes'][ROOT_NAME]['prelude'] is False, 'nonmodule external root')
        require(frontier['effective_root_imports'] == frontier['nodes'][ROOT_NAME]['ordered_imports'], 'root import binding')
        require([x['name'] for x in frontier['effective_root_imports'][2:]] == frontier['explicit_ordered_imports'] and len(frontier['explicit_ordered_imports']) == 11, 'eleven explicit imports')
        require(all(n['module_header'] is True for name,n in frontier['nodes'].items() if name != ROOT_NAME), 'module-system imported source headers')
        graph_result = check_graph(frontier['nodes'], frontier['edges'])
        check_private(frontier['nodes'], frontier['companions'], model)
    require(not DENIED, 'no attempted pure-phase side effect')
    anchors = read(E/'native-explicit-e7-private-source-anchors-v1.json', '14f8479b6c1de8e41fbb32a28e6a1e42fd9fcf0d49d97faa216b2a542ddc1a35')
    require(len(anchors['anchors']) == 10, 'private-model source anchors')
    for anchor in anchors['anchors']:
        raw = bind(anchor['path'], anchor['source_sha256'], retain=True)
        excerpt = b''.join(raw.splitlines(keepends=True)[anchor['first_line']-1:anchor['last_line']])
        require(excerpt.decode() == anchor['text'] and hashlib.sha256(excerpt).hexdigest() == anchor['span_sha256'], 'source anchor exact bytes')
    failed_capture = read(E/'native-explicit-e7-source-capture-v2/failure-preservation-manifest.json', '291a212d758d0530411d0fb8e008148c967f070ed62779bb0929971c37bfcc5c')
    require(failed_capture['capture_accepted'] is False and failed_capture['final_original_reread_not_completed'] is True, 'failed capture not promoted')
    # Preserve failed metadata; failed partial source snapshots are neither read nor used.
    for name,row in failed_capture['files'].items():
        if not name.startswith('sources/'):
            path=E/'native-explicit-e7-source-capture-v2'/name
            require(str(path.relative_to(ROOT)) in bases, 'failure metadata retained in base packet')
            bind(path,row['sha256'],row['bytes'])
    portable_failure = read(E/'native-explicit-e7-portable-stage-v2-failure-preservation.json')
    require(portable_failure['terminal_exit_code'] == 1 and portable_failure['resumed'] is False and portable_failure['output_directory_children'] == [], 'portable failed history retained')
    for path,row in portable_failure['files'].items():
        require(path in bases and bases[path] == row, 'portable failure base binding'); bind(path,row['sha256'],row['bytes'])
    bind(Path(__file__))
    for path,row in list(CHECKED.items()): bind(path,row['sha256'],row['bytes'])
    result = dict(schema='native_explicit_e7_independent_source_closure_checks_v1',
        author_pins_rehashed=4939, historical_pin_identities_equal=historical_identity_equal,
        current_checked_files=len(CHECKED), additive_payload_files=78, exact_stage_paths=87,
        graph=graph_result, source_classes=dict(source_classes), headers_reparsed=2961,
        companion_records_checked=2960, retained_distribution_sources=2440,
        inventory_Lean_sources=2596, gzip_metadata_compressed_bytes=901086,
        gzip_metadata_decoded_bytes=decoded_bytes, gzip_one_member_EOF_no_trailing_data=True,
        source_model_anchors_checked=10, successful_capture_versions=capture_versions,
        failed_capture_V2_preserved_and_unused=True, failed_V2_partial_sources_read=False,
        failed_portable_freeze_preserved=True, original_paths_dereferenced=False,
        actual_provider_companions_observed=False, definition_level_correspondence_complete=False,
        no_historical_deriver_or_resource_limit_code_executed=True,
        actual_compiler_loader_kernel_or_runtime_execution=False, proof_acceptance=False,
        execution_authorization=False, runtime_acceptance=False, full_port_complete=False)
    result_ref = write('source-checks.json', result)
    pins_ref = write('input-pins.json', dict(schema='native_explicit_e7_independent_pins_v1', files=CHECKED))
    print(json.dumps(dict(result=result_ref['sha256'], input_pins=pins_ref['sha256'],
        files=len(CHECKED), author_pins=4939, nodes=2961, edges=14263, headers=2961,
        meta_true=graph_result['meta_true'], companions=2960, actual_acceptance=False, full_port_complete=False)))

if __name__ == '__main__': main()
