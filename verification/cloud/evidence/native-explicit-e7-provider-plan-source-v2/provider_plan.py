"""Pure consistency checks over supplied E7 bytes; no filesystem or tool access.

This module is not an actual provider observer or ModuleData decoder. Every
authentication, compilation, runtime, proof and execution flag stays false.
"""
import collections
import hashlib
import json
import re

SCHEMA = 'native_explicit_e7_provider_plan_v1'
FRONTIER_SHA256 = '2b31ef124e68e70ea64cac14eee3a1901af5e82f79ee82504141bf3c37ebf1e5'
ROOT_DESIGN_SHA256 = '8660b819f04ea882c00ee8ed3974fefd47b019cd94e8fa2b4b137bab06cfdc2b'
CACHE_CLARIFICATION_SHA256 = '32a0b2cecfc5a7a082f1168f1097cc39b8e20440f362d4abd364dfbaf6389245'
MODULE_COUNT = 2960
ROLE_COUNT = 14800
EDGE_COUNT = 14263
MAX_FRONTIER_BYTES = 16 * 1024**2
MAX_PLAN_BYTES = 64 * 1024**2
MAX_ROLE_BYTES = 64 * 1024**2
MAX_TOTAL_BLOB_BYTES = 4 * 1024**3
MAX_SEARCH_ROOTS = 16
MAX_PATH_BYTES = 4096
MAX_HEADER_IMPORTS = 16384
MAX_NAT = 2**63 - 1
IDENTITY_KEYS = {'dev', 'ino', 'mode', 'nlink', 'size', 'mtimeNs', 'ctimeNs'}
ROLE_KEYS = {'role', 'path', 'canonicalPath', 'blobId', 'byteCount', 'sha256', 'rereadSha256',
             'identityBefore', 'identityOpen', 'identityAfter', 'priorRegions', 'header', 'intervalId'}
OLEAN_ROLES = ('olean', 'olean.server', 'olean.private')
IR_ROLES = ('ir.sig', 'ir')
FALSE_OUTPUT_KEYS = ('execution_authorization', 'actual_provider_authenticated',
                     'actual_cache_and_interval_authenticated', 'actual_file_observations_authenticated',
                     'compiled_metadata_decoding_authenticated', 'compiled_correspondence_complete',
                     'IR_producer_authenticated', 'noncircular_run_contract_authenticated',
                     'original_collection_authenticated', 'runtime_acceptance', 'proof_acceptance',
                     'resource_acceptance', 'full_port_complete')


class PlanError(ValueError):
    """A supplied document does not meet the finite consistency contract."""


def need(condition, message):
    if not condition:
        raise PlanError(message)


def obj(value, keys, label):
    need(type(value) is dict and set(value) == set(keys), label + ': exact object fields required')
    return value


def array(value, label, size=None, maximum=None):
    need(type(value) is list, label + ': array required')
    need(size is None or len(value) == size, label + ': wrong array count')
    need(maximum is None or len(value) <= maximum, label + ': array bound')
    return value


def string(value, label, maximum=16384):
    need(type(value) is str, label + ': string required')
    try:
        raw = value.encode('utf-8', 'strict')
    except UnicodeError as ex:
        raise PlanError(label + ': invalid Unicode scalar string') from ex
    need(len(raw) <= maximum and '\x00' not in value, label + ': string byte bound or NUL')
    return value


def boolean(value, label):
    need(type(value) is bool, label + ': Boolean required')
    return value


def nat(value, label, maximum=MAX_NAT):
    need(type(value) is int and 0 <= value <= maximum, label + ': bounded primitive natural required')
    return value


def sha(value, label):
    string(value, label, 64)
    need(re.fullmatch('[0-9a-f]{64}', value) is not None, label + ': lowercase SHA-256 required')
    return value


def _pairs(pairs):
    value = {}
    for key, item in pairs:
        need(key not in value, 'duplicate JSON object key')
        value[key] = item
    return value


def _no_float(_):
    raise PlanError('floating point and nonfinite JSON numbers are forbidden')


def parse_json(raw, maximum, label):
    need(type(raw) is bytes and len(raw) <= maximum, label + ': bounded primitive bytes required')
    try:
        text = raw.decode('utf-8', 'strict')
        need(not text.startswith('\ufeff'), label + ': BOM forbidden')
        return json.loads(text, object_pairs_hook=_pairs, parse_float=_no_float, parse_constant=_no_float)
    except (UnicodeError, json.JSONDecodeError, RecursionError, ValueError) as ex:
        if isinstance(ex, PlanError):
            raise
        raise PlanError(label + ': invalid strict JSON') from ex


def module_name(value, label):
    parts = array(value, label, maximum=128)
    need(parts, label + ': anonymous module forbidden')
    for part in parts:
        string(part, label + ' component', 255)
        need(part not in ('', '.', '..') and not any(c in part for c in './\\'),
             label + ': structural string components only, without path syntax')
    return '.'.join(parts)


def split_module(name):
    parts = name.split('.')
    need(module_name(parts, 'frozen source module') == name, 'source structural name mapping')
    return parts


def absolute_path(value, label):
    string(value, label, MAX_PATH_BYTES)
    need(value.startswith('/') and value != '/' and not value.endswith('/'), label + ': nonroot absolute path required')
    parts = value[1:].split('/')
    need(all(part not in ('', '.', '..') and '\\' not in part for part in parts), label + ': normalized POSIX components required')
    return value


def file_for(root, components):
    return root + '/' + '/'.join(components) + '.olean'


def role_paths(olean):
    need(olean.endswith('.olean'), 'selected primary extension')
    stem = olean[:-6]
    return {'olean': olean, 'olean.server': olean + '.server', 'olean.private': olean + '.private',
            'ir.sig': stem + '.ir.sig', 'ir': stem + '.ir'}


def imports(value, label):
    result = []
    for index, row in enumerate(array(value, label, maximum=MAX_HEADER_IMPORTS)):
        obj(row, {'module', 'isExported', 'isMeta', 'importAll'}, label + ' occurrence')
        name = module_name(row['module'], label + ' module')
        result.append((name, boolean(row['isExported'], label + ' isExported'),
                       boolean(row['isMeta'], label + ' isMeta'), boolean(row['importAll'], label + ' importAll')))
    return result


def header(value, label):
    obj(value, {'isModule', 'imports'}, label)
    return boolean(value['isModule'], label + ' isModule'), imports(value['imports'], label + ' imports')


def source_imports(value):
    return [(row['name'], row['exported'], row['meta'], row['all']) for row in value]


def load_source(frontier_raw):
    need(type(frontier_raw) is bytes and hashlib.sha256(frontier_raw).hexdigest() == FRONTIER_SHA256,
         'exact frozen V18 frontier bytes required')
    frontier = parse_json(frontier_raw, MAX_FRONTIER_BYTES, 'source frontier')
    need(frontier['source_header_closure_complete'] is True and frontier['missing_source_names'] == [] and
         frontier['parser_blockers'] == {} and frontier['full_port_complete'] is False, 'closed source-only frontier')
    nodes, companions = frontier['nodes'], frontier['companions']
    need(len(nodes) == MODULE_COUNT + 1 and len(companions) == MODULE_COUNT and len(frontier['edges']) == EDGE_COUNT,
         'frozen finite source counts')
    expected = {}
    for row in companions:
        name = row['module']
        need(name != 'NativeExplicitAuditV1' and name not in expected and name in nodes, 'exact unique imported source node')
        node = nodes[name]
        need(node['module_header'] is True and row['source_sha256'] == node['source_sha256'], 'frozen source header binding')
        need(row['actual_provider_root'] is None and row['actual_companion_bytes_or_hashes'] is None,
             'frozen source has no provider observations')
        need(row['required_ordered_olean_parts'] == list(OLEAN_ROLES) and row['required_ordered_ir_parts'] == list(IR_ROLES),
             'frozen five role obligation')
        need(node['hasData'] is True and node['importAll'] is True and node['needsIR'] is True and
             node['irPhases'] == 'all' and node['full_private_source_requirement'] is True, 'frozen full private source requirement')
        expected[name] = {'parts': split_module(name), 'source': node['source_sha256'],
                          'imports': source_imports(node['ordered_imports']),
                          'meta': node['needsIRTrans'], 'producer': row['E3_E6_IR_producer']}
    need(set(expected) == set(nodes) - {'NativeExplicitAuditV1'}, 'all source modules represented')
    return frontier, expected


def identity(value, byte_count, label):
    obj(value, IDENTITY_KEYS, label)
    for key in IDENTITY_KEYS:
        nat(value[key], label + ' ' + key)
    need(value['mode'] & 0o170000 == 0o100000 and value['nlink'] == 1, label + ': regular single-link leaf required')
    need(value['size'] == byte_count, label + ': size correspondence')
    return value


def validate_plan(frontier_raw, plan_raw, blobs):
    """Check supplied documents/bytes only; return permanently unauthenticated results.

    `blobs` must be an exact primitive dict[str, bytes], keyed by document blobId.
    No callable, reader, path resolver, filesystem or decoded-object provider is
    accepted. Declared header fields are supplied assertions tied to their role;
    this function does not decode or authenticate compacted ModuleData.
    """
    frontier, expected = load_source(frontier_raw)
    plan = parse_json(plan_raw, MAX_PLAN_BYTES, 'provider plan')
    obj(plan, {'schema', 'sourceFrontierSha256', 'rootDesignSha256', 'cacheClarificationSha256',
               'rootAliasSha256', 'counts', 'route', 'packageCandidates', 'modules', 'supplierClaims'}, 'plan')
    need(plan['schema'] == SCHEMA, 'exact plan schema')
    for key, value in [('sourceFrontierSha256', FRONTIER_SHA256), ('rootDesignSha256', ROOT_DESIGN_SHA256),
                       ('cacheClarificationSha256', CACHE_CLARIFICATION_SHA256), ('rootAliasSha256', frontier['alias_sha256'])]:
        need(sha(plan[key], key) == value, 'plan authority binding: ' + key)
    counts = obj(plan['counts'], {'modules', 'roleBindings', 'sourceEdges', 'packages', 'searchRoots', 'totalBlobBytes'}, 'counts')
    for key in counts:
        nat(counts[key], 'count ' + key)
    need(counts['modules'] == MODULE_COUNT and counts['roleBindings'] == ROLE_COUNT and counts['sourceEdges'] == EDGE_COUNT,
         'exact finite plan counts')
    route = obj(plan['route'], {'setupOverride', 'importArtifactMap', 'rootImportLevel', 'rootIsModule', 'loadIRSig',
                                'orderedSearchPath', 'intervalId', 'cache'}, 'route')
    need(route['setupOverride'] is None and type(route['importArtifactMap']) is list and route['importArtifactMap'] == [],
         'only no-setup/empty-artifact-map route supported')
    need(route['rootImportLevel'] == 'private' and boolean(route['rootIsModule'], 'rootIsModule') is False and
         boolean(route['loadIRSig'], 'loadIRSig') is False, 'only nonmodule private ordinary loader route supported')
    search_path = array(route['orderedSearchPath'], 'ordered search path', maximum=MAX_SEARCH_ROOTS)
    need(search_path, 'complete nonempty ordered search path required')
    for path in search_path:
        absolute_path(path, 'search root')
    need(len(set(search_path)) == len(search_path), 'duplicate search roots unsupported by this initial route')
    need(counts['searchRoots'] == len(search_path), 'search root count')
    interval = sha(route['intervalId'], 'resolution interval binding')
    cache = obj(route['cache'], {'initialEntries', 'initiallyEmptyClaim', 'searchPathUnchangedClaim',
                                'prefixFilesystemStableClaim', 'onlyFindOLeanUpdatesClaim'}, 'cache hypotheses')
    need(type(cache['initialEntries']) is list and cache['initialEntries'] == [], 'initial cache must be supplied empty')
    for key in ['initiallyEmptyClaim', 'searchPathUnchangedClaim', 'prefixFilesystemStableClaim', 'onlyFindOLeanUpdatesClaim']:
        need(boolean(cache[key], key) is True, 'unknown/false cache or stable-interval hypothesis refuses')
    claims = obj(plan['supplierClaims'], {'actualProviderAuthenticated', 'compiledCorrespondenceComplete',
                                        'runtimeAccepted', 'proofAccepted', 'freshProcess'}, 'supplier claims')
    for key in claims:
        boolean(claims[key], 'supplier claim ' + key)
    packages = sorted({row['parts'][0] for row in expected.values()})
    need(counts['packages'] == len(packages), 'package count')
    candidates = array(plan['packageCandidates'], 'package candidates', size=len(packages))
    selected_roots = {}
    for package, record in zip(packages, candidates):
        obj(record, {'package', 'observations'}, 'package candidate record')
        need(record['package'] == [package], 'complete unique package order')
        module_name(record['package'], 'package name')
        observations = array(record['observations'], 'candidate observations', size=len(search_path))
        selected = None
        for root, row in zip(search_path, observations):
            obj(row, {'searchRoot', 'packageDirectoryPath', 'rootOleanPath', 'packageDirectoryPresent',
                      'rootOleanPresent', 'intervalId'}, 'prefix observation')
            need(row['searchRoot'] == root and row['packageDirectoryPath'] == root + '/' + package and
                 row['rootOleanPath'] == root + '/' + package + '.olean', 'ordered candidate path construction')
            absolute_path(row['packageDirectoryPath'], 'candidate package directory path')
            absolute_path(row['rootOleanPath'], 'candidate root olean path')
            need(sha(row['intervalId'], 'candidate interval') == interval, 'candidate interval mismatch')
            directory = boolean(row['packageDirectoryPresent'], 'package directory presence')
            root_file = boolean(row['rootOleanPresent'], 'package root olean presence')
            if selected is None and (directory or root_file):
                selected = root
        need(selected is not None, 'unknown module prefix')
        selected_roots[package] = selected
    need(type(blobs) is dict and len(blobs) == ROLE_COUNT, 'exact primitive blob map required')
    for key, value in blobs.items():
        string(key, 'blob identifier', 2048)
        need(type(value) is bytes and len(value) <= MAX_ROLE_BYTES, 'bounded primitive role bytes required')
    total = sum(len(value) for value in blobs.values())
    need(total <= MAX_TOTAL_BLOB_BYTES and counts['totalBlobBytes'] == total, 'total supplied-byte bound/count')
    rows = array(plan['modules'], 'module rows', size=MODULE_COUNT)
    used_blobs, paths, physical_ids, compiled_graph = set(), set(), set(), {}
    for name, row in zip(sorted(expected), rows):
        obj(row, {'module', 'sourceSha256', 'E3E6IRProducer', 'requirements', 'selectedProviderRoot',
                  'selectedOleanPath', 'oleanParts', 'irParts'}, 'module row')
        bound = expected[name]
        need(module_name(row['module'], 'module row name') == name, 'exact unique sorted source module order')
        need(sha(row['sourceSha256'], 'source SHA') == bound['source'], 'exact source SHA binding')
        need(row['E3E6IRProducer'] is None or type(row['E3E6IRProducer']) is str, 'producer reference type')
        need(row['E3E6IRProducer'] == bound['producer'], 'unchanged E3-E6 producer reference')
        requirements = obj(row['requirements'], {'hasData', 'importAll', 'needsIR', 'irPhases', 'needsIRTrans'}, 'private requirements')
        for key in ['hasData', 'importAll', 'needsIR']:
            need(boolean(requirements[key], key) is True, 'full private transitive requirement')
        need(requirements['irPhases'] == 'all' and boolean(requirements['needsIRTrans'], 'needsIRTrans') == bound['meta'],
             'exact IR phase/meta source requirement')
        root = selected_roots[bound['parts'][0]]
        olean = file_for(root, bound['parts'])
        need(row['selectedProviderRoot'] == root and row['selectedOleanPath'] == olean, 'first selected prefix/stem; no fallback')
        expected_paths = role_paths(olean)
        groups = [(OLEAN_ROLES, array(row['oleanParts'], 'olean group', size=3)),
                  (IR_ROLES, array(row['irParts'], 'IR group', size=2))]
        private_imports = None
        for roles, parts in groups:
            prior = []
            for role, part in zip(roles, parts):
                obj(part, ROLE_KEYS, 'companion role')
                need(part['role'] == role and part['path'] == expected_paths[role] and part['canonicalPath'] == part['path'],
                     'exact ordered same-selected-stem canonical role path')
                absolute_path(part['path'], 'companion path')
                need(part['path'] not in paths, 'duplicate role path')
                paths.add(part['path'])
                expected_id = name + '#' + role
                need(string(part['blobId'], 'blob identifier', 2048) == expected_id and expected_id not in used_blobs,
                     'exact unique role blob identifier')
                used_blobs.add(expected_id)
                need(expected_id in blobs, 'complete role bytes missing')
                raw = blobs[expected_id]
                count = nat(part['byteCount'], 'role byte count', MAX_ROLE_BYTES)
                need(count == len(raw), 'complete role byte count')
                digest = hashlib.sha256(raw).hexdigest()
                need(sha(part['sha256'], 'role SHA') == digest and sha(part['rereadSha256'], 'reread SHA') == digest,
                     'supplied complete bytes/hash/reread consistency')
                before = identity(part['identityBefore'], count, 'identity before')
                opened = identity(part['identityOpen'], count, 'identity open')
                after = identity(part['identityAfter'], count, 'identity after')
                need(before == opened == after, 'all seven identity fields stable')
                physical = (before['dev'], before['ino'])
                need(physical not in physical_ids, 'duplicate physical leaf identity')
                physical_ids.add(physical)
                need(array(part['priorRegions'], 'ordered prior regions') == prior,
                     'separate ordered compacted-region groups required')
                prior.append(expected_id)
                need(sha(part['intervalId'], 'role interval') == interval, 'role interval mismatch')
                if role in OLEAN_ROLES:
                    is_module, actual_imports = header(part['header'], role + ' header')
                    need(is_module is True and actual_imports == bound['imports'],
                         'all three supplied olean headers must match source status/import occurrences and flags')
                    if role == 'olean.private':
                        private_imports = actual_imports
                elif part['header'] is not None:
                    # Typed supplied IR headers are retained assertions only. The
                    # initial default ir.sig header may be false/empty; never
                    # equate every IR header to the source header.
                    header(part['header'], role + ' optional supplied header')
        need(private_imports is not None, 'selected private ModuleData imports required')
        compiled_graph[name] = private_imports
    need(used_blobs == set(blobs) and len(paths) == len(physical_ids) == ROLE_COUNT, 'exact complete distinct role-byte domain')
    root_name = 'NativeExplicitAuditV1'
    graph = {root_name: source_imports(frontier['effective_root_imports']), **compiled_graph}
    need(sum(len(edges) for edges in graph.values()) == EDGE_COUNT, 'supplied ordered compiled graph edge count')
    indegree = dict.fromkeys(graph, 0)
    for edges in graph.values():
        for child, exported, meta, import_all in edges:
            need(child in graph, 'supplied compiled graph missing endpoint')
            indegree[child] += 1
    pending = collections.deque(name for name, degree in indegree.items() if degree == 0)
    processed = 0
    while pending:
        name = pending.popleft()
        processed += 1
        for child, _, _, _ in graph[name]:
            indegree[child] -= 1
            if indegree[child] == 0:
                pending.append(child)
    need(processed == MODULE_COUNT + 1, 'supplied compiled graph cycle')
    reached = {}
    pending = collections.deque([(root_name, False)])
    while pending:
        name, inherited_meta = pending.popleft()
        if name in reached and (reached[name] or not inherited_meta):
            continue
        reached[name] = inherited_meta or reached.get(name, False)
        for child, _, edge_meta, _ in graph[name]:
            pending.append((child, inherited_meta or edge_meta))
    need(set(reached) == set(graph), 'supplied compiled graph root coverage')
    need(all(reached[name] == bound['meta'] for name, bound in expected.items()), 'least meta fixed point correspondence')
    return {'schema': 'native_explicit_e7_provider_plan_consistency_v1',
            'supplied_plan_consistent': True, 'source_only': True,
            'source_frontier_sha256': FRONTIER_SHA256, 'root_design_sha256': ROOT_DESIGN_SHA256,
            'cache_clarification_sha256': CACHE_CLARIFICATION_SHA256,
            'plan_sha256': hashlib.sha256(plan_raw).hexdigest(),
            'modules_checked': MODULE_COUNT, 'role_bindings_checked': ROLE_COUNT,
            'source_edges_checked': EDGE_COUNT, 'packages_checked': len(packages),
            'search_roots_checked': len(search_path), 'supplied_blob_bytes_checked': total,
            'meta_true_nodes': sum(reached.values()),
            'supplied_header_fields_match_source': True,
            'IR_headers_required_source_equal': False,
            'default_ir_signature_header_permitted': True,
            'cache_stability_hypotheses_are_unauthenticated_claims': True,
            'supplier_success_claims_do_not_authenticate_results': True,
            'ModuleData_decoder_implemented': False,
            'actual_supplier_implemented': False,
            **{key: False for key in FALSE_OUTPUT_KEYS}}
