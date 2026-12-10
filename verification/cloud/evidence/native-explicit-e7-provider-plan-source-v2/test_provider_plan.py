"""Guarded pure tests over full-sized synthetic plans; never opens actual artifacts."""
from pathlib import Path
import ast
import builtins
import contextlib
import copy
import hashlib
import io
import json
import os
import socket
import stat
import subprocess
from unittest.mock import patch

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
HERE = C / 'evidence/native-explicit-e7-provider-plan-source-v2'
RESULT = HERE / 'pure-results-v1.json'
PINS, CASES, DENIED = {}, [], []


def require(value, message):
    if not value:
        raise ValueError(message)


def identity(s):
    return [s.st_dev, s.st_ino, s.st_mode, s.st_nlink, s.st_size, s.st_mtime_ns, s.st_ctime_ns]


def bind(path, expected=None):
    p = Path(path)
    require(p.is_relative_to(C) and p.resolve() == p, 'retained repository input only')
    require(p.suffix in {'.py', '.json'}, 'pure source or metadata input')
    a = p.lstat()
    require(stat.S_ISREG(a.st_mode) and a.st_nlink == 1 and a.st_size <= 32 * 1024**2, 'bounded single-link input')
    fd = os.open(p, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, 'rb') as f:
        require(identity(os.fstat(f.fileno())) == identity(a), 'open identity changed')
        raw = f.read()
        require(identity(os.fstat(f.fileno())) == identity(a), 'descriptor changed')
    require(identity(p.lstat()) == identity(a), 'input changed')
    row = {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(), 'identity': identity(a)}
    require(expected is None or row['sha256'] == expected, 'pinned input hash')
    name = str(p.relative_to(R))
    require(name not in PINS or PINS[name] == row, 'input changed between reads')
    PINS[name] = row
    return raw


def check(label, predicate):
    try:
        require(predicate(), label)
        CASES.append({'label': label, 'passed': True})
    except Exception as error:
        CASES.append({'label': label, 'passed': False, 'error': type(error).__name__ + ': ' + str(error)})


@contextlib.contextmanager
def pure_only():
    def forbidden(*args, **kwargs):
        DENIED.append('prohibited operation attempted')
        raise RuntimeError('only supplied synthetic bytes are permitted')
    with contextlib.ExitStack() as stack:
        for owner, name in [(builtins, 'open'), (io, 'open'), (os, 'open'), (os, 'getenv'),
                            (os, 'stat'), (os, 'lstat'), (os, 'readlink'), (os, 'listdir'), (os, 'scandir'),
                            (os, 'system'), (os, 'popen'), (os, 'getpid'), (os, 'getppid'), (os, 'urandom'),
                            (Path, 'open'), (Path, 'exists'), (Path, 'resolve'), (Path, 'stat'),
                            (subprocess, 'Popen'), (subprocess, 'run'), (socket, 'socket'), (socket, 'create_connection')]:
            stack.enter_context(patch.object(owner, name, forbidden))
        stack.enter_context(patch.object(os, 'environ', {}))
        yield


def wire(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False).encode()


def replace_at(value, path, changed):
    """Copy only the mutated branch; untouched full-cardinality fixture stays immutable."""
    if not path:
        return changed
    key, *tail = path
    result = list(value) if type(value) is list else dict(value)
    result[key] = replace_at(value[key], tail, changed)
    return result


def at(value, path):
    for key in path:
        value = value[key]
    return value


def main():
    validator_raw = bind(HERE / 'provider_plan.py')
    fixture_raw = bind(HERE / 'fixture_factory.py')
    schema_raw = bind(HERE / 'schema.json')
    bind(Path(__file__))
    frontier_raw = bind(C / 'evidence/native-explicit-e7-source-design-v18/source-frontier.json',
                        '2b31ef124e68e70ea64cac14eee3a1901af5e82f79ee82504141bf3c37ebf1e5')
    root_raw = bind(C / 'native-explicit-e7-provider-correspondence-root-design-review-v1.json',
                    '8660b819f04ea882c00ee8ed3974fefd47b019cd94e8fa2b4b137bab06cfdc2b')
    cache_raw = bind(C / 'evidence/native-explicit-e7-provider-correspondence-cache-clarification-v1.json',
                     '32a0b2cecfc5a7a082f1168f1097cc39b8e20440f362d4abd364dfbaf6389245')
    require(json.loads(root_raw)['next_pure_validator_source_implementation_authorized'] is True, 'source-only design authorization')
    require(json.loads(root_raw)['execution_authorization'] is False and json.loads(cache_raw)['actual_supplier_or_observation_mechanism'] is None,
            'no actual authorization or supplier')
    with pure_only():
        for raw in [validator_raw, fixture_raw]:
            tree = ast.parse(raw)
            require(all(not isinstance(node, (ast.Import, ast.ImportFrom)) or isinstance(node, ast.Import) and
                        {alias.name for alias in node.names} <= {'collections', 'hashlib', 'json', 're'}
                        for node in ast.walk(tree)), 'pure allowed imports')
            require(not any(isinstance(node, ast.Call) and ast.unparse(node.func) in
                            {'open', 'exec', 'eval', 'compile', '__import__'} for node in ast.walk(tree)), 'no dynamic execution inside pure modules')
        ns, fixture_ns = {}, {}
        exec(compile(validator_raw, 'frozen in-memory provider_plan.py', 'exec'), ns)
        exec(compile(fixture_raw, 'frozen in-memory synthetic fixture factory', 'exec'), fixture_ns)
        validate, PlanError = ns['validate_plan'], ns['PlanError']
        frontier = json.loads(frontier_raw)
        plan, blobs = fixture_ns['make_fixture'](frontier, {'frontier': ns['FRONTIER_SHA256'], 'root': ns['ROOT_DESIGN_SHA256'], 'cache': ns['CACHE_CLARIFICATION_SHA256']})
        raw = wire(plan)
        original_plan_sha = hashlib.sha256(raw).hexdigest()
        original_blob_index = hashlib.sha256(wire({k: hashlib.sha256(v).hexdigest() for k, v in sorted(blobs.items())})).hexdigest()
        positive = validate(frontier_raw, raw, blobs)
        check('full 2960-module/14800-role synthetic consistency', lambda: positive['supplied_plan_consistent'] and
              positive['modules_checked'] == 2960 and positive['role_bindings_checked'] == 14800 and positive['source_edges_checked'] == 14263)
        check('all 2447 meta flags recomputed from supplied private headers', lambda: positive['meta_true_nodes'] == 2447)
        check('all actual and execution flags are false on positive fixture', lambda:
              all(positive[key] is False for key in ns['FALSE_OUTPUT_KEYS']))
        check('synthetic bytes deliberately are not compacted module data', lambda:
              all(value.startswith(b'SYNTHETIC-NOT-COMPACTED:') for value in blobs.values()) and
              positive['compiled_metadata_decoding_authenticated'] is False and positive['actual_supplier_implemented'] is False)
        all_claims = replace_at(plan, ['supplierClaims'], dict.fromkeys(plan['supplierClaims'], True))
        claimed = validate(frontier_raw, wire(all_claims), blobs)
        check('all supplier success and fresh-process claims cannot elevate outputs', lambda:
              all(claimed[key] is False for key in ns['FALSE_OUTPUT_KEYS']))
        check('schema top fields exactly cover validator document', lambda:
              set(json.loads(schema_raw)['properties']) == set(plan) and json.loads(schema_raw)['additionalProperties'] is False)

        def rejects(document=None, supplied=None, source=None, raw_document=None):
            try:
                validate(frontier_raw if source is None else source,
                         wire(plan if document is None else document) if raw_document is None else raw_document,
                         blobs if supplied is None else supplied)
            except PlanError:
                return True
            return False

        def bad(label, path, value):
            check(label, lambda: rejects(replace_at(plan, path, value)))

        for field in ['modules', 'roleBindings', 'sourceEdges', 'packages', 'searchRoots', 'totalBlobBytes']:
            for value in [True, str(plan['counts'][field]), -1, 2**63]:
                bad('strict count ' + field + ':' + repr(value), ['counts', field], value)
        bad('exact module cardinality', ['modules'], plan['modules'][:-1])
        bad('extra external alias companion is forbidden', ['modules'], plan['modules'] + [plan['modules'][0]])
        bad('duplicate module row', ['modules', 1], plan['modules'][0])
        bad('module row order fixed by frozen source names', ['modules'], plan['modules'][::-1])
        bad('alias root cannot substitute an imported module', ['modules', 0, 'module'], ['NativeExplicitAuditV1'])
        for path in [[], ['counts'], ['route'], ['route', 'cache'], ['supplierClaims'], ['packageCandidates', 0],
                     ['packageCandidates', 0, 'observations', 0], ['modules', 0], ['modules', 0, 'requirements'],
                     ['modules', 0, 'oleanParts', 0], ['modules', 0, 'oleanParts', 0, 'identityBefore'],
                     ['modules', 0, 'oleanParts', 0, 'header'], ['modules', 0, 'oleanParts', 0, 'header', 'imports', 0]]:
            value = dict(at(plan, path), unknownField=True)
            bad('unknown fields refused at ' + repr(path), path, value)
        bad('unsupported setup override', ['route', 'setupOverride'], {})
        bad('nonempty import-artifact route unsupported', ['route', 'importArtifactMap'], [{'module': ['Init']}])
        bad('artifact map must be the exact empty-array representation', ['route', 'importArtifactMap'], {})
        for key, value in [('rootImportLevel', 'exported'), ('rootIsModule', True), ('loadIRSig', True)]:
            bad('unsupported loader route ' + key, ['route', key], value)
        bad('duplicate search roots refused', ['route', 'orderedSearchPath'], [plan['route']['orderedSearchPath'][0]] * 2)
        bad('empty search path refused', ['route', 'orderedSearchPath'], [])
        bad('reordered search path cannot reuse old observations', ['route', 'orderedSearchPath'], plan['route']['orderedSearchPath'][::-1])
        bad('traversal search root refused', ['route', 'orderedSearchPath', 0], '/__SYNTHETIC_E7__/../early')
        bad('relative search root refused', ['route', 'orderedSearchPath', 0], 'synthetic/early')
        bad('same-path stale cache cannot be admitted', ['route', 'cache', 'initialEntries'], [{'package': ['ConLeche'], 'root': plan['route']['orderedSearchPath'][1]}])
        for key in ['initiallyEmptyClaim', 'searchPathUnchangedClaim', 'prefixFilesystemStableClaim', 'onlyFindOLeanUpdatesClaim']:
            for value in [False, None, 1, 'true']:
                bad('unestablished cache hypothesis ' + key + ':' + repr(value), ['route', 'cache', key], value)
        check('fresh-process success claim cannot replace initial-cache hypothesis', lambda:
              rejects(replace_at(all_claims, ['route', 'cache', 'initiallyEmptyClaim'], False)))
        bad('incomplete prefix observation list', ['packageCandidates', 0, 'observations'], plan['packageCandidates'][0]['observations'][:-1])
        bad('duplicate package records', ['packageCandidates', 1], plan['packageCandidates'][0])
        bad('reordered package records', ['packageCandidates'], plan['packageCandidates'][::-1])
        bad('reordered candidate observations', ['packageCandidates', 0, 'observations'], plan['packageCandidates'][0]['observations'][::-1])
        bad('nonboolean prefix presence', ['packageCandidates', 0, 'observations', 0, 'packageDirectoryPresent'], 1)
        missing = [{**row, 'packageDirectoryPresent': False, 'rootOleanPresent': False} for row in plan['packageCandidates'][0]['observations']]
        bad('no observed package prefix refuses', ['packageCandidates', 0, 'observations'], missing)
        bad('first-root shadow cannot select a later leaf provider', ['modules', 0, 'selectedProviderRoot'], plan['route']['orderedSearchPath'][1])
        changed = replace_at(plan, ['packageCandidates', 0, 'observations', 0, 'packageDirectoryPresent'], False)
        changed = replace_at(changed, ['packageCandidates', 0, 'observations', 0, 'rootOleanPresent'], True)
        rootfile_positive = validate(frontier_raw, wire(changed), blobs)
        check('root olean predicate also selects the first provider', lambda: rootfile_positive['supplied_plan_consistent'])
        for key in ['sourceFrontierSha256', 'rootDesignSha256', 'cacheClarificationSha256', 'rootAliasSha256']:
            bad('wrong authority ' + key, [key], '0' * 64)
        check('frontier bytes cannot be rebound by a document claim', lambda: rejects(source=frontier_raw + b' '))
        for value in [True, 'G' * 64, '0' * 64]:
            bad('wrong source SHA ' + repr(value), ['modules', 0, 'sourceSha256'], value)
        bad('wrong E3-E6 producer reference', ['modules', 0, 'E3E6IRProducer'], 'fictional-producer')
        for key, value in [('hasData', False), ('importAll', False), ('needsIR', False), ('irPhases', 'runtime'),
                           ('needsIRTrans', not plan['modules'][0]['requirements']['needsIRTrans'])]:
            bad('wrong private/IR requirement ' + key, ['modules', 0, 'requirements', key], value)
        for parts in [['ConLeche', 7], ['ConLeche', '..'], ['ConLeche', 'A/B'], ['ConLeche', ''], ['ConLeche', 'x\x00y']]:
            bad('invalid structural module name ' + repr(parts), ['modules', 0, 'module'], parts)
        for group in ['oleanParts', 'irParts']:
            bad('missing ' + group, ['modules', 0, group], plan['modules'][0][group][:-1])
            bad('reordered ' + group, ['modules', 0, group], plan['modules'][0][group][::-1])
        for group, index in [('oleanParts', 0), ('oleanParts', 1), ('oleanParts', 2), ('irParts', 0), ('irParts', 1)]:
            part = plan['modules'][0][group][index]
            bad('cross-stem role ' + part['role'], ['modules', 0, group, index, 'path'], part['path'].replace('/early/', '/later/'))
        part0 = plan['modules'][0]['oleanParts'][0]
        identifier = part0['blobId']
        incomplete = dict(blobs)
        del incomplete[identifier]
        check('missing selected leaf bytes cannot fall back to later provider', lambda: rejects(supplied=incomplete))
        renamed = dict(blobs)
        renamed['unrequested#olean'] = renamed.pop(identifier)
        check('unknown blob cannot repair missing required identifier', lambda: rejects(supplied=renamed))
        malformed = dict(blobs)
        malformed[identifier] = bytearray(malformed[identifier])
        check('blob contents must be primitive immutable bytes', lambda: rejects(supplied=malformed))
        short = dict(blobs)
        short[identifier] = short[identifier][:-1]
        adjusted = replace_at(plan, ['counts', 'totalBlobBytes'], sum(map(len, short.values())))
        check('partial role bytes fail even with adjusted total', lambda: rejects(adjusted, short))
        for field, value in [('byteCount', True), ('byteCount', part0['byteCount'] + 1), ('byteCount', ns['MAX_ROLE_BYTES'] + 1),
                             ('sha256', '0' * 64), ('sha256', part0['sha256'].upper()), ('rereadSha256', '0' * 64),
                             ('canonicalPath', part0['path'] + '/..'), ('intervalId', '0' * 64)]:
            bad('role consistency ' + field + ':' + str(value)[:20], ['modules', 0, 'oleanParts', 0, field], value)
        for field in ns['IDENTITY_KEYS']:
            bad('changed opened identity field ' + field, ['modules', 0, 'oleanParts', 0, 'identityOpen', field], part0['identityOpen'][field] + 1)
        for field, value in [('mode', 0o120777), ('nlink', 2), ('size', True), ('mtimeNs', -1), ('ino', '1')]:
            bad('identity primitive or file-kind boundary ' + field, ['modules', 0, 'oleanParts', 0, 'identityBefore', field], value)
        duplicate_id = copy.deepcopy(plan['modules'][0]['oleanParts'][1])
        for key in ['identityBefore', 'identityOpen', 'identityAfter']:
            duplicate_id[key]['dev'] = part0['identityBefore']['dev']
            duplicate_id[key]['ino'] = part0['identityBefore']['ino']
        bad('different roles cannot reuse one physical identity', ['modules', 0, 'oleanParts', 1], duplicate_id)
        bad('olean server requires prior exported region', ['modules', 0, 'oleanParts', 1, 'priorRegions'], [])
        bad('private group dependencies retain exact order', ['modules', 0, 'oleanParts', 2, 'priorRegions'], plan['modules'][0]['oleanParts'][2]['priorRegions'][::-1])
        bad('IR signature starts its own empty group', ['modules', 0, 'irParts', 0, 'priorRegions'], [identifier])
        bad('IR data requires only preceding signature region', ['modules', 0, 'irParts', 1, 'priorRegions'], [identifier])
        for index in range(3):
            bad('wrong olean isModule ' + str(index), ['modules', 0, 'oleanParts', index, 'header', 'isModule'], False)
            bad('primitive Boolean olean isModule ' + str(index), ['modules', 0, 'oleanParts', index, 'header', 'isModule'], 1)
        imports0 = part0['header']['imports']
        require(len(imports0) >= 2, 'fixture first module has import occurrences')
        bad('remove first implicit Init occurrence', ['modules', 0, 'oleanParts', 2, 'header', 'imports'], imports0[1:])
        bad('reorder import occurrences', ['modules', 0, 'oleanParts', 2, 'header', 'imports'], imports0[::-1])
        for key in ['isExported', 'isMeta', 'importAll']:
            bad('changed import flag ' + key, ['modules', 0, 'oleanParts', 2, 'header', 'imports', 0, key], not imports0[0][key])
            bad('nonboolean import flag ' + key, ['modules', 0, 'oleanParts', 2, 'header', 'imports', 0, key], 1)
        check('default false/empty signature header is permitted without equality fiction', lambda:
              plan['modules'][0]['irParts'][0]['header'] == {'isModule': False, 'imports': []} and
              positive['IR_headers_required_source_equal'] is False and positive['IR_producer_authenticated'] is False)
        invalid_ir = replace_at(plan, ['modules', 0, 'irParts', 0, 'header'], {'isModule': 0, 'imports': []})
        check('optional IR header is still strictly typed', lambda: rejects(invalid_ir))
        for key in plan['supplierClaims']:
            bad('supplier claims must be primitive Booleans ' + key, ['supplierClaims', key], 1)
        check('duplicate top JSON keys rejected', lambda:
              rejects(raw_document=b'{"schema":"native_explicit_e7_provider_plan_v1",' + raw[1:]))
        check('floating count spelling rejected', lambda:
              rejects(raw_document=raw.replace(b'"modules":2960', b'"modules":2960.0', 1)))
        check('NaN value rejected', lambda:
              rejects(raw_document=raw.replace(b'"modules":2960', b'"modules":NaN', 1)))
        check('trailing JSON values rejected', lambda: rejects(raw_document=raw + b'{}'))
        check('UTF8 BOM rejected', lambda: rejects(raw_document=b'\xef\xbb\xbf' + raw))
        check('invalid UTF8 rejected', lambda: rejects(raw_document=b'\xff'))
        class EvilDict(dict):
            def items(self):
                raise RuntimeError('must not invoke caller methods')
        check('nonprimitive blob maps rejected without invoking callbacks', lambda: rejects(supplied=EvilDict(blobs)))
        check('baseline fixture not mutated by negative cases', lambda:
              hashlib.sha256(wire(plan)).hexdigest() == original_plan_sha and
              hashlib.sha256(wire({k: hashlib.sha256(v).hexdigest() for k, v in sorted(blobs.items())})).hexdigest() == original_blob_index)
        require(not DENIED, 'pure code attempted actual side effect')
    for name, row in list(PINS.items()):
        bind(R / name, row['sha256'])
    failed = [case for case in CASES if not case['passed']]
    result = {'schema': 'native_e7_provider_plan_pure_cases_v1', 'total': len(CASES),
              'passed': len(CASES) - len(failed), 'failed': failed, 'cases': CASES,
              'inputs': PINS, 'all_input_bytes_rehashed': True, 'seven_identity_fields_unchanged': True,
              'synthetic_fixture_plan_sha256': original_plan_sha, 'synthetic_fixture_plan_bytes': len(raw),
              'synthetic_blob_index_sha256': original_blob_index, 'synthetic_blob_count': len(blobs),
              'synthetic_total_blob_bytes': sum(map(len, blobs.values())), 'positive_result': positive,
              'prohibited_operation_attempts': DENIED, 'only_supplied_synthetic_bytes_used': True,
              'actual_provider_observed': False, 'actual_Lean_compiler_or_supplier_executed': False,
              'execution_authorization': False, 'proof_acceptance': False, 'runtime_acceptance': False,
              'resource_acceptance': False, 'full_port_complete': False}
    with RESULT.open('x') as f:
        json.dump(result, f, indent=2, sort_keys=True, allow_nan=False)
        f.write('\n')
    print(json.dumps({'cases': len(CASES), 'passed': len(CASES) - len(failed), 'failed': failed,
                      'synthetic_plan_bytes': len(raw), 'synthetic_blobs': len(blobs),
                      'synthetic_total_blob_bytes': sum(map(len, blobs.values())), 'full_port_complete': False}, sort_keys=True))
    require(not failed, 'provider plan pure cases failed')


if __name__ == '__main__':
    main()
