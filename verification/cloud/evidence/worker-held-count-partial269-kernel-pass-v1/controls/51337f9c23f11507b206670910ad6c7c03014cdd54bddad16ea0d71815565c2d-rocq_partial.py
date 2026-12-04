#!/usr/bin/env python3
"""Certify a dependency-closed successful prefix of a failed fresh Linux build.

prepare is source/receipt verification and copying only. execute performs a NEW
guarded recursive kernel audit of the copied subset. Neither invents a full
fresh-driver result nor accepts the failed target or its source correspondence.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import traceback

CLOUD = Path(__file__).resolve().parent
EXTENSION_SHA = 'd68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa'
def sha(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()
SELF_SHA = sha(__file__)
if sha(CLOUD / 'rocq_extend.py') != EXTENSION_SHA:
    raise RuntimeError('reviewed extension verifier changed')
import rocq_extend as ext
import linux_job

def code_guard():
    if sha(__file__) != SELF_SHA or sha(CLOUD / 'rocq_extend.py') != EXTENSION_SHA:
        raise RuntimeError('partial driver or reviewed verifier changed')
    ext.verify_code()
code_guard()

def anchor(value):
    if not isinstance(value, str) or not re.fullmatch(r'[0-9a-f]{64}', value):
        raise RuntimeError('explicit reviewed lowercase SHA256 required')

def write_json(path, value):
    linux_job.exclusive_json(path, value)
    path.chmod(0o444)
    fd = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)

def subset_plan(plan, completed):
    order, entries, _ = ext.validate_plan(plan)
    if not completed or not completed <= set(entries):
        raise RuntimeError('nonempty known completed module set required')
    for name in completed:
        if not set(entries[name]['imports']) <= completed:
            raise RuntimeError('successful compiled subset is not dependency-closed: ' + name)
    imported = {d for name in completed for d in entries[name]['imports']}
    frontier = [name for name in order if name in completed - imported]
    result = {'schema': 'rocq_partial_source_plan_v1', 'order': [n for n in order if n in completed],
              'targets': frontier, 'modules': {n: entries[n] for n in order if n in completed},
              'proof_acceptance': False, 'full_port_complete': False,
              'scope': 'successful source/object subset awaiting its own recursive kernel certification'}
    ext.validate_plan(result)
    return result

def verify_compiled_prefix(origin, expected_identity_sha, prefix):
    """Verify the original full coqdep/source contract and every retained pass."""
    code_guard()
    anchor(expected_identity_sha)
    origin, prefix = origin.resolve(strict=True), prefix.resolve(strict=True)
    evidence = ext.Evidence()
    identity = evidence.json(origin / 'identity.json', expected_identity_sha)
    plan = evidence.json(origin / 'source-plan.json', identity['plan_sha256'])
    order, entries, _ = ext.validate_plan(plan)
    if (identity['driver_sha256'] != ext.FROZEN['rocq_fresh.py'] or identity['runner_sha256'] != ext.FROZEN['linux_job.py'] or
            identity.get('dependency_helper_sha256') != ext.FROZEN['rocq_dependencies.py'] or
            identity['runtime'] != ext.runtime_paths(prefix) or identity['proof_acceptance'] or identity['full_port_complete']):
        raise RuntimeError('only exact reviewed fresh-driver origins are supported')
    tools = {n: prefix / 'bin' / n for n in ('coqc', 'coqchk', 'coqdep', 'ocamlc')}
    tool_hashes = {n: sha(p) for n, p in tools.items()}
    if identity['library_sha256'] != ext.fresh.libraries(prefix) or identity['tool_sha256'] != tool_hashes:
        raise RuntimeError('complete original toolchain inventory changed')
    base_records = ext.fresh.source_provenance({})['records']
    extras = set(identity['source_provenance']['records']) - set(base_records)
    if len(extras) > 1:
        raise RuntimeError('unsupported source provenance additions')
    provenance = ext.fresh.source_provenance(entries, Path(next(iter(extras))) if extras else None)
    if provenance != identity['source_provenance']:
        raise RuntimeError('original source provenance differs')
    for path, digest in provenance['records'].items():
        evidence.check(path, digest, True)
    for n in order:
        evidence.check(origin / (n + '.v'), entries[n]['sha256'])
    specs = [('coqc', '--version', r'version 9\.2(?:\.0)?(?:\s|$).*OCaml 5\.4\.1'),
             ('ocamlc', '-version', r'^5\.4\.1\s*$'),
             ('coqc', '-where', '^' + re.escape(identity['runtime']['ROCQLIB']) + r'\s*$')]
    for tool, flag, pattern in specs:
        candidates = []
        for path in sorted((origin / 'evidence').glob('*/receipt.json')):
            row = ext.read(path)
            if row.get('command') == [str(tools[tool]), flag] and row.get('status') == 'command_passed_not_proof_accepted':
                candidates.append(path)
        if not candidates:
            raise RuntimeError('missing original successful version receipt')
        _, attempt = ext.verify_receipt(ext.receipt_ref(candidates[-1]), [str(tools[tool]), flag], origin,
                                        [], [], tool_hashes[tool], evidence)
        if not re.search(pattern, (attempt / 'command.log').read_text(), re.S):
            raise RuntimeError('original version/library output differs')
    inputs = [origin / (n + '.v') for n in order]
    saved = evidence.json(origin / 'coqdep.json')
    command = [str(tools['coqdep']), '-sort', '-R', '.', 'ConLeche'] + [n + '.v' for n in order]
    _, attempt = ext.verify_receipt(saved, command, origin, inputs, [], tool_hashes['coqdep'], evidence)
    if saved['order'] != ext.parse_sort((attempt / 'command.log').read_text(), plan):
        raise RuntimeError('original retained sort differs')
    adjacency = sorted(origin.glob('dependency-adjacency-*.json'))
    if not adjacency:
        raise RuntimeError('original authoritative dependency adjacency missing')
    for path in adjacency:
        row = evidence.json(path)
        command = [str(tools['coqdep']), '-R', '.', 'ConLeche'] + [n + '.v' for n in order]
        _, attempt = ext.verify_receipt(row, command, origin, inputs, [], tool_hashes['coqdep'], evidence)
        if row['imports'] != ext.fresh.dependency_adjacency((attempt / 'command.log').read_text(), entries, origin, prefix):
            raise RuntimeError('original retained adjacency differs')
    marker_paths = sorted((origin / 'compiled').glob('*.json'))
    completed = {p.stem for p in marker_paths}
    partial = subset_plan(plan, completed)
    modules = {}
    for n in partial['order']:
        path = origin / 'compiled' / (n + '.json')
        marker = evidence.json(path)
        source, obj = origin / (n + '.v'), origin / (n + '.vo')
        inputs = [source] + [origin / (d + '.vo') for d in entries[n]['imports']]
        command = [str(tools['coqc']), '-q', '-R', '.', 'ConLeche', n + '.v']
        ext.verify_receipt(marker, command, origin, inputs, [obj], tool_hashes['coqc'], evidence)
        if marker['source_sha256'] != entries[n]['sha256'] or marker['object_sha256'] != evidence.artifact_hash(obj):
            raise RuntimeError('retained source/object marker differs: ' + n)
        modules[n] = {'source_sha256': marker['source_sha256'], 'object_sha256': marker['object_sha256'],
                      'imports': entries[n]['imports'], 'compile_receipt': {k: marker[k] for k in ('receipt', 'receipt_sha256')},
                      'marker': str(path), 'marker_sha256': sha(path)}
    evidence.recheck()
    code_guard()
    return {'schema': 'rocq_verified_compiled_prefix_v1', 'build': str(origin), 'prefix': str(prefix),
            'identity_sha256': expected_identity_sha, 'identity': identity, 'original_plan': plan,
            'subset_plan': partial, 'modules': modules, 'metadata': evidence.metadata, 'artifacts': evidence.artifacts,
            'proof_acceptance': False, 'full_port_complete': False}

def copy_record(name, info, build):
    old = info['modules'][name]
    return {'kind': 'partial_audit_verified_byte_copy_not_compilation', 'module': name,
            'original_build': info['build'], 'original_identity_sha256': info['identity_sha256'],
            'source_sha256': old['source_sha256'], 'object_sha256': old['object_sha256'],
            'destination_source': str(build / (name + '.v')), 'destination_object': str(build / (name + '.vo')),
            'original_compile_receipt': old['compile_receipt'], 'original_marker_sha256': old['marker_sha256'],
            'prerequisites': {d: {'source_sha256': info['modules'][d]['source_sha256'],
                                  'object_sha256': info['modules'][d]['object_sha256'],
                                  'compile_receipt_sha256': info['modules'][d]['compile_receipt']['receipt_sha256']}
                              for d in old['imports']}, 'proof_acceptance': False, 'full_port_complete': False}

def prepare(origin, identity_sha, prefix, build, expected_count):
    code_guard()
    info = verify_compiled_prefix(origin, identity_sha, prefix)
    if len(info['modules']) != expected_count:
        raise RuntimeError('compiled subset count differs from requested reviewed boundary')
    build = build.resolve()
    build.mkdir(parents=True, exist_ok=False)
    (build / 'copies').mkdir()
    for n in info['subset_plan']['order']:
        for suffix, key in (('.v', 'source_sha256'), ('.vo', 'object_sha256')):
            ext.copy_checked(Path(info['build']) / (n + suffix), build / (n + suffix), info['modules'][n][key])
        write_json(build / 'copies' / (n + '.json'), copy_record(n, info, build))
    snapshots = ext.snapshot_origin(info, build)
    write_json(build / 'origin-info.json', info)
    write_json(build / 'source-plan.json', info['subset_plan'])
    write_json(build / 'origin-index.json', snapshots)
    write_json(build / 'copy-manifest.json', {n: sha(build / 'copies' / (n + '.json')) for n in info['modules']})
    preflight = {'schema': 'rocq_partial_preflight_v1', 'status': 'prepared_no_kernel_execution',
        'driver_sha256': SELF_SHA, 'extension_verifier_sha256': EXTENSION_SHA,
        'origin_build': info['build'], 'origin_identity_sha256': identity_sha, 'prefix': info['prefix'],
        'origin_info_sha256': sha(build / 'origin-info.json'), 'source_plan_sha256': sha(build / 'source-plan.json'),
        'origin_index_sha256': sha(build / 'origin-index.json'), 'copy_manifest_sha256': sha(build / 'copy-manifest.json'),
        'compiled_subset_modules': len(info['modules']), 'original_plan_modules': len(info['original_plan']['modules']),
        'targets': info['subset_plan']['targets'], 'proof_acceptance': False, 'full_port_complete': False,
        'scope': 'verified compiled/copy subset only; no recursive kernel result or failed-target acceptance'}
    write_json(build / 'preflight.json', preflight)
    verify_prepared(build, sha(build / 'preflight.json'), prefix)
    return preflight

def verify_prepared(build, expected_preflight_sha, prefix):
    code_guard()
    anchor(expected_preflight_sha)
    build, prefix = build.resolve(strict=True), prefix.resolve(strict=True)
    evidence = ext.Evidence()
    preflight = evidence.json(build / 'preflight.json', expected_preflight_sha)
    if (preflight['schema'] != 'rocq_partial_preflight_v1' or preflight['status'] != 'prepared_no_kernel_execution' or
            preflight['driver_sha256'] != SELF_SHA or preflight['extension_verifier_sha256'] != EXTENSION_SHA or
            preflight['prefix'] != str(prefix) or preflight['proof_acceptance'] or preflight['full_port_complete']):
        raise RuntimeError('unsupported partial preflight identity')
    info = evidence.json(build / 'origin-info.json', preflight['origin_info_sha256'])
    plan = evidence.json(build / 'source-plan.json', preflight['source_plan_sha256'])
    snapshots = evidence.json(build / 'origin-index.json', preflight['origin_index_sha256'])
    copies = evidence.json(build / 'copy-manifest.json', preflight['copy_manifest_sha256'])
    actual = verify_compiled_prefix(Path(preflight['origin_build']), preflight['origin_identity_sha256'], prefix)
    if (actual != info or plan != info['subset_plan'] or preflight['compiled_subset_modules'] != len(info['modules']) or
            preflight['original_plan_modules'] != len(info['original_plan']['modules']) or preflight['targets'] != plan['targets'] or
            set(copies) != set(info['modules']) or set(snapshots) != set(info['metadata'])):
        raise RuntimeError('prepared partial lineage/source boundary changed')
    for source, row in snapshots.items():
        destination = Path(row['snapshot']).resolve(strict=True)
        if not destination.is_relative_to(build / 'origin-evidence') or row['sha256'] != info['metadata'][source]:
            raise RuntimeError('origin snapshot mapping differs')
        evidence.check(source, row['sha256'], True)
        evidence.check(destination, row['sha256'], True)
    for n in plan['order']:
        marker = evidence.json(build / 'copies' / (n + '.json'), copies[n])
        if marker != copy_record(n, info, build):
            raise RuntimeError('partial copied source/object/prerequisite lineage differs')
        evidence.check(build / (n + '.v'), info['modules'][n]['source_sha256'])
        evidence.check(build / (n + '.vo'), info['modules'][n]['object_sha256'])
    evidence.recheck()
    return preflight, info

def control_files(build, info):
    return ([build / n for n in ('preflight.json', 'origin-info.json', 'source-plan.json', 'origin-index.json', 'copy-manifest.json')]
            + [build / 'copies' / (n + '.json') for n in info['subset_plan']['order']]
            + [Path(info['build']) / 'identity.json', Path(info['build']) / 'source-plan.json', Path(__file__), CLOUD / 'rocq_extend.py']
            + [CLOUD / n for n in ext.FROZEN])

def kernel_command(prefix, plan):
    return [str(prefix / 'bin/coqchk'), '-silent', '-o', '-R', '.', 'ConLeche'] + ['ConLeche.' + n for n in plan['targets']]

def kernel_inputs(build, info):
    return [build / (n + suffix) for n in info['subset_plan']['order'] for suffix in ('.v', '.vo')] + control_files(build, info)

def execute(build, preflight_sha, prefix, seconds=3600, rss_gib=16, reserve_gib=7):
    build, prefix = build.resolve(strict=True), prefix.resolve(strict=True)
    if (build / 'partial-result.json').exists() or (build / 'evidence').exists():
        raise RuntimeError('partial certification is not resumable; preserve previous result')
    preflight, info = verify_prepared(build, preflight_sha, prefix)
    for name in ('COQPATH', 'ROCQPATH', 'OCAMLPARAM', 'OCAMLRUNPARAM'):
        if os.environ.get(name):
            raise RuntimeError('unsupported ambient runtime override: ' + name)
    os.environ.update(ext.runtime_paths(prefix))
    os.environ['PATH'] = str(prefix / 'bin') + os.pathsep + os.environ.get('PATH', '')
    result = {'schema': 'rocq_partial_certificate_v1', 'status': 'not_passed', 'driver_sha256': SELF_SHA,
              'extension_verifier_sha256': EXTENSION_SHA, 'preflight_sha256': preflight_sha,
              'origin_identity_sha256': info['identity_sha256'], 'proof_acceptance': False, 'full_port_complete': False,
              'scope': 'separate partial recursive kernel certification; not original full-plan or failed-target acceptance'}
    try:
        command, inputs = kernel_command(prefix, info['subset_plan']), kernel_inputs(build, info)
        attempt, receipt = linux_job.run(command, build, build / 'evidence', inputs, [], seconds,
                                         int(rss_gib * linux_job.GIB), int(reserve_gib * linux_job.GIB))
        result['kernel_receipt'] = ext.receipt_ref(attempt / 'receipt.json')
        if receipt['status'] != 'command_passed_not_proof_accepted':
            raise RuntimeError('partial recursive kernel command failed: ' + str(attempt))
        summary = ext.fresh.kernel_summary((attempt / 'command.log').read_text())
        after, after_info = verify_prepared(build, preflight_sha, prefix)
        if after != preflight or after_info != info:
            raise RuntimeError('partial origin changed during audit')
        evidence = ext.Evidence()
        ext.verify_receipt(result['kernel_receipt'], command, build, inputs, [], info['identity']['tool_sha256']['coqchk'], evidence)
        evidence.recheck()
        code_guard()
        result.update(status='partial_recursive_kernel_certification_passed', targets=info['subset_plan']['targets'],
                      source_modules=len(info['modules']), original_plan_modules=len(info['original_plan']['modules']),
                      recursive_kernel_checked=True, assumption_categories=summary,
                      source_plan_sha256=preflight['source_plan_sha256'], copy_manifest_sha256=preflight['copy_manifest_sha256'])
    except BaseException:
        result['exception'] = traceback.format_exc()
        raise
    finally:
        write_json(build / 'partial-result.json', result)
    return result

def verify_certificate(result_path, expected_result_sha, prefix):
    """Only this strict read-only gate can expose a future extension origin."""
    code_guard()
    anchor(expected_result_sha)
    result_path, prefix = result_path.resolve(strict=True), prefix.resolve(strict=True)
    if result_path.name != 'partial-result.json':
        raise RuntimeError('explicit partial certificate path required')
    evidence = ext.Evidence()
    result = evidence.json(result_path, expected_result_sha)
    if (result['schema'] != 'rocq_partial_certificate_v1' or result['status'] != 'partial_recursive_kernel_certification_passed' or
            result['driver_sha256'] != SELF_SHA or result['extension_verifier_sha256'] != EXTENSION_SHA or
            result['recursive_kernel_checked'] is not True or result['proof_acceptance'] or result['full_port_complete']):
        raise RuntimeError('partial certificate has no accepted execution boundary')
    build = result_path.parent
    preflight, info = verify_prepared(build, result['preflight_sha256'], prefix)
    if (result['origin_identity_sha256'] != info['identity_sha256'] or result['targets'] != info['subset_plan']['targets'] or
            result['source_modules'] != len(info['modules']) or result['original_plan_modules'] != len(info['original_plan']['modules']) or
            result['source_plan_sha256'] != preflight['source_plan_sha256'] or result['copy_manifest_sha256'] != preflight['copy_manifest_sha256']):
        raise RuntimeError('partial certificate scope or provenance differs')
    _, attempt = ext.verify_receipt(result['kernel_receipt'], kernel_command(prefix, info['subset_plan']), build,
                                    kernel_inputs(build, info), [], info['identity']['tool_sha256']['coqchk'], evidence)
    summary = ext.fresh.kernel_summary((attempt / 'command.log').read_text())
    if result['assumption_categories'] != summary:
        raise RuntimeError('partial kernel assumption summary differs')
    evidence.recheck()
    code_guard()
    return result, preflight, info

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='action', required=True)
    p = sub.add_parser('prepare')
    for n in ('origin-build', 'prefix', 'build'):
        p.add_argument('--' + n, type=Path, required=True)
    p.add_argument('--origin-identity-sha256', required=True)
    p.add_argument('--expected-module-count', type=int, required=True)
    p = sub.add_parser('execute')
    for n in ('prefix', 'build'):
        p.add_argument('--' + n, type=Path, required=True)
    p.add_argument('--preflight-sha256', required=True)
    p.add_argument('--audit-seconds', type=float, default=3600)
    p.add_argument('--audit-rss-gib', type=float, default=16)
    p.add_argument('--reserve-gib', type=float, default=7)
    p = sub.add_parser('verify')
    p.add_argument('--prefix', type=Path, required=True)
    p.add_argument('--result', type=Path, required=True)
    p.add_argument('--result-sha256', required=True)
    args = parser.parse_args()
    if args.action == 'prepare':
        result = prepare(args.origin_build, args.origin_identity_sha256, args.prefix, args.build, args.expected_module_count)
        print(json.dumps({'status': result['status'], 'modules': result['compiled_subset_modules'], 'targets': result['targets'],
                          'preflight_sha256': sha(args.build / 'preflight.json')}))
    elif args.action == 'execute':
        result = execute(args.build, args.preflight_sha256, args.prefix, args.audit_seconds, args.audit_rss_gib, args.reserve_gib)
        print(json.dumps({'status': result['status'], 'modules': result['source_modules'], 'targets': result['targets']}))
    else:
        result, _, _ = verify_certificate(args.result, args.result_sha256, args.prefix)
        print(json.dumps({'status': 'partial_certificate_strictly_verified_read_only', 'modules': result['source_modules'], 'targets': result['targets']}))

if __name__ == '__main__':
    main()
