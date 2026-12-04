#!/usr/bin/env python3
"""Freeze the proof-only selector repair and complete 589/623 source maps."""
import ast
import difflib
import hashlib
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
BUILD = Path('/workspace/.proof-native/linux-pool-copy0-facts-v3')
DEST = CLOUD / 'evidence/pool-alloc0-selector-repair-v4'
NAME = 'AguaLArenaPoolAlloc0'

def sha(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def read(path):
    return json.loads(Path(path).read_bytes())

def write(path, value):
    with Path(path).open('x') as f:
        json.dump(value, f, indent=2, sort_keys=True)
        f.write('\n')

def main():
    failure = CLOUD / 'evidence/pool-copy0-facts-failure-v3/manifest.json'
    need(sha(failure) == '1c21bde99107e7da3a65ff3991a209be2cdcdc978d585a54de5aa0d6d47d1b21', 'pre-edit archive manifest changed')
    preserved = read(failure)
    need(sha(ROOT / preserved['archive']) == preserved['archive_sha256'], 'pre-edit archive changed')
    for row in preserved['files'].values():
        if row['source'] != str(ROOT / 'rocq' / (NAME + '.v')):
            need(sha(row['source']) == row['sha256'], 'preserved input changed: ' + row['source'])
    before = (BUILD / (NAME + '.v')).read_text()
    after = (ROOT / 'rocq' / (NAME + '.v')).read_text()
    need(sha(BUILD / (NAME + '.v')) == '445cf5bc476078562115931143285404cf6cb22487a707e84377569941506268', 'old allocator changed')
    need(sha(ROOT / 'rocq' / (NAME + '.v')) == '16eca8f2566c7702453ce4531684f68e34dfec2a1878d066015f5875508d1be2', 'new allocator changed')
    insertion = ('   change(evalBin BShr(poolTop(heap s))(W 40))with(poolTier(poolTop(heap s)))in Run.\n'
                 '   change(eqb(poolTier(poolTop(heap s)))(W 0))with(alloc0Low(poolTop(heap s)))in Run.\n'
                 '   rewrite Low in Run;cbn[bind]in Run.\n')
    need(after.count(insertion) == 2 and after.replace(insertion, '') == before, 'not the exact symmetric tactic insertions')
    proof = re.compile(r'Proof\.(.*?)Qed\.', re.S)
    old_proofs, new_proofs = proof.findall(before), proof.findall(after)
    need(len(old_proofs) == len(new_proofs) == 6, 'unexpected proof count')
    need(proof.sub('Proof. Qed.', before) == proof.sub('Proof. Qed.', after), 'nonproof bytes changed')
    need([i for i, pair in enumerate(zip(old_proofs, new_proofs), 1) if pair[0] != pair[1]] == [2], 'other proof changed')
    headers = re.findall(r'(?m)^((?:Theorem|Lemma)\s+(\w+)\b.*?)(?=\nProof\.)', before, re.S)
    need(len(headers) == 6, 'unexpected statement count')
    statements = {name: {'text': text, 'sha256': hashlib.sha256(text.encode()).hexdigest()} for text, name in headers}
    frozen = CLOUD / 'evidence/pool-copy0-slots-repair-v3/manifest.json'
    for path, digest in read(frozen)['files'].items():
        need(sha(ROOT / path) == digest, 'old v3 frozen source evidence changed')
    dep = CLOUD / 'rocq_dependencies.py'
    need(sha(dep) == 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c', 'dependency parser changed')
    sys.path.insert(0, str(CLOUD))
    import rocq_dependencies as deps
    DEST.mkdir(exist_ok=False)
    files = [Path(__file__)]
    for name, text in [(NAME + '.v3.v', before), (NAME + '.v4.v', after),
                       ('source.diff', ''.join(difflib.unified_diff(before.splitlines(True), after.splitlines(True), fromfile=NAME + '.v3', tofile=NAME + '.v4')))]:
        p = DEST / name
        with p.open('x') as f:
            f.write(text)
        files.append(p)
    plans = {}
    for stem, target, count, edges in [('pool-copy0-facts', 'AguaLArenaPoolCopy0Facts', 589, 5379),
                                       ('pool-copy0-string-query', 'AguaLArenaPoolCopy0StringQuery', 623, 5700)]:
        oldpath = CLOUD / (stem + '-linux-dependencies-v3.json')
        old = read(oldpath)
        plan = deps.plan([target], extra_roots=[Path('/workspace/.proof-native/linux-generated')])
        need(plan['module_count'] == len(plan['order']) == len(plan['modules']) == count, 'incomplete new plan')
        need(plan['order'] == old['order'] and plan['targets'] == old['targets'], 'order or targets changed')
        need(sum(len(row['imports']) for row in plan['modules'].values()) == edges, 'edge count changed')
        seen = set()
        for name in plan['order']:
            row = plan['modules'][name]
            path = (ROOT / row['path']).resolve(strict=True)
            need(path.is_relative_to(ROOT) or path.is_relative_to('/workspace/.proof-native/linux-generated'), 'unapproved source root')
            need(sha(path) == row['sha256'] and deps.imports(path) == row['imports'], 'source/import mismatch')
            need(set(row['imports']) <= seen, 'not topological')
            seen.add(name)
            expected = dict(old['modules'][name])
            if name == NAME:
                expected['sha256'] = sha(ROOT / 'rocq' / (NAME + '.v'))
            need(row == expected, 'unexpected changed row: ' + name)
        pp = CLOUD / (stem + '-linux-dependencies-v4.json')
        sp = CLOUD / (stem + '-linux-source-pins-v4.json')
        write(pp, plan)
        write(sp, {name: row['sha256'] for name, row in plan['modules'].items()})
        files.extend([pp, sp])
        plans[stem] = {'path': str(pp.relative_to(ROOT)), 'sha256': sha(pp), 'pins_path': str(sp.relative_to(ROOT)),
                       'pins_sha256': sha(sp), 'modules': count, 'edges': edges,
                       'prior_v3_plan_sha256': sha(oldpath), 'only_changed_source': NAME,
                       'all_imports_targets_order_unchanged': True}
    p589 = read(ROOT / plans['pool-copy0-facts']['path'])
    p623 = read(ROOT / plans['pool-copy0-string-query']['path'])
    need(all(p623['modules'][name] == row for name, row in p589['modules'].items()), '589 not exact submap of 623')
    origin = Path('/workspace/.proof-native/linux-push-writer-partial583-v1')
    cert = '66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3'
    need(sha(origin / 'partial-result.json') == cert and sha(origin / 'origin-info.json') == 'cce66a5a521788fa0922ac36d5a3d876024989561187b724c34d35a212f2223e', 'original partial583 changed')
    selector_path = CLOUD / 'rocq_extend.py'
    need(sha(selector_path) == 'd68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa', 'reuse selector changed')
    selector = next(n for n in ast.parse(selector_path.read_text()).body if isinstance(n, ast.FunctionDef) and n.name == 'select_reuse')
    ns = {'validate_plan': lambda p: (p['order'], p['modules'], p['targets'])}
    exec(compile(ast.Module(body=[selector], type_ignores=[]), '<source-only-reuse-selector>', 'exec'), ns)
    reuse = ns['select_reuse'](read(origin / 'origin-info.json')['modules'], p589)
    fresh = [n for n in p589['order'] if n not in reuse]
    need(len(reuse) == 577 and len(fresh) == 12, 'reuse split changed')
    prior = CLOUD / 'pool-copy0-facts-root-launch-plan-v3.json'
    need(sha(prior) == 'f1510bfe5badcfb99547548d1ed7952b8614717b0ccf5d1e8d9b11d54e9d5824', 'prior launch changed')
    original = read(prior)
    argv = list(original['command_argv'])
    for flag, value in [('--plan', str(ROOT / plans['pool-copy0-facts']['path'])),
                        ('--source-pins', str(ROOT / plans['pool-copy0-facts']['pins_path'])),
                        ('--build', '/workspace/.proof-native/linux-pool-copy0-facts-v4')]:
        argv[argv.index(flag) + 1] = value
    need(not Path(argv[argv.index('--build') + 1]).exists(), 'fresh candidate destination exists')
    import review_rocq_extension_v3 as reviewer
    need(sha(CLOUD / 'review_rocq_extension_v3.py') == '35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281', 'launch parser changed')
    parsed = reviewer.parse_launch_argv(argv, True)
    limits = {'compile_seconds': 300, 'compile_rss_gib': 4, 'audit_seconds': 3600, 'audit_rss_gib': 4, 'reserve_gib': 7}
    need(all(parsed[key] == val for key, val in limits.items()), 'resource settings changed')
    candidate = {
        'schema': 'pool_alloc0_selector_repair_launch_candidate_v4', 'status': 'prepared_for_root_review_not_execution',
        'command_argv': argv, 'driver_sha256': original['driver_sha256'],
        'plan_sha256': plans['pool-copy0-facts']['sha256'], 'source_pins_sha256': plans['pool-copy0-facts']['pins_sha256'],
        'partial_certificate_sha256': cert, 'source_modules': 589, 'expected_reuse': 577, 'expected_compile': 12,
        'fresh_compile_modules': fresh, 'prior_root_launch_sha256': sha(prior),
        'failure_preservation_sha256': sha(failure), 'limits_unchanged': True,
        'launcher_environment': {'PYTHONDONTWRITEBYTECODE': '1'}, 'actual_job_started': False,
        'execution_authorization': False, 'ready': False, 'proof_acceptance': False, 'full_port_complete': False,
    }
    cp = CLOUD / 'pool-copy0-facts-launch-candidate-v4.json'
    write(cp, candidate)
    files.append(cp)
    report = {
        'schema': 'pool_alloc0_selector_repair_source_v4', 'status': 'source_frozen_for_independent_review_no_proof_execution',
        'source_before_sha256': sha(BUILD / (NAME + '.v')), 'source_after_sha256': sha(ROOT / 'rocq' / (NAME + '.v')),
        'failure_manifest_sha256': sha(failure), 'failure_archive_sha256': preserved['archive_sha256'],
        'old_v3_source_freeze_sha256': sha(frozen), 'statements': statements,
        'six_statements_and_all_nonproof_bytes_identical': True, 'only_changed_proof': 'pool_alloc0_success',
        'edit_scope': 'Two identical three-line tactic insertions; refold the second, newly exposed store selector and rewrite the already established Low equation before each bound split.',
        'diagnosis': 'The actual failure is an ordinary tactic failure at the false store-bound discriminate. The earlier tier test chooses local2; the later Ite independently tests the same preserved local1 after guard reductions. Without rewriting this exposed selector, Run can still contain a conditional instead of a primitive Error-versus-Ok equality.',
        'no_statement_definition_premise_or_upstream_body_changes': True,
        'source_review_limit': 'No compiler or kernel has checked these new proof tactics; successful invocation semantics and existing mathematical obligations remain unchanged.',
        'plans': plans, 'new589_exact_submap_of623': True, 'launch_candidate_sha256': sha(cp),
        'original_partial583_is_only_reuse_origin': True, 'failed_v3_objects_not_reused': True,
        'fixed_resource_profile': limits, 'frozen35c_launch_parser_passed': True,
        'compiler_executed': False, 'coqdep_executed': False, 'kernel_executed': False,
        'proof_lock_acquired': False, 'ready': False, 'proof_acceptance': False, 'full_port_complete': False,
    }
    rp = CLOUD / 'pool-alloc0-selector-repair-source-v4.json'
    write(rp, report)
    files.append(rp)
    write(DEST / 'manifest.json', {'schema': 'pool_alloc0_selector_repair_freeze_v4',
                                 'files': {str(p.relative_to(ROOT)): sha(p) for p in files},
                                 'proof_acceptance': False, 'full_port_complete': False})
    print(json.dumps({'source_sha256': report['source_after_sha256'], 'plans': plans,
                      'launch_candidate_sha256': sha(cp), 'report_sha256': sha(rp),
                      'manifest_sha256': sha(DEST / 'manifest.json')}, indent=2))

if __name__ == '__main__':
    main()
