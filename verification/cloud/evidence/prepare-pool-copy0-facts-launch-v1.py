#!/usr/bin/env python3
"""Prepare metadata only; never import proof runners or invoke proof tools."""
import ast
import datetime
import hashlib
import importlib.util
import json
from pathlib import Path
from types import SimpleNamespace
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
ORIGIN = Path('/workspace/.proof-native/linux-push-writer-partial583-v1')
BUILD = Path('/workspace/.proof-native/linux-pool-copy0-facts-v1')
PINS = {
    'rocq_extend_partial_v3.py': '0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417',
    'rocq_extend.py': 'd68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa',
    'rocq_partial.py': '5172bd4bfc24d8d70fcff0f4a0382ac4424b2a06a602edb71ac5de16b36ab271',
    'rocq_fresh.py': 'b640fdbc3a6027ef85de1561dd918f8cf225321e6c39f4fd38bc48d046ce826f',
    'rocq_dependencies.py': 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c',
    'linux_job.py': 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
    'pool-copy0-root-reviewed-launch-plan-v1.json': 'fb3897994c63f5a4da0f681f542c3a458cf9e2434d4a1b4564d7833b994c9fbf',
    'pool-copy0-linux-dependencies-v1.json': 'b7d6580a7778bbab0519a990539c27fbdc8109b6dca6298c60ae51b21338c62b',
    'pool-copy0-facts-linux-dependencies-v1.json': '4da4b33af509ff2837ee84db2be22ce08ea1b8c2886b88be35b8a838a7996906',
    'pool-copy0-facts-linux-source-pins-v1.json': '159489450bc0c6ef7e54a1ef2cedf1eaec2fbd1ce91efd99c30a0554dd7a4729',
    'pool-copy0-facts-independent-source-review-v1.json': '8512bbf01529c95f08851d751a59f3e70b962d62648c7089031722ae13d557e2',
    'evidence/pool-copy0-facts-source-v1/manifest.json': '3370643e5424b31d9a80064d5119316796d38d9abe7f333a66c607a4eed4f5ac',
    'evidence/partial583-independent-v1/actual-review-v1.json': '83513e12f0a1c6be369c5250eb8d4f07266a078b26bca1af81a158d1b24ed332',
}

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def read(path):
    return json.loads(Path(path).read_bytes())

def main():
    for name, expected in PINS.items():
        require(sha(CLOUD / name) == expected, 'changed control: ' + name)
    require(not BUILD.exists() and not BUILD.is_symlink(), 'destination is not fresh')
    manifest = read(CLOUD / 'evidence/pool-copy0-facts-source-v1/manifest.json')
    for name, expected in manifest['files'].items():
        require(sha(ROOT / name) == expected, 'changed frozen source: ' + name)
    spec = importlib.util.spec_from_file_location('pinned_source_dependencies', CLOUD / 'rocq_dependencies.py')
    deps = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(deps)
    plan = read(CLOUD / 'pool-copy0-facts-linux-dependencies-v1.json')
    pins = read(CLOUD / 'pool-copy0-facts-linux-source-pins-v1.json')
    require(plan['module_count'] == 589 and len(plan['modules']) == len(plan['order']) == 589, 'wrong closure size')
    require(set(plan['order']) == set(plan['modules']), 'incomplete or duplicate order')
    require(pins == {n: row['sha256'] for n, row in plan['modules'].items()}, 'incomplete pins')
    seen = set()
    for name in plan['order']:
        row = plan['modules'][name]
        path = (ROOT / row['path']).resolve(strict=True)
        require(path.is_relative_to(ROOT) or path.is_relative_to(Path('/workspace/.proof-native/linux-generated')), 'source outside permitted roots')
        require(sha(path) == pins[name], 'source changed: ' + name)
        require(deps.imports(path) == row['imports'], 'source imports changed: ' + name)
        require(set(row['imports']) <= seen, 'non-topological/missing dependency: ' + name)
        seen.add(name)
    reachable = set()
    def visit(name):
        if name not in reachable:
            reachable.add(name)
            for dep in plan['modules'][name]['imports']:
                visit(dep)
    for target in plan['targets']:
        visit(target)
    require(plan['targets'] == ['AguaLArenaPoolCopy0Facts'] and reachable == seen, 'wrong target closure')
    old_plan = read(CLOUD / 'pool-copy0-linux-dependencies-v1.json')
    require(all(plan['modules'][n] == row for n, row in old_plan['modules'].items()), 'old587 source row changed')
    cert_sha = '66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3'
    require(sha(ORIGIN / 'partial-result.json') == cert_sha, 'partial result anchor changed')
    cert = read(ORIGIN / 'partial-result.json')
    require(cert['status'] == 'partial_recursive_kernel_certification_passed' and cert['recursive_kernel_checked'] is True, 'wrong partial status')
    require(cert['source_modules'] == 583 and len(cert['assumption_categories']) == 4 and set(cert['assumption_categories'].values()) == {'empty'}, 'wrong partial kernel scope')
    require(sha(ORIGIN / 'preflight.json') == cert['preflight_sha256'], 'partial preflight changed')
    preflight = read(ORIGIN / 'preflight.json')
    anchored_origin = {'partial-result.json': cert_sha, 'preflight.json': cert['preflight_sha256']}
    for name, key in [('origin-info.json','origin_info_sha256'), ('source-plan.json','source_plan_sha256'), ('origin-index.json','origin_index_sha256'), ('copy-manifest.json','copy_manifest_sha256')]:
        require(sha(ORIGIN / name) == preflight[key], 'partial metadata changed: ' + name)
        anchored_origin[name] = preflight[key]
    info = read(ORIGIN / 'origin-info.json')
    require(len(info['modules']) == 583 and info['identity_sha256'] == cert['origin_identity_sha256'], 'wrong partial source scope/identity')
    actual_review = read(CLOUD / 'evidence/partial583-independent-v1/actual-review-v1.json')
    require(actual_review['certificate_sha256'] == cert_sha and actual_review['source_modules'] == 583, 'wrong origin review')
    # Execute only the exact pure selector AST. Never import the proof driver.
    tree = ast.parse((CLOUD / 'rocq_extend.py').read_text())
    selector = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'select_reuse')
    namespace = {'validate_plan': lambda p: (p['order'], p['modules'], p['targets'])}
    exec(compile(ast.Module(body=[selector], type_ignores=[]), '<pinned-pure-reuse-selector>', 'exec'), namespace)
    reused = namespace['select_reuse'](info['modules'], plan)
    compile_names = [n for n in plan['order'] if n not in reused]
    require(len(reused) == 577 and len(compile_names) == 12, 'unexpected actual reuse split')
    require(all(n not in info['modules'] for n in compile_names), 'unexpected changed-origin recompile')
    # Execute only exact pure resource-policy definitions with primitive stubs.
    tree = ast.parse((CLOUD / 'rocq_extend_partial_v3.py').read_text())
    names = {'EXCEPTION','LINUX_PENDING_SOURCE_PINS','PROFILE'}
    nodes = [n for n in tree.body if (isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id in names for t in n.targets)) or (isinstance(n, ast.FunctionDef) and n.name in {'runner_policy','compile_policy','resource_contract'})]
    namespace = {'linux_job': SimpleNamespace(GIB=1024**3), 'partial': SimpleNamespace(anchor=lambda value: None), 'ext': SimpleNamespace(fresh=SimpleNamespace(PUSH=deps.PUSH, WRITER=deps.WRITER))}
    exec(compile(ast.Module(body=nodes,type_ignores=[]), '<pinned-pure-resource-policy>', 'exec'), namespace)
    contract = namespace['resource_contract']()
    policies = {n: namespace['compile_policy'](n,pins[n]) for n in compile_names}
    require(all(p == contract['baseline_compile_policy'] for p in policies.values()), 'compile exception applies')
    argv = ['python3','-B',str(CLOUD/'rocq_extend_partial_v3.py'),
            '--partial-result',str(ORIGIN/'partial-result.json'),'--partial-result-sha256',cert_sha,
            '--plan',str(CLOUD/'pool-copy0-facts-linux-dependencies-v1.json'),
            '--source-pins',str(CLOUD/'pool-copy0-facts-linux-source-pins-v1.json'),
            '--source-root','/workspace/.proof-native/linux-generated','--prefix','/workspace/.proof-native/opam/conleche-linux',
            '--build',str(BUILD),'--compile-seconds','300','--compile-rss-gib','4',
            '--audit-seconds','3600','--audit-rss-gib','4','--reserve-gib','7']
    result = {
        'schema':'pool_copy0_facts_launch_candidate_v1',
        'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'status':'source_only_prepared_for_root_review_not_execution',
        'command_argv':argv, 'build_must_remain_absent':str(BUILD),
        'control_sha256':PINS, 'preparation_script_sha256':sha(__file__),
        'source_modules':589, 'complete_source_pins_verified':589, 'source_import_edges':sum(len(r['imports']) for r in plan['modules'].values()),
        'targets':plan['targets'], 'expected_reuse':577, 'expected_compile':12,
        'reused_modules':[n for n in plan['order'] if n in reused],
        'fresh_compile_modules':compile_names,
        'origin_modules_not_in_new_closure':sorted(set(info['modules'])-seen),
        'all_old587_source_rows_unchanged':True,
        'origin_metadata_sha256':anchored_origin,
        'origin_identity_sha256':info['identity_sha256'],
        'origin_kernel_receipt':cert['kernel_receipt'],
        'resource_contract':contract, 'fresh_compile_policy':policies,
        'selection_evidence':'Exact pinned select_reuse AST on anchored origin-info + complete current source/import pins; exact pure compile_policy AST for each new module.',
        'origin_verification_boundary':'This metadata preparation rechecks origin certificate/preflight/index/info/plan/copy-map and references prior complete independent actual audit. It does not rehash origin objects or whole toolchain; the unchanged driver must revalidate the complete certificate, all ultimate compiler/copy/kernel receipts, sources/objects and toolchain at launch.',
        'required_before_launch':['root source/command review','exclusive root proof slot','fresh destination','driver live admission with 7 GiB reserve'],
        'required_for_acceptance':['all actual dependency checks/compiles','independent recursive kernel check','independent actual receipt/source/correspondence review'],
        'compiler_executed':False,'kernel_executed':False,'proof_lock_acquired':False,
        'actual_job_started':False,'proof_acceptance':False,'full_port_complete':False,
    }
    for name, expected in PINS.items():
        require(sha(CLOUD/name) == expected, 'control changed during preparation: '+name)
    target = CLOUD/'pool-copy0-facts-launch-candidate-v1.json'
    with target.open('x') as stream:
        json.dump(result,stream,indent=2,sort_keys=True);stream.write('\n')
    print(json.dumps({'path':str(target),'sha256':sha(target),'reuse':len(reused),'compile':compile_names},indent=2))

if __name__ == '__main__':
    main()
