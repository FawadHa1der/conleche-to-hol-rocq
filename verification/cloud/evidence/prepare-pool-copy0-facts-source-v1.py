#!/usr/bin/env python3
"""Freeze source-only scratch-copy facts; no Rocq/native commands or locks."""
import hashlib
import importlib.util
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT/'verification/cloud'
DEST = CLOUD/'evidence/pool-copy0-facts-source-v1'
EXPECTED = {
    'AguaLArenaPoolCopy0Memory': '771d07b5953e08cbc418587c6bf231a5e678fcb572d78d825186f44e7151db12',
    'AguaLArenaPoolCopy0Facts': '269705911895d5c9930bf0b9af1a944c8bd8b00ef2683eddd3978eb0d3fcc980',
}

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def require(value, message):
    if not value:
        raise ValueError(message)

def read(path):
    return json.loads(Path(path).read_text())

def write(path, value):
    with Path(path).open('x') as out:
        json.dump(value, out, indent=2, sort_keys=True)
        out.write('\n')

def main():
    old_manifest = CLOUD/'evidence/pool-copy0-source-v1/manifest.json'
    for path, digest in read(old_manifest)['files'].items():
        require(sha(ROOT/path) == digest, 'old frozen composition changed: '+path)
    old_plan_path = CLOUD/'pool-copy0-linux-dependencies-v1.json'
    require(sha(old_plan_path) == 'b7d6580a7778bbab0519a990539c27fbdc8109b6dca6298c60ae51b21338c62b', '587 plan changed')
    spec = importlib.util.spec_from_file_location('source_dependencies', CLOUD/'rocq_dependencies.py')
    deps = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(deps)
    statements = {}
    for name, digest in EXPECTED.items():
        path = ROOT/'rocq'/(name+'.v')
        require(sha(path) == digest, 'candidate changed: '+name)
        text = path.read_text()
        lexical = deps.uncomment(text)
        count = 18 if name.endswith('Memory') else 3
        require(lexical.count('Proof.') == lexical.count('Qed.') == count, 'proof count mismatch')
        require(not re.search(r'\b(?:Admitted|admit|Axioms?|Parameters?)\b', lexical), 'unsafe declaration')
        found = {m[1]: hashlib.sha256(m[0].removesuffix('\nProof.').encode()).hexdigest()
                 for m in re.finditer(r'\b(?:Theorem|Lemma)\s+(\w+)\b.*?\nProof\.', text, re.S)}
        require(len(found) == count, 'statement extraction mismatch')
        statements[name] = found
    plan = deps.plan(['AguaLArenaPoolCopy0Facts'], extra_roots=[Path('/workspace/.proof-native/linux-generated')])
    require(plan['module_count'] == 589, 'unexpected closure size')
    old_plan = read(old_plan_path)
    for name, row in old_plan['modules'].items():
        require(plan['modules'][name] == row, 'old587 mapping changed: '+name)
    seen = set()
    pins = {}
    for name in plan['order']:
        row = plan['modules'][name]
        require(sha(ROOT/row['path']) == row['sha256'], 'source changed: '+name)
        require(deps.imports(ROOT/row['path']) == row['imports'], 'imports changed: '+name)
        require(set(row['imports']) <= seen, 'missing/non-topological edge: '+name)
        seen.add(name)
        pins[name] = row['sha256']
    require(len(seen) == len(plan['order']) == len(plan['modules']), 'order/closure mismatch')
    checkpoint = read(ROOT/'verification/x64/checker-typed-name-string-projection-checkpoint.json')
    historical = {n:r['source_sha256'] for n,r in {**checkpoint['dependencies'], **checkpoint['targets']}.items()}
    pending = sorted(n for n in pins if historical.get(n) != pins[n])
    require(set(pending) == {'AguaLArenaPoolGrow0','AguaLArenaPoolAlloc0','AguaLArenaPoolCopy0Loop',
                             'AguaLArenaPoolCopy0','AguaLArenaPoolCopy0Memory','AguaLArenaPoolCopy0Facts'}, 'historical source mismatch')
    upstream = Path('/workspace/upstream-con-agua/ConAgua/Arena/PromoteCopy.lean')
    require(sha(upstream) == '8665cc4006bba52fb910ef619538b1661c3070dcd55fa5a78b15847b0c5fe0ac', 'upstream changed')
    DEST.mkdir(exist_ok=False)
    for name in EXPECTED:
        with (DEST/(name+'.v')).open('xb') as out:
            out.write((ROOT/'rocq'/(name+'.v')).read_bytes())
    plan_path = CLOUD/'pool-copy0-facts-linux-dependencies-v1.json'
    if plan_path.exists():
        diagnostic = CLOUD/'evidence/pool-copy0-facts-unfrozen-dependency-draft-v1.json'
        require(not diagnostic.exists(), 'preserve existing diagnostic draft')
        plan_path.rename(diagnostic)
    write(plan_path, plan)
    pins_path = CLOUD/'pool-copy0-facts-linux-source-pins-v1.json'
    write(pins_path, pins)
    report = {
        'schema': 'pool_copy0_scratch_facts_source_preparation_v1',
        'status': 'frozen_source_candidate_pending_hash_bound_independent_review_and_ordinary_elaboration',
        'full_port_complete': False, 'proof_acceptance': False, 'ready': False,
        'compiler_executed': False, 'coqdep_executed': False, 'kernel_executed': False, 'proof_lock_acquired': False,
        'sources': {str((ROOT/'rocq'/(n+'.v')).relative_to(ROOT)):h for n,h in EXPECTED.items()},
        'statement_sha256': statements, 'proposed_proofs': 21,
        'plan': {'path': str(plan_path.relative_to(ROOT)), 'sha256': sha(plan_path), 'modules': 589,
                 'import_edges': sum(len(r['imports']) for r in plan['modules'].values()),
                 'historical_source_matches': 589-len(pending), 'pending': pending,
                 'current_source_hashes_and_imports_match': True},
        'pins': {'path': str(pins_path.relative_to(ROOT)), 'sha256': sha(pins_path), 'count': len(pins)},
        'old587_plan_sha256': sha(old_plan_path), 'old_composition_manifest_sha256': sha(old_manifest),
        'all_old587_source_rows_unchanged': True,
        'upstream': {'path': str(upstream), 'sha256': sha(upstream),
                     'commit': '25e131275d8e9df910c725eb770326f10a25a04e'},
        'mapping': {'memory_induction': 'PromoteCopy.lean:288 cp0W_facts; bounded old-prefix + copied-read specialization, not full arbitrary-index optional interval equation',
                    'source_read_separation': 'PromoteCopy.lean:281 prd_set64_pool',
                    'scratch_model': 'PromoteCopy.lean:358 copy0_facts',
                    'old_live_observations': 'PromoteCopy.lean:172 Grow0.slice and :465 Grow0.slKeep',
                    'successful_invoke': "PromoteCopy.lean:128 poolCopy0_spec' composed with the above copy facts"},
        'public_actual_call_premises': ['exact Fn1314 and Fn1312 program lookups', 'actual successful whole invoke',
            'initial PoolOK', 'initial scratch top >=2^40', 'initial live source slice', 'source offset >=2^40 (explicit upstream hypothesis)'],
        'derived_conditions': ['strict source end <2^41 from initial live slice and pool top',
            'destination capacity/nonwrap from actual allocator guards', 'optional reads below ORIGINAL saved frontier unchanged',
            'original-input source values via high-array separation', 'PoolGrow0/PoolSlKeep/PoolOK/new persistent slice',
            'exact pointwise/poolWords/namePoolBytes payload equality', 'separate byte/global frames and unchanged top/flag'],
        'not_assumed': ['final heap', 'Grow0', 'SlKeep', 'output payload equality', 'nonoverlap oracle', 'successful callee contract'],
        'scope_pitfall_avoided': 'No Grow0 claim from alloc0Mem to final; its advanced saved frontier includes copied cells. Growth is constructed directly from original memory.',
        'source_review_repairs_before_freeze': ['explicit U_range k retained outside Source arithmetic subproof',
                                              'explicit AguaLArenaHandleBitOps import for word_constant_value'],
        'open': ['ordinary Rocq elaboration', 'actual coqdep and recursive kernel audit',
                 'complete arbitrary-index cp0W optional equation', 'complete ArenaD.grow0 table relations / distinct tpool interface',
                 'termination/fuel sufficiency', 'UTF8/query validity integration from original payload validity',
                 'persistent interning', 'whole promotion/reset', 'native correspondence', 'full port audit'],
        'preparation_script_sha256': sha(__file__), 'dependency_parser_sha256': sha(CLOUD/'rocq_dependencies.py'),
        'execution_authorization': False}
    report_path = CLOUD/'pool-copy0-facts-source-preparation-v1.json'
    write(report_path, report)
    files = [ROOT/'rocq'/(n+'.v') for n in EXPECTED] + [DEST/(n+'.v') for n in EXPECTED]
    files += [plan_path,pins_path,report_path,CLOUD/'POOL_COPY0_FACTS_SCOPE_V1.md',Path(__file__)]
    manifest_path = DEST/'manifest.json'
    write(manifest_path, {'schema':'pool_copy0_scratch_facts_source_freeze_v1','full_port_complete':False,
                         'proof_acceptance':False,'files':{str(p.relative_to(ROOT)):sha(p) for p in files}})
    print(json.dumps({'sources':EXPECTED,'plan':sha(plan_path),'pins':sha(pins_path),'report':sha(report_path),
                      'manifest':sha(manifest_path),'modules':589,'edges':report['plan']['import_edges']},indent=2))

if __name__ == '__main__':
    main()
