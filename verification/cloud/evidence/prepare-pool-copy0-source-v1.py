#!/usr/bin/env python3
"""Freeze whole-call source composition and complete combined pins only."""
import hashlib
import importlib.util
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
DEST = CLOUD / 'evidence/pool-copy0-source-v1'

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def require(value, message):
    if not value:
        raise ValueError(message)

def read(path):
    return json.loads(Path(path).read_text())

def write(path, data):
    with Path(path).open('x') as f:
        json.dump(data, f, indent=2, sort_keys=True)
        f.write('\n')

def main():
    source = ROOT / 'rocq/AguaLArenaPoolCopy0.v'
    require(sha(source) == '630aa38711dbace9bb222db304a7290e04a48f44023152c546145787c5c2ace3', 'wrapper changed')
    old = [CLOUD / 'evidence/pool-alloc0-source-v1/freeze.json',
           CLOUD / 'evidence/pool-copy0-loop-source-v1/manifest.json']
    for manifest in old:
        for path, digest in read(manifest)['files'].items():
            require(sha(ROOT / path) == digest, f'old frozen file changed: {path}')
    spec = importlib.util.spec_from_file_location('source_dependencies', CLOUD / 'rocq_dependencies.py')
    deps = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(deps)
    plan_path = CLOUD / 'pool-copy0-linux-dependencies-v1.json'
    plan = read(plan_path)
    pins = {n: r['sha256'] for n,r in plan['modules'].items()}
    require(len(pins) == 587 and plan['targets'] == ['AguaLArenaPoolCopy0'], 'unexpected combined closure')
    seen = set()
    for n in plan['order']:
        row = plan['modules'][n]
        require(sha(ROOT / row['path']) == pins[n], f'source changed {n}')
        require(deps.imports(ROOT / row['path']) == row['imports'], f'imports changed {n}')
        require(set(row['imports']) <= seen, f'missing/non-topological import {n}')
        seen.add(n)
    for old_plan in ['pool-alloc0-linux-dependencies-v1.json', 'pool-copy0-loop-linux-dependencies-v1.json']:
        for n,row in read(CLOUD / old_plan)['modules'].items():
            require(plan['modules'][n] == row, f'individual plan mapping changed {n}')
    lexical = deps.uncomment(source.read_text())
    require(lexical.count('Proof.') == lexical.count('Qed.') == 2, 'unexpected proof structure')
    require(not re.search(r'\b(?:Admitted|admit|Axioms?|Parameters?)\b', lexical), 'unsafe declaration')
    checkpoint = read(ROOT / 'verification/x64/checker-typed-name-string-projection-checkpoint.json')
    historical = {n: r['source_sha256'] for n,r in {**checkpoint['dependencies'], **checkpoint['targets']}.items()}
    pending = sorted(n for n in pins if historical.get(n) != pins[n])
    require(pending == ['AguaLArenaPoolAlloc0', 'AguaLArenaPoolCopy0', 'AguaLArenaPoolCopy0Loop', 'AguaLArenaPoolGrow0'], 'historical source mismatch')
    DEST.mkdir(exist_ok=False)
    with (DEST / source.name).open('xb') as f:
        f.write(source.read_bytes())
    pins_path = CLOUD / 'pool-copy0-linux-source-pins-v1.json'
    write(pins_path, pins)
    statements = {m[1]: hashlib.sha256(m[0].removesuffix('\nProof.').encode()).hexdigest()
                  for m in re.finditer(r'\b(?:Theorem|Lemma)\s+(\w+)\b.*?\nProof\.', source.read_text(), re.S)}
    upstream = Path('/workspace/upstream-con-agua/ConAgua/Arena/PromoteCopy.lean')
    require(sha(upstream) == '8665cc4006bba52fb910ef619538b1661c3070dcd55fa5a78b15847b0c5fe0ac', 'upstream changed')
    report = {
        'schema': 'pool_copy0_whole_call_source_preparation_v1',
        'status': 'frozen_candidate_pending_independent_review_and_ordinary_elaboration',
        'proof_acceptance': False, 'full_port_complete': False, 'ready': False,
        'compiler_executed': False, 'coqdep_executed': False, 'kernel_executed': False, 'proof_lock_acquired': False,
        'source': {'path': str(source.relative_to(ROOT)), 'sha256': sha(source)},
        'snapshot': str((DEST / source.name).relative_to(ROOT)),
        'upstream': {'path': str(upstream), 'sha256': sha(upstream),
                     'commit': '25e131275d8e9df910c725eb770326f10a25a04e',
                     'mapping': "poolCopy0_spec' at line128 (whole successful invocation, every fuel)"},
        'plan': {'path': str(plan_path.relative_to(ROOT)), 'sha256': sha(plan_path), 'modules': len(pins),
                 'import_edges': sum(len(r['imports']) for r in plan['modules'].values()),
                 'historical_source_matches': len(pins)-len(pending), 'pending': pending,
                 'current_source_hashes_imports_and_individual_plan_rows_match': True},
        'pins': {'path': str(pins_path.relative_to(ROOT)), 'sha256': sha(pins_path), 'count': len(pins)},
        'statement_sha256': statements,
        'preserved_manifests': {str(p.relative_to(ROOT)): sha(p) for p in old},
        'premises': ['exact Fn1314 pool_copy0 lookup', 'exact Fn1312 pool_alloc0 lookup', 'actual successful whole invoke at arbitrary fuel'],
        'conclusions': ['caller locals restored', 'actual allocator guard/read/store facts', 'returned alloc0Q(initial)',
                        'entire final cp0W(alloc0Mem(initial,length),alloc0Q(initial),offset,length,0) heap'],
        'not_assumed': ['PoolOK', 'final heap', 'successful callee contract', 'store bound', 'loop/model endpoint', 'nonoverlap'],
        'open': ['independent source review', 'ordinary elaboration', 'actual coqdep', 'fresh recursive kernel audit',
                 'whole program lookup discharge', 'copied original payload/UTF8/query validity', 'termination/fuel sufficiency',
                 'persistent interning', 'promotion/reset', 'native correspondence'],
        'planned_execution': 'A coordinator-reviewed fresh partial583 extension may share this combined closure. No execution argv or proof slot authorized here.',
        'preparation_script_sha256': sha(__file__), 'dependency_parser_sha256': sha(CLOUD / 'rocq_dependencies.py')}
    report_path = CLOUD / 'pool-copy0-source-preparation-v1.json'
    write(report_path, report)
    files = [source, DEST/source.name, plan_path, pins_path, report_path, CLOUD/'POOL_COPY0_SCOPE_V1.md', Path(__file__)]
    manifest_path = DEST / 'manifest.json'
    write(manifest_path, {'schema': 'pool_copy0_source_freeze_v1', 'proof_acceptance': False,
                         'full_port_complete': False, 'files': {str(p.relative_to(ROOT)): sha(p) for p in files}})
    print(json.dumps({'source': sha(source), 'plan': sha(plan_path), 'pins': sha(pins_path), 'report': sha(report_path),
                      'manifest': sha(manifest_path), 'modules': len(pins), 'edges': report['plan']['import_edges']}, indent=2))

if __name__ == '__main__':
    main()
