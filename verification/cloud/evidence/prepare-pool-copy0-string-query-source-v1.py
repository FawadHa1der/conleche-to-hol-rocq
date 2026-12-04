#!/usr/bin/env python3
"""Freeze the source-only copy/query integration, without proof tools."""
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
DEST = CLOUD / 'evidence/pool-copy0-string-query-source-v1'
SOURCE = ROOT / 'rocq/AguaLArenaPoolCopy0StringQuery.v'
SOURCE_SHA = '414969e1f3ad75be802fa4832d29cdc9c4ac481931479dc0e6a9e586688d4a99'

def require(value, message):
    if not value:
        raise RuntimeError(message)

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def read(path):
    return json.loads(Path(path).read_bytes())

def write(path, value):
    with Path(path).open('x') as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write('\n')

def main():
    require(sha(SOURCE) == SOURCE_SHA, 'new candidate changed')
    deps_path = CLOUD / 'rocq_dependencies.py'
    require(sha(deps_path) == 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c', 'dependency parser changed')
    old_plan_path = CLOUD / 'pool-copy0-facts-linux-dependencies-v1.json'
    require(sha(old_plan_path) == '4da4b33af509ff2837ee84db2be22ce08ea1b8c2886b88be35b8a838a7996906', 'frozen589 plan changed')
    old_manifest_path = CLOUD / 'evidence/pool-copy0-facts-source-v1/manifest.json'
    require(sha(old_manifest_path) == '3370643e5424b31d9a80064d5119316796d38d9abe7f333a66c607a4eed4f5ac', 'frozen589 manifest changed')
    for name, digest in read(old_manifest_path)['files'].items():
        require(sha(ROOT / name) == digest, 'frozen589 source/control changed: ' + name)
    proposal_path = CLOUD / 'pool-copy0-string-query-target-proposal-v1.json'
    require(sha(proposal_path) == '707c9e4d23d19ca9379a6dd0732dbb869ec4c226bbb5e2b54197eb905a90f419', 'proposal changed')
    proposal = read(proposal_path)
    for name, digest in proposal['source_sha256'].items():
        require(sha(ROOT / name) == digest, 'original integration input changed: ' + name)
    spec = importlib.util.spec_from_file_location('pinned_source_dependencies', deps_path)
    deps = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(deps)
    text = SOURCE.read_text()
    lexical = deps.uncomment(text)
    require(lexical.count('Proof.') == lexical.count('Qed.') == 2, 'wrong proof count')
    require(not re.search(r'\b(?:Admitted|admit|Axioms?|Parameters?)\b', lexical), 'unsafe declaration')
    statements = {m[1]:hashlib.sha256(m[0].removesuffix('\nProof.').encode()).hexdigest()
                  for m in re.finditer(r'\b(?:Theorem|Lemma)\s+(\w+)\b.*?\nProof\.', text, re.S)}
    require(len(statements) == 2, 'wrong statement count')
    plan = deps.plan(['AguaLArenaPoolCopy0StringQuery'], extra_roots=[Path('/workspace/.proof-native/linux-generated')])
    require(plan['module_count'] == len(plan['modules']) == len(plan['order']) == 623, 'wrong closure size')
    require(set(plan['modules']) == set(plan['order']), 'incomplete or duplicate order')
    seen = set()
    for name in plan['order']:
        row = plan['modules'][name]
        path = (ROOT / row['path']).resolve(strict=True)
        require(path.is_relative_to(ROOT) or path.is_relative_to(Path('/workspace/.proof-native/linux-generated')), 'unpermitted source root')
        require(sha(path) == row['sha256'], 'source changed: ' + name)
        require(deps.imports(path) == row['imports'], 'imports changed: ' + name)
        require(set(row['imports']) <= seen, 'non-topological or missing dependency: ' + name)
        seen.add(name)
    old_plan = read(old_plan_path)
    require(all(plan['modules'][n] == row for n,row in old_plan['modules'].items()), 'old589 mapping changed')
    pins = {n:row['sha256'] for n,row in plan['modules'].items()}
    DEST.mkdir(exist_ok=False)
    with (DEST/SOURCE.name).open('xb') as stream:
        stream.write(SOURCE.read_bytes())
    plan_path = CLOUD / 'pool-copy0-string-query-linux-dependencies-v1.json'
    pins_path = CLOUD / 'pool-copy0-string-query-linux-source-pins-v1.json'
    write(plan_path, plan)
    write(pins_path, pins)
    report = {
        'schema':'pool_copy0_string_query_source_preparation_v1',
        'status':'frozen_source_candidate_pending_independent_review_and_ordinary_elaboration',
        'source':{'path':str(SOURCE.relative_to(ROOT)),'sha256':SOURCE_SHA},
        'statement_sha256':statements,'proposed_proofs':2,
        'plan':{'path':str(plan_path.relative_to(ROOT)),'sha256':sha(plan_path),'modules':623,
                'import_edges':sum(len(row['imports']) for row in plan['modules'].values()),
                'all_current_source_hashes_and_imports_match':True,'all_old589_source_rows_unchanged':True,
                'additional_modules':sorted(set(plan['modules'])-set(old_plan['modules']))},
        'pins':{'path':str(pins_path.relative_to(ROOT)),'sha256':sha(pins_path),'count':623},
        'original589_plan_sha256':sha(old_plan_path),'original589_manifest_sha256':sha(old_manifest_path),
        'proposal_sha256':sha(proposal_path),'dependency_parser_sha256':sha(deps_path),'preparation_script_sha256':sha(__file__),
        'upstream_commit':proposal['upstream_commit'],'upstream_mapping':proposal['upstream_mapping'],
        'source_inputs_sha256':proposal['source_sha256'],
        'public_premises':['exact Fn1314/Fn1312 program lookups','actual successful invoke pool_copy0','original PoolOK','original StringQuery including live slice, original UTF-8 validity and exact words','source offset>=2^40','name-context corollary only: original NameStores and NameStringSlices'],
        'scratch_bound':'Derived from original live slice U(offset)+U(length)<=U(poolTop), source-high, and U(length)>=0; no extra public scratch bound.',
        'derived':['restored caller locals','returned saved persistent offset and its low-tier bound','copied StringQuery with identical original valid payload','complete ScratchCopy0Result including PoolGrow0, PoolSlKeep and PoolOK','same physical name graph and name slices','every old StringQuery at its original offset/length'],
        'not_assumed':['final query','final payload or validity','final NameStores/NameStringSlices','Grow0','SlKeep','allocator/copy endpoint'],
        'open':['ordinary Rocq elaboration','actual coqdep and recursive kernel audit','actual pi_nstr control flow and flag bracket','persistent interning with transient invariant','complete upstream ArenaD','recursive promotion/memos/reset','termination/fuel sufficiency','native correspondence and full-port audit'],
        'compiler_executed':False,'coqdep_executed':False,'kernel_executed':False,'proof_lock_acquired':False,
        'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,'ready':False,
    }
    report_path = CLOUD/'pool-copy0-string-query-source-preparation-v1.json'
    write(report_path, report)
    files = [SOURCE,DEST/SOURCE.name,plan_path,pins_path,report_path,proposal_path,
             CLOUD/'POOL_COPY0_STRING_QUERY_SCOPE_V1.md',Path(__file__)]
    manifest = {'schema':'pool_copy0_string_query_source_freeze_v1','files':{str(p.relative_to(ROOT)):sha(p) for p in files},
                'compiler_executed':False,'proof_acceptance':False,'full_port_complete':False}
    write(DEST/'manifest.json',manifest)
    print(json.dumps({'source_sha256':SOURCE_SHA,'plan_sha256':sha(plan_path),'pins_sha256':sha(pins_path),
                     'report_sha256':sha(report_path),'manifest_sha256':sha(DEST/'manifest.json'),'modules':623,'import_edges':report['plan']['import_edges']},indent=2))

if __name__ == '__main__':
    main()
