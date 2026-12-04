#!/usr/bin/env python3
"""Independent metadata and source-scope receipt; never executes proof tools."""
import sys
sys.dont_write_bytecode = True
import datetime
import hashlib
import importlib.util
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT/'verification/cloud'

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def read(path):
    return json.loads(Path(path).read_bytes())

def main():
    freeze = CLOUD/'evidence/name-physical-reflag-source-v1/manifest.json'
    require(sha(freeze) == 'c28140e0b52d7aa4bfbeac18a41599583fd7fa61f5b5e11e2e0c09be0c5d8a63', 'freeze changed')
    manifest = read(freeze)
    require(len(manifest['files']) == 6, 'unexpected freeze members')
    for name, digest in manifest['files'].items():
        require(sha(ROOT/name) == digest, 'frozen member changed: '+name)
    prep_path = CLOUD/'name-physical-reflag-source-preparation-v1.json'
    prep = read(prep_path)
    for name, digest in prep['preserved_freezes'].items():
        path = CLOUD/name
        require(sha(path) == digest, 'prior freeze changed')
        for member, wanted in read(path)['files'].items():
            require(sha(ROOT/member) == wanted, 'prior frozen member changed: '+member)
    for name, digest in prep['unchanged_observed_definition_pins'].items():
        require(sha(ROOT/name) == digest, 'existing observed definition changed: '+name)
    for name, digest in prep['upstream_pins'].items():
        require(sha(name) == digest, 'upstream file changed: '+name)
    deps_path = CLOUD/'rocq_dependencies.py'
    require(sha(deps_path) == 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c', 'dependency parser changed')
    spec = importlib.util.spec_from_file_location('pinned_reflag_source_parser', deps_path)
    deps = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(deps)
    statements = {}
    for name, expected in [('AguaLArenaStoreReflag',21),('AguaLArenaNameReflag',26)]:
        row = prep['sources'][name]
        path = ROOT/row['path']
        require(sha(path) == row['sha256'] == sha(ROOT/row['snapshot']), 'source/snapshot mismatch')
        text = path.read_text()
        lexical = deps.uncomment(text)
        require(not re.search(r'\b(?:Admitted|admit|Axioms?|Parameters?|Abort)\b',lexical), 'forbidden proof declaration')
        require(lexical.count('Proof.') == lexical.count('Qed.') == expected, 'proof delimiters differ')
        headers = re.findall(r'(?m)^((?:Theorem|Lemma)\s+(\w+)\b.*?)(?=\nProof\.)',text,re.S)
        actual = {n:{'text':h,'sha256':hashlib.sha256(h.encode()).hexdigest()} for h,n in headers}
        require(len(actual) == expected and actual == row['statements'], 'statement inventory differs')
        statements[name] = {n:r['sha256'] for n,r in actual.items()}
    pp = CLOUD/'name-physical-reflag-linux-dependencies-v1.json'
    sp = CLOUD/'name-physical-reflag-linux-source-pins-v1.json'
    plan = read(pp)
    prior = read(CLOUD/'name-string-promotion-bracket-linux-dependencies-v1.json')
    require(plan == deps.plan(plan['targets'],extra_roots=[Path('/workspace/.proof-native/linux-generated')]), 'regenerated complete map differs')
    require(plan['targets'] == ['AguaLArenaNameStringPromotionBracket','AguaLArenaNameStringPromotionPreparation','AguaLArenaStoreReflag','AguaLArenaNameReflag'], 'target list differs')
    require(plan['module_count'] == len(plan['modules']) == len(plan['order']) == len(set(plan['order'])) == 628, 'closure size/order differs')
    require(sum(len(r['imports']) for r in plan['modules'].values()) == 5776, 'edge count differs')
    require(read(sp) == {n:r['sha256'] for n,r in plan['modules'].items()}, 'incomplete source pins')
    require(all(plan['modules'][n] == row for n,row in prior['modules'].items()), 'prior626 source row changed')
    require(set(plan['modules'])-set(prior['modules']) == {'AguaLArenaStoreReflag','AguaLArenaNameReflag'}, 'unexpected extra modules')
    seen = set()
    for name in plan['order']:
        row = plan['modules'][name]
        path = (ROOT/row['path']).resolve(strict=True)
        require(path.is_relative_to(ROOT) or path.is_relative_to(Path('/workspace/.proof-native/linux-generated')), 'unexpected source root')
        require(sha(path) == row['sha256'] and deps.imports(path) == row['imports'], 'source/import mismatch: '+name)
        require(set(row['imports']) <= seen, 'incomplete or non-topological closure')
        seen.add(name)
    upstream_lines = [('/workspace/upstream-con-agua/ConAgua/Arena/ConsLibRel.lean',431,'theorem ConsR.setFlag'),
                      ('/workspace/upstream-con-agua/ConAgua/Arena/PromoteFlag.lean',36,'theorem ArenaR.flag'),
                      ('/workspace/upstream-con-agua/ConAgua/Arena/PromoteTwin.lean',32,'def setOn'),
                      ('/workspace/upstream-con-agua/ConAgua/Arena/PromoteTwin.lean',37,'def onA'),
                      ('/workspace/upstream-con-agua/ConAgua/Arena/PromoteTwin.lean',51,'theorem nder_off')]
    for path,line,text in upstream_lines:
        require(text in Path(path).read_text().splitlines()[line-1], 'upstream statement reference differs')
    for name,digest in manifest['files'].items():
        require(sha(ROOT/name) == digest, 'frozen member changed during review')
    for row in plan['modules'].values():
        require(sha(ROOT/row['path']) == row['sha256'], 'source changed during review')
    report = {
        'schema':'name_physical_reflag_independent_source_review_v1',
        'reviewer':'/root/toolchain','reviewed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'status':'source_and_metadata_review_passed_pending_ordinary_elaboration_and_actual_kernel',
        'source_review_pass':True,'review_script_sha256':sha(__file__),'freeze_sha256':sha(freeze),
        'source_sha256':{n:r['sha256'] for n,r in prep['sources'].items()},'proof_qed_pairs':{'AguaLArenaStoreReflag':21,'AguaLArenaNameReflag':26},
        'statement_headers_sha256':statements,
        'plan':{'sha256':sha(pp),'pins_sha256':sha(sp),'module_count':628,'local_import_edges':5776,
                'regenerated_complete_map_equal':True,'all_current_source_import_pins_and_topology_verified':True,
                'all_prior626_rows_identical':True,'only_additions':['AguaLArenaStoreReflag','AguaLArenaNameReflag']},
        'upstream_pins':prep['upstream_pins'],'existing_definition_pins_checked':prep['unchanged_observed_definition_pins'],
        'preserved_freezes_rechecked':prep['preserved_freezes'],
        'generic_relation_review':[
            'StoreRelation is unchanged: control room/generation bound, new mode equation, both full TierRelation values and both TierLayout values are reconstructed.',
            'SchemaWF gives countAddress>=2; the original full control-room premise therefore derives the actual CTL[1] store bound. The concrete public entry does not assume that bound.',
            'The exact write preserves CTL length and generation cell62. Only the two actual count addresses at tier words0/1 are framed using SchemaWF reserved-cell inequalities; no false all-word count frame is asserted.',
            'Record and slot array numbers are distinct from the control array. The exact array frames preserve fields, slot counts/offsets/addresses, generation-decoded values, keys and probe reachability.',
            'Generic record/hash/key frame premises are explicit constructor-local transport requirements. They are discharged for all three complete name stores in name_stores_reflag, not supplied as a final StoreRelation premise.'
        ],
        'concrete_name_review':[
            'Anonymous record facts are trivial; string records preserve all four fields, concrete pool bytes and fingerprint; numeric records preserve both fields and their computed pair hash. Key predicates follow the unchanged hashes.',
            'name_stores_join derives full NameObserved from the three reconstructed complete stores; both persistent and scratch tables are retained, while only nameScratchOpen changes.',
            'Pool arrays, CTL[0] top and the separate PT0[0] saved top are unchanged. Therefore PoolOK, full PoolSlKeep, words/bytes, live queries and both-tier NameStringSlices are preserved independently of CTL[1].',
            'nReflag keeps both typed tables, matches the reflagged graph, round-trips the original mode, and preserves persistent-derived reads only. It does not clear scratch rows or claim full typed well-formedness.'
        ],
        'scope_limits':[
            'Restricted to three complete name stores and flag-independent pool/query/slice observations; not the full upstream ArenaR/ArenaD with all nested stores and memos.',
            'No NWF, NPromotionWF, CoreModeOK or full off-mode invariant is assumed or concluded for retained scratch rows.',
            'The typed internPersistent equation, actual interner composition, recursive promotion and epoch-aware scratch reset remain separate obligations.',
            'No proof tool ran. Source clearance does not certify ordinary Rocq elaboration, opaque reduction/rewrite inference, kernel assumptions or actual acceptance.'
        ],
        'proof_sources_modified':False,'proof_tools_executed':False,'proof_lock_acquired':False,
        'execution_authorization':False,'ready':False,'proof_acceptance':False,'full_port_complete':False
    }
    dest = CLOUD/'name-physical-reflag-independent-source-review-v1.json'
    with dest.open('x') as stream:
        json.dump(report,stream,indent=2,sort_keys=True)
        stream.write('\n')
    print(json.dumps({'report':str(dest.relative_to(ROOT)),'sha256':sha(dest),'source_review_pass':True}))

if __name__ == '__main__':
    main()
