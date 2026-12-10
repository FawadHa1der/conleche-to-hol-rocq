"""Exclusive source-only freeze of the full physical NameStores independent review."""
from pathlib import Path
import hashlib
import json
import re
import stat

R=Path('/workspace/conleche-to-hol-rocq'); C='verification/cloud/'
D=C+'evidence/name-promotion-f9-scratch-reset-name-stores-independent-v1/'
A=C+'evidence/name-promotion-f9-scratch-reset-name-stores-source-v1/'
PINS={}
def read(path,sha=None,size=None):
    assert path.startswith(('rocq/',C)) and str(Path(path))==path and '..' not in Path(path).parts
    assert Path(path).name!='.env' and Path(path).suffix!='.env'
    p=R/path; assert p.resolve()==p
    identity=lambda s:(s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
    s=p.lstat(); assert stat.S_ISREG(s.st_mode) and s.st_nlink==1
    raw=p.read_bytes(); assert identity(p.lstat())==identity(s)
    row={'path':path,'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
    if sha is not None: assert row['sha256']==sha,path
    if size is not None: assert len(raw)==size,path
    if path in PINS: assert PINS[path]==row
    PINS[path]=row; return raw
def doc(path,sha=None): return json.loads(read(path,sha))
def write(path,data):
    with (R/path).open('x') as f: json.dump(data,f,indent=2,sort_keys=True,allow_nan=False); f.write('\n')
    read(path); return PINS[path]

for name in ['retained-input-pins-v1.json','fixture-input-pins-v1.json']:
    for row in doc(D+name)['files']: read(row['path'],row['sha256'],row['bytes'])
own='''review_source.py source-check-results-v1.json source-anchors-v1.json retained-input-pins-v1.json exact-source-check-collection-v1.json test_finite_tables.py finite-table-results-v1.json scope-counterexamples-v1.json fixture-input-pins-v1.json exact-finite-test-collection-v1.json freeze_review.py'''.split()
for name in own: read(D+name)
base_path=C+'name-promotion-f9-scratch-reset-name-stores-source-v1.json'
base=doc(base_path,'17e4d4c48d3738f059a39958b1170c7b51c4b20712381e21df3a639fc26b8764')
for path,sha in [(A+'manifest.json','9251e130388519f5bd46ab864e2f7e57fd6a879f4524e31b465fc941872cdca2'),
                 (A+'freeze.json','136117dd99d4187595c569ff78f1a2508fb15c80dde636425d42b6a2d48bfa19'),
                 (C+'evidence/name-promotion-f9-scratch-reset-name-stores-source-terminal-v1.json','9e67a2fce38330a9dcd9b1814e2f2eaa1e77bb4e30b98e26fd642b016706a09d')]: read(path,sha)
checks=doc(D+'source-check-results-v1.json'); results=doc(D+'finite-table-results-v1.json')
assert checks['new_uncompiled_proof_scripts']==23 and checks['provisional_modules']==616 and checks['provisional_edges']==5654
assert checks['all_fifteen_prior_modules_unchanged'] is True
assert (results['checks'],results['positive'],results['refusal'],results['counterexample'])==(430,207,220,3)
assert results['reproduced_prior_cases']==804 and results['reproduced_new_author_cases']==160
assert results['author_results_exactly_equal'] is True and results['denied_operations']==[]
for name in ['exact-source-check-collection-v1.json','exact-finite-test-collection-v1.json']:
    assert doc(D+name)['result']['exit_code']==0

# Each source anchor includes its pinned owner and exact raw declaration span.
owner_names={
 'AguaLArenaRelation':['TierLayout','SlotsOK','TierRelation','StoreRelation','tier_relation_empty'],
 'AguaLArenaNameStores':['NameStores'],
 'AguaLArenaNamePhysical':['NameStringRecord','NameNumberRecord','NameTierObserved','NameObserved'],
 'AguaLArenaNameStringRecord':['NameStringConsRecord'],
 'AguaLArenaNameStringRelation':['nameStringStoredHash','NameStringTier','NameStringStore'],
 'AguaLArenaNameNumberRelation':['nameNumberHash','NameNumberTier','NameNumberStore'],
 'AguaLArenaNullaryFind':['nullaryHash','NullaryTier'],
 'AguaLArenaTypedNameLevelStore':['nTablesEmpty','nDropScratch'],
 'AguaLArenaTypedNameProjection':['nameTableWords','nameNumWords','nTablesWords','nStoreGraph','n_store_graph_drop'],
 'AguaLArenaScratchResetCode':['scratchVacB','scratchCounts','exactScratchReset'],
 'AguaLArenaScratchResetMemory':['scratchPreMemory','scratchMemoryA','scratchTopMemory','scratchResetMemory'],
 'AguaLArenaScratchResetInvoke':['scratch_reset_success'],
 'AguaLArenaScratchResetFrame':['scratch_reset_frame'],
 'AguaLArenaScratchResetNameFrame':['scratch_reset_name_record_array','scratch_reset_persistent_name_count','scratch_reset_persistent_name_slots'],
 'AguaLArenaScratchResetLogicalSlots':['name_reset_logical_slots_empty','name_reset_scratch_layout']}
anchors=[]
for module,names in owner_names.items():
    path='rocq/'+module+'.v'; raw=read(path); text=raw.decode(); lines=raw.splitlines(keepends=True)
    decls=list(re.finditer(r'(?m)^(?:Definition|Fixpoint|Record|Theorem|Lemma)\s+(\w+)',text))
    for name in names:
        found=[(i,m) for i,m in enumerate(decls) if m[1]==name]; assert len(found)==1,(module,name)
        i,m=found[0]; end=decls[i+1].start() if i+1<len(decls) else len(text)
        lo,hi=text[:m.start()].count('\n')+1,text[:end].count('\n')
        anchors.append({'path':path,'declaration':name,'first_line':lo,'last_line':hi,'owner':PINS[path],
                        'span_sha256':hashlib.sha256(b''.join(lines[lo-1:hi])).hexdigest()})
owner_ref=write(D+'owner-anchors-v1.json',{'schema':'f9_name_stores_independent_owner_anchors_v1',
    'anchors':anchors,'source_only':True,'proof_acceptance':False,'full_port_complete':False})
narrative_path=C+'NAME_PROMOTION_F9_SCRATCH_RESET_NAME_STORES_INDEPENDENT_SOURCE_REVIEW_V1.md'
read(narrative_path)
report_path=C+'name-promotion-f9-scratch-reset-name-stores-independent-source-review-v1.json'
report={'schema':'name_promotion_f9_scratch_reset_name_stores_independent_source_review_v1',
 'source_only':True,'source_review_passed':True,'blocking_source_findings':[],
 'candidate':PINS[base_path],'author_manifest':PINS[A+'manifest.json'],'author_freeze':PINS[A+'freeze.json'],
 'new_targets':[PINS[p] for p in sorted(base['source_files'])],
 'new_declaration_anchors':PINS[D+'source-anchors-v1.json'],'existing_owner_anchors':owner_ref,
 'narrative':PINS[narrative_path],'source_checks':checks,'independent_results':PINS[D+'finite-table-results-v1.json'],
 'scope_counterexamples':PINS[D+'scope-counterexamples-v1.json'],
 'author_prior_corrected_cases_reproduced':804,'author_new_cases_reproduced':160,
 'independent_pure_groups':430,'positive_groups':207,'refusal_groups':220,'additional_scope_counterexamples':3,
 'no_prohibited_fixture_operations_observed':True,'failed_reviewer_attempts':0,'failed_author_seal_attempts':0,
 'all_fifteen_prior_frozen_modules_unchanged':True,'initial_drafts_preserved':3,
 'full_existing_NameStores_after_nDropScratch_source_statement_reviewed':True,
 'complete_persistent_TierRelation_records_hashes_maps_slots_and_layout_reviewed':True,
 'empty_scratch_TierRelation_and_three_counts_flag_epoch_source_composition_reviewed':True,
 'literal_lookup_and_actual_mathematical_finite_fuel_success_premise_preserved':True,
 'CTL62_access_derived_from_success_not_initial_NameStores':True,
 'optional_PoolOK_NameStringSlices_bundle_source_statement_reviewed':True,
 'physical_NameStores_kernel_accepted':False,
 'new_initial_invariant_or_postcondition_callback':False,'NameStores_definition_weakened':False,
 'other_sixteen_layouts_or_capacity_assumptions_added':False,'numeric_Nat_word_injectivity_claimed':False,
 'derived_column_NWF_or_UTF8_validity_inferred_from_physical_relation':False,
 'full_twelve_clause_NWF_or_persistent_denotation_or_F8_correspondence_complete':False,
 'generated_lookup_bridge_complete':False,'actual_success_totality_or_fuel_sufficiency_claimed':False,
 'compiler_kernel_or_actual_interpreter_execution':False,'source_closure_is_authoritative_coqdep':False,
 'original_artifact_provider_environment_process_resource_archive_lock_or_Git_access':False,
 'root_source_acceptance':False,'execution_authorization':False,'proof_acceptance':False,
 'runtime_acceptance':False,'resource_acceptance':False,'full_port_complete':False,
 'limits':['All 23 proof scripts remain uncompiled; lexical source checks are not Rocq parsing or elaboration.',
           'The exact successful invocation premise is a mathematical condition, not an actual execution receipt.',
           'Finite table and checked-memory models are bounded Python transcriptions, not kernel proofs.',
           'The author finite validator is only used with its generated complete headers; short-CTL witnesses use an independent total-read model.',
           'Derived columns and shadowed entries are preserved, but the physical relation does not establish NWF or canonical denotation.',
           'Recursive kernel audit, complete NWF/denotation, F8 composition and generated lookup remain open.']}
report_ref=write(report_path,report)
for path,row in list(PINS.items()): read(path,row['sha256'],row['bytes'])
members=[PINS[p] for p in sorted(PINS)]
manifest_ref=write(D+'manifest.json',{'schema':'f9_name_stores_independent_source_manifest_v1','files':members,
    'file_count':len(members),'file_bytes':sum(r['bytes'] for r in members),'source_only':True,'proof_acceptance':False,'full_port_complete':False})
freeze_ref=write(D+'freeze.json',{'schema':'f9_name_stores_independent_source_freeze_v1','report':report_ref,
    'manifest':manifest_ref,'frozen_members':len(members),'source_review_passed':True,'source_only':True,
    'terminal_collection_is_separate':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'report':report_ref,'manifest':manifest_ref,'freeze':freeze_ref,'frozen_members':len(members),
    'source_only':True,'full_port_complete':False},sort_keys=True))
