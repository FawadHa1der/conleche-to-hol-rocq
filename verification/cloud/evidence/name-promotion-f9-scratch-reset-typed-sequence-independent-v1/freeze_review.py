"""Freeze the exact independent typed/sequence source review and all attempt history."""
from pathlib import Path
import hashlib
import json
import re
import stat

R=Path('/workspace/conleche-to-hol-rocq');C='verification/cloud/'
D=C+'evidence/name-promotion-f9-scratch-reset-typed-sequence-independent-v1/'
A=C+'evidence/name-promotion-f9-scratch-reset-typed-sequence-source-v1/'
PINS={}
def read(path,sha=None,size=None):
    assert (path.startswith(('rocq/',C)) or path=='verification/check_rocq_tokens.py') and str(Path(path))==path and '..' not in Path(path).parts
    assert Path(path).name!='.env' and Path(path).suffix!='.env'
    p=R/path;assert p.resolve()==p
    identity=lambda s:(s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
    s=p.lstat();assert stat.S_ISREG(s.st_mode) and s.st_nlink==1
    raw=p.read_bytes();assert identity(p.lstat())==identity(s)
    row={'path':path,'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
    if sha is not None:assert row['sha256']==sha,path
    if size is not None:assert len(raw)==size,path
    if path in PINS:assert PINS[path]==row
    PINS[path]=row;return raw
def doc(path,sha=None):return json.loads(read(path,sha))
def write(path,data):
    with(R/path).open('x')as f:json.dump(data,f,indent=2,sort_keys=True,allow_nan=False);f.write('\n')
    read(path);return PINS[path]

for name in ['retained-input-pins-v1.json','fixture-input-pins-v1.json']:
    for row in doc(D+name)['files']:read(row['path'],row['sha256'],row['bytes'])
own='''review_source.py review_source_v2.py review_source_v3.py exact-source-census-failure-v1.json exact-source-census-failure-v2.json exact-source-check-collection-v3.json source-check-results-v1.json source-anchors-v1.json retained-input-pins-v1.json test_semantic_fragments.py test_semantic_fragments_v2.py exact-fixture-failure-v1.json exact-semantic-test-collection-v2.json semantic-fragment-results-v1.json scope-witnesses-v1.json fixture-input-pins-v1.json freeze_review.py'''.split()
for name in own:read(D+name)
base_path=C+'name-promotion-f9-scratch-reset-typed-sequence-source-v1.json'
base=doc(base_path,'4ffacef512a0d001e43ad381badf57ee7d346e4533eee79b777f280ec3fcce35')
for path,sha in [(A+'manifest.json','97e68ddaf487a923df7f941b9852b1697e97d165bb0c35a9b8a6ed4a03954469'),
                 (A+'freeze.json','0ac9f1a131d7c74ac44c64d2be7b48735ddbcb9b666c88ef34c8d16cb7de2261'),
                 (C+'evidence/name-promotion-f9-scratch-reset-typed-sequence-source-terminal-v1.json','a025c64560be7a27064f3212a87951781555ab0a2cbca2ef3ebda4defba3bb87')]:read(path,sha)
checks=doc(D+'source-check-results-v1.json');results=doc(D+'semantic-fragment-results-v1.json')
assert (checks['new_uncompiled_proof_scripts'],checks['provisional_modules'],checks['provisional_edges'])==(2,899,9082)
assert checks['all_eighteen_prior_modules_unchanged'] is True
assert (results['checks'],results['positive'],results['refusal'],results['counterexample'])==(834,820,7,7)
assert results['author_cases_exactly_reproduced']==[174,135,495,160,104] and results['prohibited_operations']==[]
for name in ['exact-source-check-collection-v3.json','exact-semantic-test-collection-v2.json']:
    assert doc(D+name)['result']['exit_code']==0
for name in ['exact-source-census-failure-v1.json','exact-source-census-failure-v2.json','exact-fixture-failure-v1.json']:
    assert doc(D+name)['result']['exit_code']==1
# Independent fixture successor has exactly one extra unrelated source-model row.
old=read(D+'test_semantic_fragments.py');new=read(D+'test_semantic_fragments_v2.py')
needle=b'    return st,h\nCASES=[]'
assert old.count(needle)==1
assert old.replace(needle,b'    append(st,False,2,(root,MOD-19))  # Unrelated live row is counted but not promoted.\n    return st,h\nCASES=[]')==new
# The only draft theorem change introduces the quantified handle explicitly.
old=read(A+'initial-drafts/AguaLArenaScratchResetTyped.v');new=read('rocq/AguaLArenaScratchResetTyped.v')
draft_changes=[]
import difflib
draft_changes=list(difflib.unified_diff(old.decode().splitlines(),new.decode().splitlines(),fromfile='initial reset draft',tofile='frozen reset source'))
assert read(A+'initial-drafts/AguaLArenaNamePromotionReset.v')==read('rocq/AguaLArenaNamePromotionReset.v')
write(D+'source-draft-delta-v1.json',{'reset_draft_diff':draft_changes,'sequence_draft_identical':True,'source_only':True,'full_port_complete':False})

owners={
 'AguaLArenaTypedNamePromotionWF':['NPromotionWFAt','n_promotion_of_full','n_promotion_reset_full','n_promotion_drop_full','n_promotion_drop_denotation'],
 'AguaLArenaTypedNameWF':['NWFAt'],
 'AguaLArenaTypedNameRank':['n_view_reset','n_reset_rank','n_denote_aux_reset_persistent','n_denote_reset_persistent','n_denote_drop_persistent'],
 'AguaLArenaTypedNameLevelStore':['nStoreView','nDropScratch'],
 'AguaLArenaTypedNameProjection':['NStoreNumbersFit','n_store_numbers_fit_drop'],
 'AguaLArenaTypedNameStringBytes':['NStoreStringsValid','n_drop_strings_valid'],
 'AguaLArenaTypedNameDenotation':['nDenoteAux','nDenote','n_denote_memory','n_denote_aux_memory_word'],
 'AguaLArenaTypedNamePromotionExtension':['NPromotionExtension'],
 'AguaLArenaTypedNamePromotionSuccess':['NPromotionPost'],
 'AguaLArenaNamePromotionActualContext':['PNContext','PNCode'],
 'AguaLArenaNamePromotionActualPost':['PNActualPost'],
 'AguaLArenaNamePromotionActualCorollaries':['promote_n_actual_denotes'],
 'AguaLArenaScratchResetNameStores':['scratch_reset_success_nDropScratch_pool']}
anchors=[]
for module,names in owners.items():
    path='rocq/'+module+'.v';raw=read(path);text=raw.decode();lines=raw.splitlines(keepends=True)
    ds=list(re.finditer(r'(?m)^(?:Definition|Fixpoint|Record|Theorem|Lemma)\s+(\w+)',text))
    for name in names:
        found=[(i,m)for i,m in enumerate(ds)if m[1]==name];assert len(found)==1,(module,name)
        i,m=found[0];end=ds[i+1].start()if i+1<len(ds)else len(text)
        lo,hi=text[:m.start()].count('\n')+1,text[:end].count('\n')
        anchors.append({'path':path,'declaration':name,'first_line':lo,'last_line':hi,'owner':PINS[path],
                        'span_sha256':hashlib.sha256(b''.join(lines[lo-1:hi])).hexdigest()})
owner_ref=write(D+'owner-anchors-v1.json',{'schema':'f9_typed_sequence_independent_owner_anchors_v1',
    'anchors':anchors,'source_only':True,'proof_acceptance':False,'full_port_complete':False})
narrative_path=C+'NAME_PROMOTION_F9_SCRATCH_RESET_TYPED_SEQUENCE_INDEPENDENT_SOURCE_REVIEW_V1.md';read(narrative_path)
report_path=C+'name-promotion-f9-scratch-reset-typed-sequence-independent-source-review-v1.json'
report={'schema':'name_promotion_f9_scratch_reset_typed_sequence_independent_source_review_v1',
 'source_only':True,'source_review_passed':True,'blocking_source_findings':[],
 'candidate':PINS[base_path],'author_manifest':PINS[A+'manifest.json'],'author_freeze':PINS[A+'freeze.json'],
 'new_targets':[PINS[p]for p in sorted(base['source_files'])],
 'narrative':PINS[narrative_path],'source_checks':checks,'target_anchors':PINS[D+'source-anchors-v1.json'],'owner_anchors':owner_ref,
 'independent_results':PINS[D+'semantic-fragment-results-v1.json'],'scope_witnesses':PINS[D+'scope-witnesses-v1.json'],
 'corrected_physical_author_cases_reproduced':964,'new_author_semantic_groups_reproduced':104,
 'independent_groups':834,'positive_groups':820,'refusal_groups':7,'scope_witness_groups':7,
 'author_source_lookup_failure_preserved':1,'author_checker_failure_preserved':1,'reviewer_failed_attempts_preserved':3,
 'all_eighteen_prior_F9_sources_unchanged':True,'all_author_bytes_unchanged':True,'two_initial_drafts_preserved':True,
 'full_twelve_clause_drop_source_composition_reviewed':True,'transient_eleven_clause_invariant_required_explicitly':True,
 'physical_and_numeric_and_string_and_pool_premises_preserved':True,'per_state_canonical_fuel_retained':True,
 'reset_optional_denotation_covers_all_persistent_typed_handles':True,
 'promotion_reset_sequence_old_handles_require_initial_NLive_and_persistence':True,
 'PNActualPost_derived_from_actual_success_theorem_as_output':True,
 'historical_PNActualPost_ends_at_middle':True,'final_PNContext_memo_or_scratch_PoolSlKeep_preserved_claim':False,
 'separate_promotion_and_reset_invocation_fuels_retained':True,'source_word_f_identified_with_invocation_or_denotation_fuel':False,
 'new_initial_invariant_or_postcondition_callback':False,'numeric_Nat_word_injectivity_claim':False,
 'raw_word_bound_removed_or_arbitrary_raw_word_readback_claimed':False,
 'full_NWF_physical_NameStores_or_actual_calls_modeled_by_fragments':False,
 'generated_closure_uses_only_four_exact_F7_source_snapshots':True,'current_generated_lookup_or_extractor_authenticated':False,
 'full_typed_or_sequence_correspondence_kernel_accepted':False,
 'compiler_kernel_or_actual_interpreter_execution':False,'source_closure_is_authoritative_coqdep':False,
 'original_artifact_provider_environment_process_resource_archive_lock_or_Git_access':False,
 'whole_program_or_other_store_reset_complete':False,'root_source_acceptance':False,'execution_authorization':False,
 'proof_acceptance':False,'runtime_acceptance':False,'resource_acceptance':False,'full_port_complete':False,
 'limits':['Two proof scripts remain uncompiled; lexical closure and source reading are not elaboration or kernel audit.',
           'Success premises are mathematical conditional equations, not actual call receipts or existence/totality proofs.',
           'Finite semantic fragments do not model the full typed invariant, physical NameStores, memo bytes or actual promotion/reset.',
           'Native hash/String correspondence, generated lookup, reachable-state and whole-program correspondence remain open.']}
report_ref=write(report_path,report)
for path,row in list(PINS.items()):read(path,row['sha256'],row['bytes'])
members=[PINS[p]for p in sorted(PINS)]
manifest_ref=write(D+'manifest.json',{'schema':'f9_typed_sequence_independent_source_manifest_v1','files':members,
    'file_count':len(members),'file_bytes':sum(r['bytes']for r in members),'source_only':True,'proof_acceptance':False,'full_port_complete':False})
freeze_ref=write(D+'freeze.json',{'schema':'f9_typed_sequence_independent_source_freeze_v1','report':report_ref,
    'manifest':manifest_ref,'frozen_members':len(members),'source_review_passed':True,'source_only':True,
    'terminal_collection_is_separate':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'report':report_ref,'manifest':manifest_ref,'freeze':freeze_ref,'frozen_members':len(members),
    'source_only':True,'full_port_complete':False},sort_keys=True))
