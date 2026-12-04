"""Freeze this review's retained-source evidence without executing proof tools."""
import hashlib
import json
import stat
from pathlib import Path

ROOT=Path('/workspace/conleche-to-hol-rocq')
CLOUD=ROOT/'verification/cloud'
OUT=CLOUD/'evidence/name-promotion-actual-context-f8b4-independent-source-v1'
REPORT=CLOUD/'name-promotion-actual-context-f8b4-independent-source-review-v1.json'
NARRATIVE=CLOUD/'NAME_PROMOTION_ACTUAL_CONTEXT_F8B4_INDEPENDENT_SOURCE_REVIEW_V1.md'

def sha(raw):return hashlib.sha256(raw).hexdigest()
def identity(path):
    row=path.lstat()
    assert stat.S_ISREG(row.st_mode) and row.st_nlink==1
    return [row.st_dev,row.st_ino,row.st_mode,row.st_nlink,row.st_size,row.st_mtime_ns,row.st_ctime_ns]
def retained(path):
    assert path.is_absolute() and path.is_relative_to(ROOT) and path.resolve(strict=True)==path
    before=identity(path);raw=path.read_bytes();assert identity(path)==before
    return raw,before
def put(path,value):
    raw=(json.dumps(value,indent=2,sort_keys=True)+'\n').encode()
    with path.open('xb') as stream:stream.write(raw)
    return sha(raw)

checks=json.loads(retained(OUT/'checks.json')[0])
inputs=checks['checked_inputs']
assert len(inputs)==961 and checks['local_edges']==8696
for path,row in inputs.items():
    raw,ident=retained(Path(path));assert sha(raw)==row['sha256'] and ident==row['identity']

spans=[
 ('AguaLArenaNamePromotionActualContext.v',50,59,'eight initial context fields'),
 ('AguaLArenaNamePromotionActualContext.v',61,85,'21 lookups and two WordBases clauses'),
 ('AguaLArenaNamePromotionActualContext.v',87,97,'nine derived post fields'),
 ('AguaLArenaNamePromotionActualContext.v',99,139,'anonymous actual success and context derivation'),
 ('AguaLArenaNamePromotionActualContext.v',141,183,'number actual success and context derivation'),
 ('AguaLArenaNamePromotionActualContext.v',185,228,'string actual success and context derivation'),
 ('AguaLArenaNamePromotionInternerMemo.v',43,56,'B1 anonymous actual memo success'),
 ('AguaLArenaNamePromotionInternerMemo.v',78,92,'B1 number actual memo success'),
 ('AguaLArenaNamePromotionInternerMemo.v',114,133,'B1 string actual memo success'),
 ('AguaLArenaPersistentAnonPromotion.v',40,74,'original anonymous success record'),
 ('AguaLArenaPersistentNumberPromotion.v',42,72,'original number success record'),
 ('AguaLArenaPersistentStringPromotion.v',39,67,'original string success record'),
 ('AguaLArenaTypedNamePromotionWF.v',23,42,'original eleven-clause WF'),
 ('AguaLArenaTypedNamePromotionWF.v',84,92,'rank from original WF'),
 ('AguaLArenaTypedNamePromotionExtension.v',22,31,'typed semantic extension fields'),
 ('AguaLArenaTypedNamePromotionExtension.v',70,110,'extension and overlays from checked operation'),
 ('AguaLArenaTypedNamePromotionMeaning.v',18,44,'three valid persistent query views'),
 ('AguaLArenaTypedNameNumberKeys.v',39,45,'unsigned machine-word number fits'),
 ('AguaLTypedNameNumberInternModel.v',26,26,'exact number query'),
 ('AguaLTypedNameStringQuery.v',33,35,'live valid exact string query'),
 ('AguaLArenaNamePromotionMemoPhysical.v',16,18,'physical typed memo relation'),
 ('AguaLArenaNamePromotionMemoSound.v',19,22,'separate semantic memo relation'),
 ('AguaLArenaNamePromotionMemoSound.v',59,69,'semantic memo soundness under checked extension'),
 ('AguaLArenaPoolGrow0.v',45,51,'pool slice preservation record')]
anchors=[]
for name,start,end,purpose in spans:
    path=ROOT/'rocq'/name;raw,ident=retained(path)
    assert sha(raw)==inputs[str(path)]['sha256'] and ident==inputs[str(path)]['identity']
    lines=raw.decode().splitlines(keepends=True);assert end<=len(lines)
    excerpt=''.join(lines[start-1:end])
    anchors.append({'path':str(path),'whole_file_sha256':sha(raw),'first_line':start,'last_line':end,'purpose':purpose,'excerpt':excerpt,'excerpt_sha256':sha(excerpt.encode())})
put(OUT/'source-anchors.json',{'schema':'name_promotion_actual_context_f8b4_independent_source_anchors_v1','anchors':anchors,'proof_acceptance':False,'full_port_complete':False})

log=Path('/tmp/f8b4-peer-source-check-attempt01.log').read_bytes()
summary=json.loads(log)
assert summary=={'checked_files':961,'modules':875,'edges':8696,'targets':40,'map_refusals':7,'statement_refusals':8,'checks_sha256':sha(retained(OUT/'checks.json')[0])}
with(OUT/'check-attempt01.stdout').open('xb')as stream:stream.write(log)
extra=[OUT/'checks.json',OUT/'source-anchors.json',OUT/'check-attempt01.stdout',NARRATIVE,Path(__file__).resolve()]
checked={path:row['sha256']for path,row in inputs.items()}
for path in extra:checked[str(path)]=sha(retained(path)[0])
for path,row in inputs.items():
    raw,ident=retained(Path(path));assert sha(raw)==row['sha256'] and ident==row['identity']
review={
 'schema':'name_promotion_actual_context_f8b4_independent_source_review_v1',
 'disposition':'source_clearance_only_no_source_blocker_found',
 'source_review_passed':True,'source_only':True,
 'candidate_sha256':'0e4f4aeb13161e9219cc1ba0368897985f13632536a1d1d1cefa6a25cf54eae4',
 'author_preparation_sha256':'390c5323cf73d114fd8835f3fc7cc151acbef409a074b96992f1fae7fc614772',
 'author_manifest_sha256':'eead136a060be20130899daf5005769f5e4265d1545d18635f0f47b72238c6ae',
 'complete_plan_sha256':'51b8c3c1fcc2de11d5bffa876712aba4b9698b0b8850217b4807149086d75fe8',
 'checked_file_count':len(checked),'checked_files':checked,
 'source_check_input_count':961,'source_modules':875,'local_edges':8696,'targets':40,
 'inherited_rows_unchanged':874,'order_and_targets_conservative_extension':True,
 'all_source_imports_hashes_target_closure_topology_reconstructed':True,
 'eight_context_fields_exact':True,'code_lookup_count':21,'code_WordBases_count':2,
 'nine_post_fields_exact':True,'proof_script_count':3,'candidate_lines':233,
 'successor_context_and_extension_derived_from_actual_success':True,
 'semantic_memo_soundness_separate_from_physical_relation':True,
 'actual_success_endpoints_preserved':True,'pool_slice_frame_and_raw_flag_derived':True,
 'selected_endpoint_callback_final_context_or_frame_premises':False,
 'map_mutations_rejected':7,'statement_mutations_rejected':8,'positive_complete_checks':2,
 'executed_check_attempts':1,'failed_executed_checks':0,'all_prior_evidence_retained':True,
 'unexecuted_draft_edge_count_corrected_before_first_run':True,
 'source_anchor_count':len(anchors),'all_input_hashes_and_identities_unchanged':True,
 'generated_source_resolution':checks['generated_source_resolution'],
 'actual_generated_paths_opened':False,'author_parser_or_freezer_executed':False,
 'independent_parser_reused_from_pinned_prior_reviewer':True,
 'author_source_edits':False,'subagents_spawned':False,'commit_created':False,
 'compiler_or_kernel_or_coqdep_used':False,'HOL_or_native_or_x64_tool_used':False,
 'current_toolchain_build_artifact_provider_process_lock_archive_network_accessed':False,
 'execution_authorization':False,'proof_acceptance':False,'recursive_actual_F8_complete':False,
 'F9_complete':False,'full_port_complete':False,
 'narrative':str(NARRATIVE),'manifest':str(OUT/'manifest.json')}
put(REPORT,review)
files=extra+[REPORT,ROOT/'verification/cloud/evidence/review-name-promotion-actual-context-f8b4-source-v1.py']
manifest={'schema':'name_promotion_actual_context_f8b4_independent_source_manifest_v1',
 'files':{str(path):sha(retained(path)[0])for path in files},
 'source_only':True,'proof_acceptance':False,'execution_authorization':False,'full_port_complete':False}
manifest_hash=put(OUT/'manifest.json',manifest)
for path,expected in checked.items():assert sha(retained(Path(path))[0])==expected
for path,expected in manifest['files'].items():assert sha(retained(Path(path))[0])==expected
print(json.dumps({'report':str(REPORT),'report_sha256':sha(retained(REPORT)[0]),'manifest_sha256':manifest_hash,'checked_files':len(checked),'source_anchors':len(anchors),'full_port_complete':False}))
