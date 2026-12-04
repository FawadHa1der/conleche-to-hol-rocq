#!/usr/bin/env python3
"""Freeze a source-only proposal and source text anchors; never invoke proof tools."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT=Path(__file__).resolve().parents[3]
C=ROOT/'verification/cloud'
E=C/'evidence/name-string-persistent-promotion-design-v1'
E.mkdir(exist_ok=True)

def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def ref(p): return {'path':str(p),'sha256':sha(p)}
def write(p,x):
    with p.open('x') as stream: json.dump(x,stream,indent=2,sort_keys=True);stream.write('\n')

doc=C/'NAME_STRING_PERSISTENT_PROMOTION_DESIGN_V1.md'
declarations={
 'AguaLArenaNameStringPromotionPreparation.v':['PiNStrPreparation','pi_nstr_copy_name_context','pi_nstr_literal_prepared'],
 'AguaLArenaNameStringPromotionBracket.v':['piNStrCopyHead','piNStrTail','PiNStrBracket','pi_nstr_bracket_words','pi_nstr_literal_success'],
 'AguaLArenaNameReflag.v':['nReflag','name_stores_flag_bound','name_stores_reflag','name_context_reflag','n_reflag_tables','n_reflag_graph','n_reflag_persistent_derived','typed_name_stores_reflag'],
 'AguaLArenaStoreReflag.v':['reflagMemory','reflag_flag_read','reflag_store_bound','reflag_count','exact_reflag_store'],
 'AguaLArenaTypedNamePromotionWF.v':['NPromotionWFAt','n_promotion_rank','n_promotion_drop_full'],
 'AguaLArenaTypedNameIntern.v':['nStoreIntern','nStoreInternChecked','nInternRank','n_intern_wf_view','n_checked_result','n_checked_spec'],
 'AguaLArenaTypedNameInternWF.v':['nAppendBound','nAppendRank','n_append_wf_at'],
 'AguaLArenaTypedNameInternAppend.v':['nStoreAppend','NViewOK','n_append_derived_old','n_append_find_p','n_append_find_s'],
 'AguaLArenaTypedNameInternTables.v':['nFreshHandle','nTablePush','n_table_find_push','n_table_push_derived_old','n_table_push_derived_new'],
 'AguaLArenaTypedNameLevelStore.v':['NTables','NStore','nStoreView','nStoreDerived'],
 'AguaLArenaTypedNameOperations.v':['NameHashPrimitives','nStoreDerOfView','nStoreFind','nStoreCapOK'],
 'AguaLArenaNamePhysical.v':['NameObserved'],
 'AguaLTypedNameStringInternActual.v':['string_miss_typed','string_outcome_typed','string_actual_typed'],
 'AguaLTypedNameStringInternModel.v':['string_after_strict_capacity','string_after_typed_capacity'],
 'AguaLTypedNameStringInternExecution.v':['StringActualOutcome','string_invoke_actual'],
 'AguaLTypedNameStringInternLoaded.v':['intern_nstr','intern_nstr_raw'],
 'AguaLArenaStringInternCode.v':['stringOpen','stringInternTail'],
 'AguaLArenaStringPushCode.v':['stringPushHead','stringPushInsert','completeStringPush'],
 'AguaLArenaProtectedMemory.v':['StoreFrame'],
 'AguaLArenaProtectedObservations.v':['ConstructorFrame','protected_open','protected_pool_top'],
 'AguaLArenaStringPushFrame.v':['string_push_frame'],
 'AguaLArenaPool.v':['PoolOK'],
 'AguaLArenaPoolGrow0.v':['PoolCopyFrame','PoolGrow0','PoolSlKeep','slkeep_pool_frame','slkeep_trans'],
 'AguaLArenaPoolCopy0Facts.v':['ScratchCopy0Result'],
 'AguaLTypedNameStringQuery.v':['StringQuery','string_query_actual_hash'],
}
anchors=[]
for filename,names in declarations.items():
    path=ROOT/'rocq'/filename; text=path.read_text()
    for name in names:
        match=re.search(r'(?m)^(?:Definition|Record|Theorem|Lemma) '+re.escape(name)+r'\b',text)
        if not match: raise RuntimeError('missing exact source declaration '+filename+':'+name)
        start=match.start()
        if text[start:].startswith(('Theorem','Lemma')):
            end=text.index('Proof.',start)
        else:
            end=start+re.search(r'\.(?=\s*(?:\n|$))',text[start:]).end()
        excerpt=text[start:end].strip()
        anchors.append({'path':str(path),'file_sha256':sha(path),'declaration':name,
            'start_line':text.count('\n',0,start)+1,'end_line':text.count('\n',0,end)+1,
            'statement_sha256':hashlib.sha256(excerpt.encode()).hexdigest(),'statement':excerpt})

upstream=Path('/workspace/upstream-con-agua')
lock=json.loads((ROOT/'UPSTREAM.lock.json').read_text())
commit=lock['con-agua']['commit']
paths={
 'ConAgua/Arena/Promote.lean':['piNStr'],
 'ConAgua/Arena/PromotePi.lean':['piNStr_rel0','piNStr_rel'],
 'ConAgua/Arena/PromoteTwin.lean':['nKids','nder_off','internPersistentN_eq'],
 'ConAgua/Arena/Scratch.lean':['scratchReset'],
 'vendor/con-ron/ConRon/Arena/Store.lean':['NStore.internPersistent','NStore.capOKPersistent'],
 'vendor/con-ron/ConRon/Arena/Monad.lean':['internPersistentN'],
 'vendor/con-ron/ConRon/Arena/WF.lean':["NWFAt'",'NViewPers'],
 'vendor/con-ron/ConRon/Arena/WFProofs.lean':["NStore.wf_push_pers'","NStore.internPersistent_wf'"],
}
upstream_records=[]
for relative,names in paths.items():
    path=upstream/relative; data=path.read_bytes()
    git=subprocess.run(['git','-C',str(upstream),'show',commit+':'+relative],check=True,capture_output=True)
    if data!=git.stdout: raise RuntimeError('upstream file differs from pinned commit '+relative)
    text=data.decode(); entries=[]
    for name in names:
        match=re.search(r'(?m)^(?:@\[[^\]]+\]\s*)?(?:def|theorem|structure) '+re.escape(name)+r'(?=[ (:{])',text)
        if not match: raise RuntimeError('upstream declaration absent '+relative+':'+name)
        start=match.start()
        next_match=re.search(r'(?m)^(?:@\[[^\]]+\]\s*)?(?:def|theorem|structure|namespace|end) ',text[match.end():])
        end=match.end()+next_match.start() if next_match else len(text)
        snippet=text[start:end]
        entries.append({'declaration':name,'start_line':text.count('\n',0,start)+1,
            'end_line':text.count('\n',0,end)+1,'source_excerpt_sha256':hashlib.sha256(snippet.encode()).hexdigest()})
    upstream_records.append({'path':str(path),'sha256':sha(path),'pinned_con_agua_commit':commit,
        'checkout_equals_pinned_git_blob':True,'declarations':entries})

preserved={str(ROOT/'UPSTREAM.lock.json'):sha(ROOT/'UPSTREAM.lock.json')}
plans=[]; source_paths=set()
for pattern in ('name-physical-reflag-*.json','name-promotion-transient-*.json','typed-string-followon11-*.json'):
    for path in sorted(C.glob(pattern)):
        preserved[str(path)]=sha(path)
        row=json.loads(path.read_text())
        if isinstance(row.get('modules'),dict):
            plans.append({'path':str(path),'sha256':sha(path),'module_count':row['module_count'],
                'targets':row['targets']})
            for entry in row['modules'].values():
                p=Path(os.path.abspath(ROOT/entry['path']))
                if p.is_relative_to(ROOT) and p.suffix=='.v': source_paths.add(p)
for p in sorted(source_paths): preserved[str(p)]=sha(p)
for dirname in ('name-physical-reflag-source-v1','name-string-promotion-bracket-source-v1','name-promotion-transient-source-v1'):
    for p in sorted((C/'evidence'/dirname).rglob('*')):
        if p.is_file(): preserved[str(p)]=sha(p)
for row in anchors: preserved[row['path']]=row['file_sha256']
for row in upstream_records: preserved[row['path']]=row['sha256']

write(E/'source-anchors.json',{'schema':'name_persistent_promotion_design_source_anchors_v1',
    'rocq_declarations':anchors,'upstream':upstream_records,
    'con_agua_commit':commit,'vendor_con_ron_commit_from_lock':lock['con-agua-vendor']['con-ron'],
    'note':'Vendored files are checked against con-agua pinned git blobs; the vendor revision is separately the lock metadata, not an independent checkout HEAD.'})
write(E/'preserved-prior-inputs.json',{'sha256':preserved,'plans':plans,
    'repository_source_files_rehashed':len(source_paths),
    'external_generated_source_content_rehashed':False,
    'note':'Frozen plan/pin JSON and current repository source bytes remain unchanged. External generated paths are preserved as pinned metadata only; no active Main or native evidence was opened. This does not assert that every historical plan pin equals a later repaired current source.'})
for path,digest in preserved.items():
    if sha(path)!=digest: raise RuntimeError('source changed during design freeze '+path)

proposal={
 'schema':'name_string_persistent_promotion_source_design_v1',
 'status':'proposed_interfaces_no_rocq_implementation',
 'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'design':ref(doc),'source_anchors':ref(E/'source-anchors.json'),
 'preserved_prior_inputs':ref(E/'preserved-prior-inputs.json'),
 'preparation_script':ref(Path(__file__).resolve()),
 'rocq_declaration_anchors':len(anchors),
 'upstream_files':len(upstream_records),'preserved_paths':len(preserved),
 'initial_memory_invariant':'NPromotionWFAt on original typed store plus full NameStores, NameStringSlices, PoolOK and StringQuery; live persistent parent.',
 'cleared_memory_invariant':'Full physical NameStores at nReflag st false; no NWFAt or NPromotionWFAt asserted.',
 'restored_memory_goal':'Exact saved raw word, concrete checked persistent interning and unchanged eleven-clause NPromotionWFAt at an original-store persistent rank update.',
 'critical_guards':[
  'Persistent-only lookup; no scratch-miss requirement.',
  'Persistent children and original child liveness are explicit.',
  'Capacity required only on persistent miss and derived from actual successful interner execution.',
  'Old live scratch ranks retained; fresh persistent rank is the old persistent count.',
  'Restored flag word arbitrary and exact; W0/W1 restriction applies to count tier, not stored flag.',
  'Original-memory Grow0 retained only through the copy intermediate, not through constructor counter writes.',
  'Physical FNV and source NameHashPrimitives are distinct; no equality or injectivity oracle.',
  'Typed scratch tables are exact; raw physical scratch slot-array identity needs a separate actual selected-tier frame.'
 ],
 'open_work':['Concrete proposed typed operations and preservation proofs','Actual saved-flag/interner composition',
  'Optional stronger raw scratch record/slot tier frame','Canonical heap-denotation overlays and source hash realization',
  'Nested AState flag synchrony and recursive promoteN','Physical scratch_reset, epoch wrap and full bracket NWF restoration'],
 'execution_authorization':False,'ready':False,'rocq_implementation_added':False,
 'proof_tools_executed':False,'coqdep_executed':False,'proof_lock_acquired':False,
 'actual_native_or_main_evidence_accessed':False,'actual_completed_audit_performed':False,
 'proof_acceptance':False,'full_port_complete':False}
out=C/'name-string-persistent-promotion-design-v1.json'
write(out,proposal)
manifest={'schema':'name_string_persistent_promotion_design_manifest_v1',
 'files':[ref(doc),ref(out),ref(E/'source-anchors.json'),ref(E/'preserved-prior-inputs.json'),ref(Path(__file__).resolve())],
 'ready':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
write(E/'manifest.json',manifest)
for p in [doc,out,E/'source-anchors.json',E/'preserved-prior-inputs.json',E/'manifest.json',Path(__file__).resolve()]: p.chmod(0o444)
print(json.dumps({'design':ref(doc),'proposal':ref(out),'manifest':ref(E/'manifest.json'),
 'rocq_anchors':len(anchors),'preserved_paths':len(preserved),'repository_sources':len(source_paths)},indent=2))
