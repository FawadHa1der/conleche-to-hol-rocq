#!/usr/bin/env python3
"""Bounded retained-JSON derivation only. No runtime admission or process reads."""
import hashlib,json,os,stat
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud'); E=C/'evidence'
H=E/'persistent-string-promotion-generation6-preservation-metadata-v1'
P=E/'persistent-string-promotion-generation6-failure-independent-v1'
N=Path('/workspace/.proof-native/linux-persistent-string-promotion-v6')
CHECKED={}; SIZES={}; CHECKS=[]
def need(value,label):
    if not value: raise ValueError(label)
    CHECKS.append(label)
def read(path,digest):
    p=Path(path);need(p.is_relative_to(C) and p.suffix=='.json','bounded retained JSON location')
    need(p.is_absolute() and p.resolve(strict=True)==p,'canonical metadata path')
    s=p.lstat();need(stat.S_ISREG(s.st_mode) and s.st_nlink==1 and s.st_size<=16*1024*1024,'bounded regular metadata')
    b=p.read_bytes();need(p.lstat()==s and hashlib.sha256(b).hexdigest()==digest,'metadata digest stable')
    CHECKED[str(p)]=digest;SIZES[str(p)]=len(b);need(sum(SIZES.values())<=64*1024*1024,'finite metadata total')
    return json.loads(b)
def ref(path,digest):return {'path':str(path),'sha256':digest}
def write(name,value):
    p=H/name;b=(json.dumps(value,sort_keys=True,indent=2)+'\n').encode()
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    return ref(p,hashlib.sha256(b).hexdigest())
def parsed(raw):
    left,tail=raw.rsplit(')',1);fields=tail.split()
    return {'pid':int(left.split(' (',1)[0]),'state':fields[0],'ppid':int(fields[1]),'pgrp':int(fields[2]),'start_ticks':int(fields[19])}
def main():
    peerref=ref(C/'persistent-string-promotion-generation6-failure-independent-review-v1.json','7023185dda80b88bb0ac2329645bb268f95b8552956466c6cec52c7398861370')
    rootref=ref(C/'persistent-string-promotion-v6-failure-root-metadata-disposition-v1.json','d73d4192bf085996e2a7603ac35bc06857aff9b5b3d211620fc50724f60cab37')
    peer=read(**{'path':peerref['path'],'digest':peerref['sha256']});root=read(rootref['path'],rootref['sha256'])
    need(peer['failure_accountability_review_passed'] is True and peer['blocking_findings']==[],'failure peer passed')
    need(root['independent_review']==peerref and root['complete_control_union_accepted'] is False,'root failure remains metadata-only')
    copies=peer['retained_copies']
    def retained(original):
        r=copies[str(original)];rootcopy=root['retained_copies'][str(original)];need({k:rootcopy[k] for k in ('path','sha256')}==r,'root and peer retained descriptor agreement');need(rootcopy['bytes']==Path(r['path']).stat().st_size,'root retained byte count')
        need(peer['checked_files'][r['path']]==r['sha256'],'retained source in peer checked map')
        return read(r['path'],r['sha256']),ref(original,r['sha256']),r
    prior,priorref,priorcopy=retained(E/'persistent-string-promotion-boundary-bindings-v6/post-disposition-history.json')
    pre,preref,precopy=retained(E/'persistent-string-promotion-actual-launch-v6/preflight.json')
    start,startref,startcopy=retained(E/'persistent-string-promotion-actual-launch-v6/launch-start.json')
    outcome,outref,outcopy=retained(E/'persistent-string-promotion-actual-launch-v6/outer-outcome.json')
    collection,colref,colcopy=retained(E/'persistent-string-promotion-gate-materialization-root-launch-v6/guard-tool-terminal-collection.json')
    result,resultref,resultcopy=retained(N/'partial-extension-result.json')
    hmref=peer['history_control_metadata'];hm=read(hmref['path'],hmref['sha256'])
    censusref=peer['generation_stat_census'];census=read(censusref['path'],censusref['sha256'])
    need(priorref['sha256']=='f4ff46595461716b672b384ed4ebd099d2f0425e1ada183411a64e0c637f477f','exact prior history')
    need(prior['schema']=='persistent_string_promotion_post_disposition_history_v7' and len(prior['jobs'])==7,'prior seven jobs')
    need([x['session_id'] for x in prior['jobs']]==[72360,87689,35992,None,46479,73700,64642],'genuine null session retained')
    gate=pre['root_scheduling_gate'];prior_leaders=gate['leaders'];prior_controls=gate['required_absent_pids']
    need(len(prior_leaders)==467 and len(prior_controls)==42 and prior_controls==prior['all_known_control_pids'],'prior vectors exact')
    need(hm['prior_jobs']==prior['jobs'] and hm['prior_leaders']==prior_leaders and hm['prior_controls']==prior_controls,'peer prior vectors conservation')
    need(result['status']=='not_passed' and len(result['commands'])==115,'115 failed run commands')
    receipts=[];new_leaders=[];receipt_copies=[]
    for i,cmd in enumerate(result['commands']):
        rec,rr,rc=retained(cmd['receipt']);need(rr['sha256']==cmd['receipt_sha256'],'command receipt digest order')
        need(type(rec['leader']['pid']) is int and rec['leader']['pid']==rec['leader']['pgrp'] and rec['leader']['start_ticks']>0,'typed worker group leader')
        need(rec['proof_acceptance'] is False and rec['full_port_complete'] is False,'receipt no proof credit')
        need((rec['exit_code']==0) if i<114 else (rec['exit_code']==-15 and rec['status']=='resource_stopped'),'receipt status chronology')
        receipts.append({'label':cmd['label'],**rr});new_leaders.append(rec['leader']);receipt_copies.append(rc)
    need(result['commands'][-1]['label']=='compile_AguaLArenaPoolCopy0','terminal failed module')
    parents=sorted({x['ppid'] for x in new_leaders});need(parents==[132233],'all115 receipt parents exactly producer132233')
    observations={x['pid']:x for x in pre['prior_group_scan']['observations']}
    need(len(observations)==len(pre['prior_group_scan']['observations']),'no duplicate recorded observations')
    chain=[];pid=start['launcher_pid'];need(pid==132230,'exact recorded launcher')
    while True:
        need(pid not in [x['pid'] for x in chain] and pid in observations,'recorded ancestry connected and acyclic')
        row=observations[pid];rp=parsed(row['raw_stat'])
        need(all(row[k]==rp[k] for k in rp),'raw stat matches structured identity')
        chain.append(row)
        if pid==599:break
        pid=rp['ppid']
    need([x['pid'] for x in chain]==[132230,132229,132228,132226,599],'exact task ancestry to service boundary')
    need(chain[-1]['ppid']==0 and chain[-1]['pgrp']==599 and chain[-1]['start_ticks']==1908,'recorded shared service boundary')
    new_controls=sorted({x['pid'] for x in chain[:-1]}|set(parents));controls=sorted(set(prior_controls)|set(new_controls));leaders=prior_leaders+new_leaders
    need(new_controls==[132226,132228,132229,132230,132233] and len(controls)==47 and 599 not in controls,'exact47 controls exclude persistent service')
    need(len(leaders)==582 and len({(x['pid'],x['pgrp'],x['start_ticks']) for x in leaders})==582,'exact582 distinct recorded worker identities')
    need(hm['new_leaders']==new_leaders and hm['all_recorded_leaders']==leaders and hm['all_control_pids']==controls and hm['recorded_launcher_ancestry']==chain,'independent derivation equals peer declaration')
    need(collection['session_id']==70628 and collection['tool_result']['exit_code']==1 and collection['direct_tool_terminal_collected'] is True,'actual terminal70628 exit1')
    toolstart,tsref,tscopy=retained(E/'persistent-string-promotion-gate-materialization-root-launch-v6/guard-start.json')
    need(collection['start']==toolstart and toolstart['tool_result']['session_id']==70628,'exact actual start wrapper')
    returns=[collection['start'],*collection['collections']]
    chunks=[x['tool_result']['chunk_id'] for x in returns]
    need(chunks==['fcfa63','56550b','3783ba','f9ae8f','a367fe','53318d','8aa122'],'all seven actual return chunks')
    for i,poll in enumerate(collection['collections'],1):
        raw,rawref,rawcopy=retained(E/f'persistent-string-promotion-gate-materialization-root-launch-v6/guard-poll-{i:03d}.json')
        need(poll==raw and poll['arguments']['session_id']==70628 and type(poll['recorded_utc']) is str,'exact raw poll with retained timestamp')
    last=collection['collections'][-1]
    need(all(collection[k]==last[k] for k in ('tool','arguments','tool_result')),'top terminal equals final poll')
    need(json.loads(last['tool_result']['output'])==outcome and outcome['outer_exit_code']==1 and outcome['producer_exit_code']==1,'terminal output equals retained outcome')
    refs=[{'path':x['path'],'sha256':x['sha256']} for x in receipts]
    need(hm['new_receipt_refs']==refs,'receipt refs exact in observed order')
    job={'actual_command_count':115,'all_command_receipts_listed':True,'collection':colref,'collection_schema':collection['schema'],'control_pids':new_controls,'exit_code':1,'launch_start':startref,'outcome':outref,'outcome_schema':outcome['schema'],'preservation':None,'receipt_refs':refs,'role':'ordinary_proof_or_audit','session_id':70628}
    need(set(job)==set(prior['jobs'][0]) and len(job)==13,'unchanged13-field job shape')
    jobs=prior['jobs']+[job]
    history={'schema':'persistent_string_promotion_generation6_preservation_history_v1','actual_exit_code':1,'actual_session':70628,'actual_tool_chunks':chunks,'actual_tool_collection':colref,'command_receipts':receipts,'prior_gate':gate['gate'],'prior_preflight':preref,'prior_leaders':prior_leaders,'prior_controls':prior_controls,'new_leaders':new_leaders,'new_controls':new_controls,'leaders':leaders,'required_absent_pids':controls,'observed_per_attempt_control_rows':[{**x,'ppid_from_raw_stat':parsed(x['raw_stat'])['ppid']} for x in chain[:-1]],'recorded_launcher_ancestry':chain,'excluded_persistent_executor':{'pid':599,'observed_parent_boundary':True,'recorded_row':chain[-1],'scope':'Persistent shared executor service and ancestors above it excluded; per-task recorded descendants retained.'},'producer_control_basis':'All115 receipt leaders explicitly name parent132233; no raw producer observation or parent edge above it is invented.','root_control_scope_instruction':'Include every raw-observed per-attempt launcher ancestor below599 and receipt-observed producer132233.','root_control_union_acceptance_required':True,'complete_control_union_accepted':False,'retained_census':censusref,'root_failure_metadata':rootref,'failure_independent_review':peerref,'failure_history_control_metadata':hmref,'prior_history':priorref,'retained_prior_history':priorcopy,'jobs':jobs,'job_count':8,'prior_job_count':7,'preserved_null_session_job_index':3,'pending_preservation_for_job7':{'path':str(C/'persistent-string-promotion-generation6-failure-preservation-root-disposition-v1.json'),'sha256':None},'pending_preservation_semantics':'Job7 preservation is null only as an explicit unresolved source-template field. This is not an accepted post-disposition history; final failed-generation disposition must replace it additively before runtime history admission. Future archive job has not run and is not invented.','ordinary_jobs_added_for_metadata':False,'fresh_current_absence_observed':False,'current_process_absence_observed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,'usable_as_origin':False,'whole_failed_generation_archived':False}
    href=write('history.json',history)
    report={'schema':'persistent_string_promotion_generation6_history_source_derivation_v1','history':href,'checks_passed':True,'checks':CHECKS,'checked_files':CHECKED,'file_sizes':SIZES,'receipt_count':115,'job_count':8,'leader_count':582,'control_count':47,'new_control_pids':new_controls,'observed_task_ancestry':[x['pid'] for x in chain],'cutoff_recommendation':'Exclude retained shared executor599; retain every lower recorded task ancestor and receipt-derived producer132233. Root approval required separately.','unchanged_prior_job_serialization_sha256':hashlib.sha256(json.dumps(prior['jobs'],sort_keys=True,separators=(',',':')).encode()).hexdigest(),'all_prior_jobs_field_equivalent':jobs[:7]==prior['jobs'],'native_metadata_or_payload_reads':False,'process_scan_performed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
    rref=write('derivation-report.json',report)
    print(json.dumps({'history':href,'report':rref,'checks':len(CHECKS),'checked_files':len(CHECKED),'bytes_read':sum(SIZES.values()),'jobs':8,'leaders':582,'controls':47,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
if __name__=='__main__':main()
