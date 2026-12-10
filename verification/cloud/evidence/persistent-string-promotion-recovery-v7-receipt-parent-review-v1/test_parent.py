"""Pure counterexample: honest in-memory byte hashes; no actual metadata or process."""
import ast, copy, datetime, hashlib, json, re
from pathlib import Path
ROOT=Path('/workspace/conleche-to-hol-rocq')
CLOUD=ROOT/'verification/cloud'
helper=CLOUD/'evidence/persistent-string-promotion-recovery-gate-source-v7/recovery_operational_v7.py'
legacy=CLOUD/'evidence/launch-persistent-string-promotion-actual-v6.py'
runner=CLOUD/'linux_job.py'
sources={str(p):p.read_bytes() for p in (helper,legacy,runner)}
assert hashlib.sha256(sources[str(helper)]).hexdigest()=='bafae6c6456f6100b9d35bac880a16b54c6de62c1bb0e2f19c5c068d2e65f5ea'
assert hashlib.sha256(sources[str(legacy)]).hexdigest()=='15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42'
assert hashlib.sha256(sources[str(runner)]).hexdigest()=='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
H={'__name__':'_pure_parent_counterexample'}
exec(compile(sources[str(helper)],str(helper),'exec'),H)
L={'datetime':datetime,'json':json,'re':re,'same_json':H['same'],
   'strict_json_loads':json.loads,'RUNNER_SHA':hashlib.sha256(sources[str(runner)]).hexdigest()}
names={'require','integer','timestamp','prefix_timestamp','parse_proc_stat','validate_leader',
       'validate_absence','leader_union','exact_leaders','collected_pair','false_flags'}
nodes=[n for n in ast.parse(sources[str(legacy)]).body if isinstance(n,ast.FunctionDef) and n.name in names]
assert {n.name for n in nodes}==names
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure-legacy>','exec'),L)
FALSE={'proof_acceptance':False,'full_port_complete':False}
when=lambda s:'2040-01-01T00:00:%02d+00:00'%s
encoded=lambda x:json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False).encode()

class Memory:
    def __init__(self):self.raws={};self.pins={}
    def put(self,name,value):
        data=encoded(value);path=str(CLOUD/'evidence/FICTIONAL_RECEIPT_PARENT_ONLY'/name)
        digest=hashlib.sha256(data).hexdigest();self.raws[path]=data;self.pins[path]=digest
        return {'path':path,'sha256':digest}
    def raw(self,ref):
        H['ref'](ref);data=self.raws[ref['path']]
        assert self.pins[ref['path']]==ref['sha256']==hashlib.sha256(data).hexdigest()
        return data
    def doc(self,ref):return json.loads(self.raw(ref))
    def json(self,path,digest=None):return self.doc({'path':str(path),'sha256':self.pins[str(path)] if digest is None else digest})

def fixture(explicit_runner=False,declare_parent=False):
    m=Memory();launcher,parent,child=32001,32002,32003
    outcome={'schema':'fictional_later_outcome','started_utc':when(2),'finished_utc':when(6),
             'outer_exit_code':0,'launcher_pid':launcher,**FALSE}
    start={'schema':'fictional_later_start','recorded_utc':when(2),'launcher_pid':launcher,**FALSE}
    if explicit_runner:outcome['runner_pid']=start['runner_pid']=parent
    collection={'schema':'fictional_later_collection','recorded_utc':when(7),'session_id':60000,
       'tool':'write_stdin','arguments':{'session_id':60000},'tool_result':{'exit_code':0,
       'chunk_id':'fictional-parent-counterexample','wall_time_seconds':0.1,'output':encoded(outcome).decode()},**FALSE}
    receipt={'schema':1,'runner_sha256':L['RUNNER_SHA'],'scope':'command execution evidence only',
        'status':'command_passed_not_proof_accepted','exit_code':0,'failure':None,
        'started_utc':when(3),'finished_utc':when(5),'leader':{'pid':child,'pgrp':child,'ppid':parent,
        'start_ticks':900,'rss_bytes':1024,'state':'S'},
        'command':['/fictional/worker'],'cwd':'/fictional','inputs':{},'outputs':{},'expected_outputs':[],
        'executable':{'path':'/fictional/worker','sha256':'a'*64},
        'policy':{'timeout_seconds':180,'rss_cap_bytes':2*1024**3,'reserve_bytes':7*1024**3,'sampling_seconds':0.1},
        'elapsed_seconds':2.0,'minimum_headroom_bytes':12*1024**3,'sampled_peak_group_rss_bytes':1024,
        'children_peak_rss_kib':1,'children_peak_scope':'Linux cumulative child rusage for this runner process',
        'evidence_files':{n:'b'*64 for n in ['request.json','admission.json','command.log','samples.jsonl','final-memory.json']},**FALSE}
    declared=[launcher,parent] if declare_parent else [launcher]
    job={'session_id':60000,'role':'ordinary_proof_or_audit','collection':m.put('collection.json',collection),
        'outcome':m.put('outcome.json',outcome),'launch_start':m.put('start.json',start),
        'collection_schema':collection['schema'],'outcome_schema':outcome['schema'],'exit_code':0,
        'receipt_refs':[m.put('receipt.json',receipt)],'actual_command_count':1,'all_command_receipts_listed':True,
        'control_pids':declared,'preservation':None}
    disposition=m.put('disposition.json',{'fictional_boundary':True})
    context={'leaders':[{'pid':1000,'pgrp':1000,'ppid':1001,'start_ticks':111,'rss_bytes':0,'state':'S'}],
             'pids':[1010],'sessions':{42729,2664,50000},'receipt_paths':set(),'after':H['utc'](when(0)),
             'disposition':disposition}
    history={'schema':'persistent_string_promotion_post_disposition_history_v7','issuer':'root',
       'recorded_utc':when(8),'root_disposition':disposition,'all_jobs_since_disposition_listed':True,
       'all_command_receipts_listed':True,'jobs':[job],'all_known_control_pids':sorted([1010,*declared]),**FALSE}
    return m,m.put('history.json',history),context,parent

def execute(explicit_runner=False,declare_parent=False):
    m,r,c,parent=fixture(explicit_runner,declare_parent)
    try:
        leaders,pids,last,sessions=H['later_history'](m,r,c,L,json.loads)
    except (ValueError,RuntimeError,KeyError,TypeError) as err:
        return {'accepted':False,'reason':str(err),'explicit_runner':explicit_runner,'declared_parent':declare_parent}
    return {'accepted':True,'explicit_runner':explicit_runner,'declared_parent':declare_parent,
        'receipt_parent_pid':parent,'returned_required_absent_pids':pids,'parent_in_returned_controls':parent in pids,
        'later_child_group':leaders[-1]['pgrp'],'all_referenced_documents_have_actual_SHA256':True,
        'returned_sessions':sessions}

omitted=execute();assert omitted['accepted'] and not omitted['parent_in_returned_controls']
named=execute(True,False);assert not named['accepted']
listed=execute(False,True);assert listed['accepted'] and listed['parent_in_returned_controls']
print(json.dumps({'schema':'persistent_string_promotion_v7_receipt_parent_counterexample_v1',
    'source_pins':{p:hashlib.sha256(b).hexdigest() for p,b in sources.items()},
    'confirmed_blocker':True,'cases':[omitted,named,listed],
    'scope':'Real frozen later_history and preserved V6 pure predicates over cryptographically consistent fictional documents; not a complete actual gate run.',
    'actual_original_metadata_process_resource_or_archive_access':False,
    'actual_guard_main_outer_runner_or_proof_tool_execution':False,
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True,indent=2))
