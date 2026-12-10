"""Closed historical union fixtures only; no actual metadata, processes, resources or archives."""
import ast,copy,datetime,json,re
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-portable-outer-source-v1')
source=H/'launcher.py'
def select(tree,names,ns):
 nodes=[n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef)) and n.name in names]
 assert {n.name for n in nodes}==set(names)
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'pure-history','exec',dont_inherit=True,optimize=0),ns)
tree=ast.parse(source.read_bytes());ns={'Path':Path,'re':re}
for node in tree.body:
 if isinstance(node,ast.Assign):exec(compile(ast.Module(body=[node],type_ignores=[]),'pure-constants','exec'),ns)
select(tree,('require','reference','validate_retained_absence','history_reference','validate_history'),ns)
g={'datetime':datetime,'re':re}
select(ast.parse((H.parent/'guard-hol-remaining100-completed-audit-v3.py').read_bytes()),
       ('require','integer','timestamp','leader','identity_key','parse_observation','parse_fresh_proc_stat'),g)
def same(a,b):
 if type(a) is not type(b):return False
 if isinstance(a,dict):return a.keys()==b.keys() and all(same(a[k],b[k]) for k in a)
 if isinstance(a,list):return len(a)==len(b) and all(same(x,y) for x,y in zip(a,b))
 return a==b
g.update(same=same,strict_json=json.loads,lexical=lambda raw:Path(raw))
def raw_stat(pid,ppid,pgrp,tick):
 fields=['R']+['0']*49;fields[1]=str(ppid);fields[2]=str(pgrp);fields[3]=str(pgrp);fields[19]=str(tick)
 return str(pid)+' (fictional) '+' '.join(fields)+'\n'
def identity(pid,ppid):return {'pid':pid,'ppid':ppid,'pgrp':46295,'start_ticks':pid+100,'state':'R','raw_stat':raw_stat(pid,ppid,46295,pid+100)}
oldleaders=[{'pid':1000+i,'pgrp':1000+i,'ppid':500,'start_ticks':100+i,'rss_bytes':0,'state':'S'} for i in range(234)]
oldpids=list(range(500,516));oldobservation={'pid':90000,'pgrp':90000,'start_ticks':99,'state':'R','raw_stat':raw_stat(90000,1,90000,99)}
prior={'schema':'hol_remaining100_completed_audit_root_absence_v3','leaders':oldleaders,'all_known_launcher_pids':oldpids,
 'groups':[r['pgrp'] for r in oldleaders],'observations':[oldobservation],'members':[],'errors':[],'disappeared':[],
 'finished_utc':'2030-01-01T00:00:00+00:00','proof_acceptance':False,'full_port_complete':False}
leader={'pid':46300,'pgrp':46300,'ppid':46299,'start_ticks':1731039,'rss_bytes':0,'state':'R'}
launcher=identity(46296,46295);runner=identity(46299,46296)
ref=lambda p,d:{'path':str(p),'sha256':d}
receipt_ref=ref('/workspace/fictional/receipt.json','a'*64)
outcome_ref=ref('/workspace/fictional/outcome.json','b'*64)
collection_ref=ref('/workspace/fictional/collection.json','c'*64)
receipt={'schema':1,'runner_sha256':ns['RUNNER_SHA'],'scope':'command execution evidence only','exit_code':0,
 'status':'command_passed_not_proof_accepted','leader':leader,'started_utc':'2030-01-01T00:00:02+00:00',
 'finished_utc':'2030-01-01T00:00:03+00:00','proof_acceptance':False,'full_port_complete':False}
outcome={'schema':'hol_remaining100_success_preservation_outer_outcome_v1','outer_exit_code':0,'all_command_receipts_listed':True,
 'receipt_refs':[receipt_ref],'source':ref(ns['ARCHIVE_OUTER'],ns['ARCHIVE_OUTER_SHA']),
 'recipe':ref(ns['ARCHIVE_RECIPE'],ns['ARCHIVE_RECIPE_SHA']),'launcher_pid':46296,'runner_pid':46299,
 'control_pids':[46296,46299],'launcher_identity':launcher,'runner_identity':runner,
 'started_utc':'2030-01-01T00:00:01+00:00','finished_utc':'2030-01-01T00:00:04+00:00','proof_acceptance':False,'full_port_complete':False}
collection={'tool':'write_stdin','session_id':72360,'tool_result':{'exit_code':0,'output':json.dumps(outcome)},
 'recorded_utc':'2030-01-01T00:00:05+00:00','proof_acceptance':False,'full_port_complete':False}
observation={'schema':'hol_remaining100_success_preservation_root_evidence_observation_v1','issuer':'root',
 'complete_start_poll_terminal_checked':True,'all_inputs_reread_unchanged':True,'compiler_launch_authorized':False,
 'proof_acceptance':False,'full_port_complete':False,'actual_tool_session':72360,'actual_tool_exit_code':0,
 'receipt':receipt_ref,'tool_collection':collection_ref,'checked_files':{r['path']:r['sha256'] for r in (receipt_ref,outcome_ref,collection_ref)},
 'leader':leader,'control_pids':[46296,46299],'launcher_identity':launcher,'runner_identity':runner,
 'finished_utc':'2030-01-01T00:00:06+00:00'}
history={'schema':'hol_remaining100_success_portable_historical_history_v1','issuer':'root','recorded_utc':'2030-01-01T00:00:07+00:00',
 'prior_absence':ref(ns['ABSENCE'],ns['ABSENCE_SHA']),'archive_root_observation':ref(ns['ARCHIVE_OBSERVATION'],ns['ARCHIVE_OBSERVATION_SHA']),
 'archive_receipt':receipt_ref,'archive_outer_outcome':outcome_ref,'archive_tool_collection':collection_ref,
 'leaders':sorted(oldleaders+[leader],key=g['identity_key']),'all_known_control_pids':sorted(oldpids+[46296,46299]),
 'all_jobs_since_prior_absence_listed':True,'actual_live_absence_claimed':False,'proof_acceptance':False,'full_port_complete':False}
documents={'prior':prior,'receipt':receipt,'outcome':outcome,'collection':collection,'observation':observation}
keys={(r['path'],r['sha256']):k for r,k in [(history['prior_absence'],'prior'),(receipt_ref,'receipt'),(outcome_ref,'outcome'),
                                          (collection_ref,'collection'),(history['archive_root_observation'],'observation')]}
def run(hist,docs):
 def fake_file_bytes(path,digest):
  if (str(path),digest) not in keys:raise ValueError('fictional descriptor not selected')
  return json.dumps(docs[keys[(str(path),digest)]]).encode()
 h={**g,'file_bytes':fake_file_bytes};return ns['validate_history'](hist,h)
counts={'positive':0,'refusal':0};labels=[]
def check(label,change=None):
 hist=copy.deepcopy(history);docs=copy.deepcopy(documents)
 if change:change(hist,docs)
 try:leaders,pids=run(hist,docs)
 except (ValueError,TypeError,KeyError,AssertionError):assert change is not None,label;counts['refusal']+=1
 else:assert change is None and len(leaders)==235 and len(pids)==18,label;counts['positive']+=1
 labels.append(label)
check('exact retained23518union without live-scan claim')
mutations={
 'synthetic live absence claim':lambda h,d:h.update(actual_live_absence_claimed=True),
 'scan observations injected':lambda h,d:h.update(observations=[]),
 'missing history job assertion':lambda h,d:h.update(all_jobs_since_prior_absence_listed=False),
 'nonroot history':lambda h,d:h.update(issuer='other'),
 'proof authority':lambda h,d:h.update(proof_acceptance=True),
 'fullport authority':lambda h,d:h.update(full_port_complete=True),
 'old absence substituted':lambda h,d:h['prior_absence'].update(sha256='d'*64),
 'old known control omitted':lambda h,d:d['prior']['all_known_launcher_pids'].pop(),
 'old leader omitted':lambda h,d:d['prior']['leaders'].pop(),
 'root observation substituted':lambda h,d:h['archive_root_observation'].update(sha256='d'*64),
 'unbound receipt descriptor':lambda h,d:h['archive_receipt'].update(sha256='d'*64),
 'false root full-collection claim':lambda h,d:d['observation'].update(complete_start_poll_terminal_checked=False),
 'missing root input rehash':lambda h,d:d['observation'].update(all_inputs_reread_unchanged=False),
 'wrong root archive session':lambda h,d:d['observation'].update(actual_tool_session=42729),
 'boolean root exit':lambda h,d:d['observation'].update(actual_tool_exit_code=False),
 'root compiler authority':lambda h,d:d['observation'].update(compiler_launch_authorized=True),
 'root receipt pin omitted':lambda h,d:d['observation']['checked_files'].pop(receipt_ref['path']),
 'wrong collection session':lambda h,d:d['collection'].update(session_id=42729),
 'nonterminal collection':lambda h,d:d['collection']['tool_result'].update(exit_code=None),
 'terminal output mismatch':lambda h,d:d['collection']['tool_result'].update(output='{}'),
 'missing archive receipt':lambda h,d:d['outcome'].update(receipt_refs=[]),
 'archive source substituted':lambda h,d:d['outcome']['source'].update(sha256='d'*64),
 'archive recipe substituted':lambda h,d:d['outcome']['recipe'].update(sha256='d'*64),
 'receipt failed':lambda h,d:d['receipt'].update(exit_code=1,status='command_failed'),
 'receipt parent omitted':lambda h,d:d['receipt']['leader'].update(ppid=0),
 'receipt parent differs':lambda h,d:d['receipt']['leader'].update(ppid=46298),
 'boolean receipt parent':lambda h,d:d['receipt']['leader'].update(ppid=True),
 'outcome runner control omitted':lambda h,d:d['outcome'].update(control_pids=[46296]),
 'raw runner start changed':lambda h,d:d['outcome']['runner_identity'].update(start_ticks=1),
 'raw runner parent changed':lambda h,d:d['outcome']['runner_identity'].update(ppid=1),
 'new leader omitted':lambda h,d:h['leaders'].pop(),
 'new parent omitted from union':lambda h,d:h['all_known_control_pids'].remove(46299),
 'unknown control inserted':lambda h,d:h['all_known_control_pids'].append(60000),
 'unsorted history union':lambda h,d:h['leaders'].reverse(),
 'history predates root observation':lambda h,d:h.update(recorded_utc='2030-01-01T00:00:05+00:00'),
 'history naive UTC':lambda h,d:h.update(recorded_utc='2030-01-01T00:00:07'),
}
for label,change in mutations.items():check(label,change)
result={'schema':'hol_remaining100_success_portable_outer_history_pure_v1','source':str(source),'counts':counts,'total':sum(counts.values()),
 'cases':labels,'only_fictional_metadata_and_mocked_reads':True,'real_metadata_or_operational_reads':False,'proof_acceptance':False,'full_port_complete':False}
with Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-portable-outer-independent-source-v1/history-final-pure-results.json').open('x') as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'counts':counts,'total':result['total'],'real_metadata_or_operational_reads':False},sort_keys=True))
