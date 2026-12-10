"""Fictional append-order witness; reads only pinned source, never actual preparation."""
import hashlib
import json
from pathlib import Path
import datetime

ROOT=Path('/workspace/conleche-to-hol-rocq')
SOURCE=ROOT/'verification/cloud/evidence/persistent-string-promotion-final-absence-source-v1/collector.py'
raw=SOURCE.read_bytes();assert hashlib.sha256(raw).hexdigest()=='ef05c85a8b796618abbb73b77996f9bfccf52c421c97672cf5be731dedb05482'
C={'__name__':'_independent_source_order_witness'}
exec(compile(raw,str(SOURCE),'exec',dont_inherit=True,optimize=0),C)
outer,h,recovery,legacy=C['load_sources']()
# These are invented complete leader records. The small later PIDs model the
# source protocol's append order, not an actual runtime evidence read.
def leader(pid):return dict(pid=pid,pgrp=pid,ppid=999,rss_bytes=0,start_ticks=pid,state='S')
leaders=[leader(200000+i)for i in range(234)]+[leader(46300),leader(55349)]
pids=list(range(90000,90020))
history={'fictional_append_order_fixture':True,'proof_acceptance':False,'full_port_complete':False}
hr=(json.dumps(history,indent=2,sort_keys=True)+'\n').encode();hs=hashlib.sha256(hr).hexdigest()
prepared={'schema':'persistent_string_promotion_v8_boundary_preparation_v1','history':history,
 'history_ref':{'path':str(C['HISTORY']),'sha256':hs},'complete_input_refs':{str(C['HISTORY']):hs},
 'leaders':leaders,'required_absent_pids':pids,'latest_history_utc':'2035-01-01T00:00:00+00:00',
 'post_disposition_sessions':[72360,87689],'archive_representation':{'fictional':True},
 'physical_identity_or_current_absence_observed':False,'gate_issued':False,'compiler_launch_authorized':False,
 'proof_acceptance':False,'full_port_complete':False}
fields=['0']*50;fields[0]='S';fields[1]='0';fields[2]='1';fields[3]='1';fields[19]='1'
row=h['parse_fresh_proc_stat']('1','1 (fictional) '+' '.join(fields)+'\n')
absence={'schema':C['ABSENCE_SCHEMA'],'issuer':'root','started_utc':'2035-01-01T00:00:01+00:00',
 'finished_utc':'2035-01-01T00:00:02+00:00','leaders':leaders,'groups':sorted(x['pgrp']for x in leaders),
 'required_absent_pids':pids,'observations':[row],'members':[],'errors':[],'disappeared':[],
 'proof_acceptance':False,'full_port_complete':False}
assert len(leaders)==236 and len({x['pgrp']for x in leaders})==236 and len(pids)==20
assert leaders!=sorted(leaders,key=h['identity_key'])
legacy['exact_leaders'](leaders,leaders)
recovery['validate_absence'](absence,leaders,pids,recovery['utc'](prepared['latest_history_utc']),
 recovery['utc']('2035-01-01T00:00:03+00:00'),legacy,C['ABSENCE_SCHEMA'])
try:C['validate_prepared'](prepared,h,recovery,legacy)
except ValueError as error:
 assert str(error)=='canonical unique prepared groups'
 rejection=str(error)
else:raise AssertionError('V1 ordering blocker did not reproduce')
sorted_prepared=dict(prepared,leaders=sorted(leaders,key=h['identity_key']))
C['validate_prepared'](sorted_prepared,h,recovery,legacy)
print(json.dumps({'schema':'persistent_string_promotion_final_absence_append_order_witness_v1',
 'source':{'path':str(SOURCE),'sha256':hashlib.sha256(raw).hexdigest()},
 'fictional_complete_leader_count':len(leaders),'fictional_control_count':len(pids),
 'unchanged_V8_absence_accepts_full_append_order_vector':True,
 'collector_V1_rejects_same_vector':True,'collector_V1_error':rejection,
 'only_sorting_fictional_prepared_vector_changes_collector_outcome':True,
 'actual_prepared_vector_must_not_be_reordered_to_hide_source_mismatch':True,
 'actual_preparation_or_process_records_read':False,'actual_scan_called':False,
 'source_review_passed':False,'proof_acceptance':False,'full_port_complete':False},indent=2,sort_keys=True))
