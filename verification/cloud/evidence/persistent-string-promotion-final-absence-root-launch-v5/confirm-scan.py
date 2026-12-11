"""Root retained-terminal/raw-scan verification; never performs a new scan."""
import argparse,ast,datetime,hashlib,json,math,shlex
p=argparse.ArgumentParser();p.add_argument("--activation-sha256",required=True);args=p.parse_args()
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
O=E/'persistent-string-promotion-final-absence-root-launch-v5';A=E/'persistent-string-promotion-final-absence-v5';H=E/'persistent-string-promotion-final-absence-source-v4';checked={}
def read(p,d=None):
    p=Path(p);b=p.read_bytes();s=hashlib.sha256(b).hexdigest();assert d is None or s==d,(str(p),s,d);checked[str(p)]=s;return b
def doc(p,d=None):return json.loads(read(p,d))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def canon(x):return json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False)
source=read(H/'collector.py','cecf77a5c19514a657fbd269d818f19d56fd7393510bebd78595c3dc68541b20');col={'__name__':'_root_retained_scan_review','__file__':str(H/'collector.py')};exec(compile(source,str(H/'collector.py'),'exec'),col)
outer,h,recovery,legacy=col['load_sources']()
for p,d in col['SOURCE_PINS'].items():read(p,d)
outcome=doc(A/'outcome.json');collection=doc(O/'tool-terminal-collection.json')
template=doc(H/'command-template.json','735fec1aaa29ec4b9671650577a9151a67652931c3706b7f127239c1966fd8bb')
activation=doc(col['ACTIVATION'],args.activation_sha256)
argv=list(template['argv']);assert len(argv)==9 and argv[-1]is None;argv[-1]=checked[str(col['ACTIVATION'])]
post=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py';b=read(post,'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3')
names=set('require canon same strict_json integer utc no_acceptance validate_collection'.split());nodes=[n for n in ast.parse(b).body if isinstance(n,ast.FunctionDef)and n.name in names];assert {n.name for n in nodes}==names
ns={'ROOT':str(R),'json':json,'math':math,'datetime':datetime,'shlex':shlex};exec(compile(ast.Module(body=nodes,type_ignores=[]),str(post),'exec'),ns)
assert collection['schema']=='persistent_string_promotion_final_absence_actual_tool_terminal_collection_v1'
adapted=dict(collection);adapted['schema']='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1';ns['validate_collection'](adapted,argv,outcome)
assert canon(collection['start'])==canon(doc(O/'start.json')) and canon(collection['start']['arguments'])==canon(doc(O/'command-request.json')['arguments'])
assert collection['session_id']is None and collection['collections']==[]
fields='schema issuer started_utc finished_utc source root_activation prepared_result status raw_scan_available raw_scan files absence_validated actual_preparation_revalidated command_child_spawned compiler_launch_authorized proof_acceptance full_port_complete error traceback'
assert set(outcome)==set(fields.split()) and outcome['status']=='absence_validated_not_proof_accepted'
assert outcome['raw_scan_available']is True and outcome['absence_validated']is True and outcome['error']is None and outcome['traceback']is None
assert all(outcome[k]is False for k in ('actual_preparation_revalidated','command_child_spawned','compiler_launch_authorized','proof_acceptance','full_port_complete'))
assert outcome['source']==ref(H/'collector.py') and outcome['root_activation']==ref(col['ACTIVATION'])
prepared=doc(col['PREPARED'],'c7bbfc09fd9b42119ba50161554c7cafafac150a2997e9f8f58f4064170e33b6')
assert outcome['prepared_result']==ref(col['PREPARED'])
col['validate_activation'](activation,checked[str(H/'collector.py')],read,h['strict_json'],recovery,recovery['utc'](outcome['started_utc']))
col['validate_prepared'](prepared,h,recovery,legacy)
raw=doc(A/'raw-scan.json');absence=doc(A/'root-one-shot-absence.json')
assert outcome['files']=={'raw_scan':ref(A/'raw-scan.json'),'absence':ref(A/'root-one-shot-absence.json')}
assert canon(outcome['raw_scan'])==canon(raw)
assert set(raw)==set('started_utc finished_utc groups observations members errors disappeared'.split())
for row in raw['observations']:assert canon(h['parse_fresh_proc_stat'](str(row['pid']),row['raw_stat']))==canon(row)
expected={**raw,'schema':col['ABSENCE_SCHEMA'],'issuer':'root','leaders':prepared['leaders'],'required_absent_pids':prepared['required_absent_pids'],'proof_acceptance':False,'full_port_complete':False}
assert canon(absence)==canon(expected)
recovery['validate_absence'](absence,prepared['leaders'],prepared['required_absent_pids'],recovery['utc'](prepared['latest_history_utc']),recovery['utc'](outcome['finished_utc']),legacy,col['ABSENCE_SCHEMA'])
prep=doc(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json','3361ae194c096e688605d21829079f1056d663134830f6be52885636fb7b9cb1')
times=[prep['recorded_utc'],activation['issued_utc'],outcome['started_utc'],raw['started_utc'],raw['finished_utc'],outcome['finished_utc'],collection['recorded_utc']]
assert all(ns['utc'](a)<=ns['utc'](b)for a,b in zip(times,times[1:]))
read(Path(__file__))
record={'schema':'persistent_string_promotion_final_absence_root_actual_terminal_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':dict(sorted(checked.items())),'actual_tool_terminal_collected':True,'actual_tool_session':None,'actual_tool_terminal_exit_code':0,'full_actual_collection_verified':True,'strict_raw_absence_reparsed':True,'group_count':len(raw['groups']),'control_pid_count':len(prepared['required_absent_pids']),'raw_observation_count':len(raw['observations']),'final_absence':ref(A/'root-one-shot-absence.json'),'tool_terminal_collection':ref(O/'tool-terminal-collection.json'),'new_scan_performed_by_metadata_helper':False,'independent_actual_boundary_accepted':False,'gate_issued':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-final-absence-root-actual-terminal-review-v2.json';b=(json.dumps(record,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();p.open('xb').write(b)
print(json.dumps({'root_review':{'path':str(p),'sha256':hashlib.sha256(b).hexdigest()},'checked_files':len(checked),'absence':record['final_absence'],'collection':record['tool_terminal_collection'],'group_count':record['group_count'],'control_pid_count':record['control_pid_count'],'full_port_complete':False}))
