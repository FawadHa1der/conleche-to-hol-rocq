"""Two-constant source successor and retained pre-command failure review. No operational calls."""
import ast,copy,datetime,hashlib,json,re,shlex
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
OLD=E/'hol-remaining100-success-portable-outer-source-v1'
NEW=E/'hol-remaining100-success-portable-outer-source-v2'
P=E/'hol-remaining100-success-portable-outer-independent-source-v2'
OLD_SHA='dfd0c858460f8e733dcf13953a931dbe94e0fb1e6768116646aee34c11dce0f0'
NEW_SHA='cb31fb0263a0e8b24e2d5c65227a7de9fbbfea5a42636210b41889c73c829780'
F=C/'hol-remaining100-success-portable-precommand-failure-root-disposition-v1.json'
PINS={str(F):'0d51437458dcaac9fc725394d619c015a733748625338677c6e8bb7ab2ee7e67',
str(OLD/'launcher.py'):OLD_SHA,str(NEW/'launcher.py'):NEW_SHA,
str(NEW/'root-disposition-template.json'):'ff633cdbddbb293eee8d8b4b06627c5eddbf5220868634bc081de8c9268712ec',
str(NEW/'outer-command-template.json'):'7c648505dafa0c0af7b739eb85077069f4e5f73f6b4fd2e31aa402d0cc4ae72e',
str(C/'hol-remaining100-success-portable-outer-independent-source-review-v1.json'):'65f4897258e8c0ba5f29cb94cbed78af0fcc776ea12348f950f05d7f6940de56'}
cache={}
def read(p,d):
 b=Path(p).read_bytes();assert len(b)<8*2**20 and hashlib.sha256(b).hexdigest()==d,p;cache[str(p)]=b;return b
for p,d in list(PINS.items()):read(p,d)
failure=json.loads(cache[str(F)]);assert len(failure['checked_files'])==11
for p,d in failure['checked_files'].items():
 assert p not in PINS or PINS[p]==d
 PINS[p]=d;read(p,d)
cases=[]
def check(name,value,kind='structural'):
 assert value,name;cases.append({'kind':kind,'name':name})
old=cache[str(OLD/'launcher.py')].decode();new=cache[str(NEW/'launcher.py')].decode()
replacements=[("SELF = E / 'hol-remaining100-success-portable-outer-source-v1/launcher.py'","SELF = E / 'hol-remaining100-success-portable-outer-source-v2/launcher.py'"),
("REVIEW = C / 'hol-remaining100-success-portable-outer-root-disposition-v1.json'","REVIEW = C / 'hol-remaining100-success-portable-outer-root-disposition-v2.json'")]
expected=old
for before,after in replacements:
 check('unique literal '+before.split(' = ')[0],expected.count(before)==1)
 expected=expected.replace(before,after)
check('only exact two literal replacements',expected==new)
ot=ast.parse(old);nt=ast.parse(new)
olddefs={n.name:ast.dump(n,include_attributes=False) for n in ot.body if isinstance(n,ast.FunctionDef)}
newdefs={n.name:ast.dump(n,include_attributes=False) for n in nt.body if isinstance(n,ast.FunctionDef)}
check('exact17 function set',len(olddefs)==len(newdefs)==17 and olddefs.keys()==newdefs.keys())
for n in olddefs:check('unchanged function '+n,olddefs[n]==newdefs[n])
def normalized(tree):
 t=copy.deepcopy(tree)
 for n in t.body:
  if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in ('SELF','REVIEW'):n.value=ast.Constant(value='<only two permitted path changes>')
 return ast.dump(t,include_attributes=False)
check('all remaining module AST unchanged',normalized(ot)==normalized(nt))
def scope(tree):
 ns={'Path':Path,'re':re}
 nodes=[n for n in tree.body if isinstance(n,ast.Assign) or isinstance(n,ast.FunctionDef) and n.name in ('require','validate_disposition')]
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure-source-disposition>','exec'),ns)
 return ns
ns=scope(nt);oldns=scope(ot)
template=json.loads(cache[str(NEW/'root-disposition-template.json')]);oldtemplate=json.loads(cache[str(OLD/'root-disposition-template.json')])
mandatory={str(ns[k]):(NEW_SHA if k=='SELF' else ns[k+'_SHA']) for k in ('SELF','RECIPE','WORKER','GUARD','RUNNER','ABSENCE','ROOT_ACCEPTANCE','HISTORY','ARCHIVE_OBSERVATION')}
check('exact required9 pins',len(mandatory)==9)
check('all9 required pins present',all(template['checked_files'].get(p)==d for p,d in mandatory.items()))
check('all9 V1 template pins retained',len(oldtemplate['checked_files'])==9 and all(template['checked_files'].get(p)==d for p,d in oldtemplate['checked_files'].items()))
check('exact10 template pin union',template['checked_files']=={**oldtemplate['checked_files'],str(NEW/'launcher.py'):NEW_SHA})
fields=ast.literal_eval(next(n for n in nt.body if isinstance(n,ast.FunctionDef) and n.name=='validate_disposition').body[0].value).split()
check('closed12 disposition fields',len(fields)==len(template)==12 and set(fields)==set(template))
check('inert activation template',template['issued_utc'] is template['independent_source_review'] is None and all(template[k] is False for k in ('source_review_passed','one_shot','serial_slot_assigned','no_intervening_actual_jobs_since_pinned_history','proof_acceptance','full_port_complete')))
command=json.loads(cache[str(NEW/'outer-command-template.json')]);oldcommand=json.loads(cache[str(OLD/'outer-command-template.json')])
expected_command=copy.deepcopy(oldcommand);expected_command['argv'][5:8]=[str(NEW/'launcher.py'),NEW_SHA,NEW_SHA];expected_command['root_disposition_path']=str(ns['REVIEW'])
check('exact inherited command with new source and review paths',command==expected_command)
check('inert9 argument command',len(command['argv'])==9 and command['argv'][-1] is None and command['execution_authorization'] is False)

now=datetime.datetime(2030,1,1,tzinfo=datetime.timezone.utc)
peer={'source_review_passed':True,'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False}
h={'timestamp':datetime.datetime.fromisoformat,'strict_json':json.loads,'file_bytes':lambda p,d:json.dumps(peer).encode()}
peerref={'path':'/workspace/fictional/outer-peer.json','sha256':'a'*64}
review={**copy.deepcopy(template),'issued_utc':now.isoformat(),'independent_source_review':peerref,
 'source_review_passed':True,'blocking_findings':[],'one_shot':True,'serial_slot_assigned':True,'no_intervening_actual_jobs_since_pinned_history':True}
review['checked_files']={**mandatory,peerref['path']:peerref['sha256']}
def run_case(name,change=None,refuse=False,when=now):
 value=copy.deepcopy(review)
 if change:change(value)
 try:ns['validate_disposition'](value,NEW_SHA,h,when)
 except (ValueError,KeyError,TypeError):assert refuse,name
 else:assert not refuse,name
 cases.append({'kind':'refusal' if refuse else 'positive','name':name})
run_case('complete synthetic9pin activation')
run_case('safe extra immutable V1source pin',lambda v:v['checked_files'].update({str(OLD/'launcher.py'):OLD_SHA}))
run_case('exact120seconds valid',when=now+datetime.timedelta(seconds=120))
for p in mandatory:
 run_case('missing mandatory pin '+p,lambda v,p=p:v['checked_files'].pop(p),True)
 run_case('changed mandatory pin '+p,lambda v,p=p:v['checked_files'].__setitem__(p,'b'*64),True)
for key in fields:run_case('missing closed field '+key,lambda v,key=key:v.pop(key),True)
run_case('extra closed field',lambda v:v.update(unknown=True),True)
run_case('the same three historical pins omitted',lambda v:[v['checked_files'].pop(str(ns[k])) for k in ('ABSENCE','ARCHIVE_OBSERVATION','ROOT_ACCEPTANCE')],True)
run_case('old SELF cannot replace new SELF',lambda v:(v['checked_files'].pop(str(ns['SELF'])),v['checked_files'].update({str(oldns['SELF']):OLD_SHA})),True)
run_case('stale beyond120seconds',refuse=True,when=now+datetime.timedelta(seconds=120,microseconds=1))
for key,value in [('source_review_passed',False),('blocking_findings',['finding']),('proof_acceptance',True),('full_port_complete',True)]:
 original=peer[key];peer[key]=value;run_case('peer failure '+key,refuse=True);peer[key]=original

# Actual retained metadata only; no absence-path, process, resource or archive probe.
def doc(p):return json.loads(cache[str(p)])
act=doc(C/'hol-remaining100-success-portable-outer-root-disposition-v1.json')
request=doc(E/'hol-remaining100-success-portable-actual-tool-request-v1.json')
start=doc(E/'hol-remaining100-success-portable-root-launch-v1/start-collection.json')
terminal=doc(E/'hol-remaining100-success-portable-root-launch-v1/tool-terminal-collection.json')
check('direct failed terminal with no session or polls',terminal['session_id'] is None and terminal['collections']==[] and terminal['tool']=='exec_command' and type(terminal['tool_result']['exit_code']) is int and terminal['tool_result']['exit_code']==1 and 'session_id' not in terminal['tool_result'])
check('exact preserved start terminal request',terminal['start']=={k:start[k] for k in ('tool','arguments','tool_result')} and all(terminal[k]==start[k] for k in ('tool','arguments','tool_result')) and request==terminal['arguments'])
expected_argv=copy.deepcopy(oldcommand['argv']);expected_argv[-1]=PINS[str(C/'hol-remaining100-success-portable-outer-root-disposition-v1.json')]
check('exact failed V1 argv',shlex.split(request['cmd'])==expected_argv and request['workdir']==str(R))
required_old={str(oldns[k]):(OLD_SHA if k=='SELF' else oldns[k+'_SHA']) for k in ('SELF','RECIPE','WORKER','GUARD','RUNNER','ABSENCE','ROOT_ACCEPTANCE','HISTORY','ARCHIVE_OBSERVATION')}
missing={p:d for p,d in required_old.items() if act['checked_files'].get(p)!=d}
check('exact three failed activation omissions',missing==failure['missing_required_pins'] and len(missing)==3)
try:oldns['validate_disposition'](act,OLD_SHA,h,datetime.datetime.fromisoformat(act['issued_utc']))
except ValueError as exc:check('actual metadata reproduces pin refusal purely',str(exc)=='source disposition pins differ')
else:raise AssertionError('failed activation unexpectedly validates')
main=next(n for n in ot.body if isinstance(n,ast.FunctionDef) and n.name=='main')
calls=[n for n in ast.walk(main) if isinstance(n,ast.Call)]
first_validation=min(n.lineno for n in calls if isinstance(n.func,ast.Name) and n.func.id=='validate_disposition')
mkdir=min(n.lineno for n in calls if isinstance(n.func,ast.Attribute) and n.func.attr=='mkdir')
popen=min(n.lineno for n in calls if isinstance(n.func,ast.Attribute) and n.func.attr=='Popen')
output=terminal['tool_result']['output']
check('source-ordered precommand refusal',first_validation==failure['trace_source_line']==320 and first_validation<mkdir<popen and ', line 320, in main' in output and output.endswith('ValueError: source disposition pins differ\n'))
check('retained failure has no child or repaired gap claim',failure['archive_decoder_started'] is failure['command_child_spawned'] is failure['receipt_created'] is failure['process_or_resource_scan_performed'] is failure['proof_acceptance'] is failure['full_port_complete'] is False and failure['actual_archive_history_unchanged_since72360'] is True)
for p,d in PINS.items():read(p,d)
counts={kind:sum(row['kind']==kind for row in cases) for kind in ('structural','positive','refusal')}
result={'schema':'hol_remaining100_success_portable_outer_narrow_independent_checks_v2','source':{'path':str(NEW/'launcher.py'),'sha256':NEW_SHA},
 'counts':counts,'total':len(cases),'cases':cases,'checked_files':PINS,'root_failure_disposition':{'path':str(F),'sha256':PINS[str(F)]},
 'actual_retained_failure_metadata_reviewed':True,'actual_operational_execution':False,'live_absence_or_resource_probe':False,
 'root_absent_destination_claim_independently_probed':False,'proof_acceptance':False,'full_port_complete':False}
with (P/'narrow-results.json').open('x') as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'counts':counts,'total':len(cases),'actual_operational_execution':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
