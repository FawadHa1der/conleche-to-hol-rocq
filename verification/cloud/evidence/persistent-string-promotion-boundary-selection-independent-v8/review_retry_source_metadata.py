"""Independent bounded metadata/source review; no scan, selected-leaf census or prepare."""
import ast,copy,datetime,hashlib,json,re,shlex,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-boundary-selection-independent-v8'
A=E/'persistent-string-promotion-boundary-selection-v8-draft'
B=E/'persistent-string-promotion-boundary-selection-v7-draft'
L=E/'persistent-string-promotion-boundary-preparation-root-launch-v7'
F=E/'persistent-string-promotion-boundary-preparation-v7'
D=E/'persistent-string-promotion-capture-v7-census-refusal-v1'
RESTORED=E/'persistent-string-promotion-boundary-selection-root-review-v6/review.py'
OLD='f339b4b5da80409383360928742a783b7c1c5010b04aa20a9f7f93c6cbfc2f9d'
HELD=D/'root-selection-review-colliding-source.py';NEW='580877dc857fad4731279903a903574911ef9464bcba49438c838f5859960ad5'
ROOTS={
 'failure':(C/'persistent-string-promotion-boundary-preparation-v7-census-failure-root-disposition-v1.json','153e53053a671d7a7951114246d860364f7560177a40a391d0b34a2219335b10'),
 'held_selection':(C/'persistent-string-promotion-boundary-selection-root-draft-review-v6.json','e0de38303eef9f7a96276b7aac8c0812f2a43172f0e46cd99581b1c60d20b39f'),
 'capture_source':(C/'persistent-string-promotion-boundary-preparation-root-source-review-v6.json','078775d952fa071632fe6af1dcac14b8f7bccc16eb4df89eb7c48c607f8d6376')}
checks=[];pins={};buffers={}
def need(v,m):
 if not v:raise AssertionError(m)
 checks.append(m)
def same(a,b):
 if type(a)is not type(b):return False
 if type(a)is dict:return a.keys()==b.keys() and all(same(a[k],b[k]) for k in a)
 if type(a)is list:return len(a)==len(b) and all(same(x,y)for x,y in zip(a,b))
 return a==b
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(x):return (json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def read(p,h=None):
 p=Path(p);need(p.is_relative_to(C)or(p.is_relative_to(Path('/workspace/.proof-native'))and p.suffix=='.json'),'bounded metadata/source path domain '+str(p))
 if str(p)in buffers:
  if h is not None:need(pins[str(p)]==h,'repeat expected digest '+str(p))
  return buffers[str(p)]
 s=p.lstat();need(stat.S_ISREG(s.st_mode) and s.st_nlink==1 and p.resolve()==p and 0<s.st_size<=16*2**20,'bounded regular metadata '+str(p))
 b=p.read_bytes();t=p.lstat();fields=('st_mode','st_ino','st_dev','st_size','st_nlink','st_mtime_ns','st_ctime_ns')
 need(len(b)==s.st_size and all(getattr(s,k)==getattr(t,k)for k in fields),'stable metadata '+str(p))
 d=sha(b)
 if h is not None:need(d==h,'exact metadata digest '+str(p))
 pins[str(p)]=d;buffers[str(p)]=b;return b
def strict_pairs(pairs):
 d={}
 for k,v in pairs:
  if k in d:raise ValueError('duplicate JSON key')
  d[k]=v
 return d
def doc(p,h=None):return json.loads(read(p,h),object_pairs_hook=strict_pairs)
def ref(p):return {'path':str(p),'sha256':pins[str(p)]}

source=read(A/'assemble.final.py','1ef8cd6b9fa0252e16a1cebe2dcbe1076fbe7efa98cb710eb757b0178573de92')
config=doc(A/'configuration.final.json','8743149d2a7fd32c22356d8bc579d4fdecc9912326c1da2a2f99330847d7b596')
base=doc(B/'boundary-bindings.draft.json','e1a168fdf3ebc5b3cbcef2b9cf6103eeeca3cee4e3ada103fb4262d92fb0f683')
oldhist=doc(B/'history-selection.json','5accba5115bb6312887c6cb6abee330909a296904d0561561f63b3c2f24abf8a')
binding=doc(A/'boundary-bindings.draft.json','901088aa25be4a5260e53135d94b3afce3f78208e9354c1b53ae51fff488e5ac')
history=doc(A/'history-selection.json','999e6049c5150e82ebf307b423ebbb3f2952a6f4d8435b70e16cbea17e0128a3')
closure=doc(A/'incremental-closure.json','5b096461fe63cdc2114adb7b35b8d1f48775a1a350d6c62a27ab0c729d427a11')
rootdocs={k:doc(p,h)for k,(p,h)in ROOTS.items()}
accountref=config['failure_accountability'];account=doc(accountref['path'],accountref['sha256'])
need(accountref=={'path':str(C/'persistent-string-promotion-boundary-preparation-v7-census-failure-independent-review-v1.json'),'sha256':'143aef81c461e097b6f97dd04d0a518b44fd8e624d439b63a09f1c74f59acca0'},'fixed independent accountability')
required={L:('start.json','poll-001.json','tool-terminal-collection.json','command-request.json','issue-request.py','issue-source-derivation.json','issue-tool-return.json','command-read-tool-return.json','resource-observation.json'),F:('declared-input-refs.json','checked-input-refs.json','metadata-capture.json','outcome.json','source-arguments.json'),D:('restoration.json','restoration-tool-return.json','root-selection-review-colliding-source.py','review-failure.py','failure-review-tool-return.json')}
direct={x['path']:x['sha256']for x in config['direct_metadata']}
need(len(config['direct_metadata'])==len(direct)==19 and set(direct)=={str(d/n)for d,names in required.items()for n in names},'exact nine launch plus five failure plus five correction controls')
for p,h in direct.items():read(p,h)
need(len(config['accountability_packet'])==9 and len({x['path']for x in config['accountability_packet']})==9,'nine unique accountability packet descriptors')
for x in config['accountability_packet']:read(x['path'],x['sha256'])
start,poll,col,request=[doc(L/n,direct[str(L/n)])for n in ('start.json','poll-001.json','tool-terminal-collection.json','command-request.json')]
outcome=doc(F/'outcome.json',direct[str(F/'outcome.json')])
need(start['tool']=='exec_command' and start['tool_result']['chunk_id']=='b97134' and start['tool_result']['session_id']==39652 and start['tool_result']['output']=='' and 'exit_code'not in start['tool_result'],'exact retained actual capture start')
need('recorded_utc'not in start,'no invented missing start timestamp')
need(poll['tool']=='write_stdin' and poll['arguments']['session_id']==39652 and poll['arguments']['chars']=='' and poll['tool_result']['chunk_id']=='b4f40a' and type(poll['tool_result']['exit_code'])is int and poll['tool_result']['exit_code']==1 and 'session_id'not in poll['tool_result'],'exact retained terminal failure')
need(same(col['start'],start) and same(col['collections'],[poll]) and same(col['tool_result'],poll['tool_result']) and same(col['arguments'],poll['arguments']) and col['session_id']==39652 and col['direct_tool_terminal_collected']is True,'exact full collection embeds unchanged start and sole terminal poll')
need(same(request['arguments'],start['arguments']) and request['tool']==start['tool'],'executed request exactly retained')
need(poll['tool_result']['output'].encode()==read(F/'outcome.json'),'terminal stdout exactly retained outcome bytes')
need(outcome['error']=={'type':'ValueError','message':'exact selected input byte census'},'exact preflight census refusal')
for k in ('captured_input_bytes','captured_input_count','second_full_read_count','final_identity_check_count'):
 need(type(outcome[k])is int and outcome[k]==0,'zero actual counter '+k)
for k in ('full_production_prepare_returned','fixed_outputs_complete','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'):
 need(outcome[k]is False,'actual nonauthority '+k)
need(outcome['failure_observation']is None,'preflight refusal precedes selected read observation')
for name,r in outcome['files'].items():need(r==ref(Path(r['path'])),'retained outcome file descriptor '+name)
need(set(outcome['files'])=={'checked_input_refs','declared_input_refs','metadata_capture','source_arguments'},'failure creates only four bounded control records')
declared=doc(F/'declared-input-refs.json');need(same(declared,base['input_refs']) and len(declared)==7570,'declared failed map exactly original7570')
need(doc(F/'checked-input-refs.json')=={},'failed checked map empty')
args=doc(F/'source-arguments.json');need(same(args['argv'],outcome['source_arguments']),'source argument record and outcome identical')
metarows=doc(F/'metadata-capture.json');need(len(metarows)==6,'six preflight bootstrap metadata observations only')
for row in metarows:
 need(row['completed']is True and row['error']is None and row['expected_sha256']==row['observed_sha256'],'complete exact bootstrap source/metadata observation '+row['path'])
 read(row['path'],row['expected_sha256'])
 need(len(buffers[row['path']])==row['bytes_observed']==row['identity']['size'],'bootstrap byte declarations '+row['path'])
need(args['source']=={'path':args['argv'][0],'sha256':args['argv'][1]} and args['source']=={'path':metarows[0]['path'],'sha256':metarows[0]['expected_sha256']},'bootstrap source identity joins arguments and metadata')
activation=doc(outcome['root_request']['path'],outcome['root_request']['sha256'])
need(outcome['root_request']==request['root_request'] and args['argv'][2]==outcome['root_request']['sha256'],'root request joins actual command and source arguments')
need(activation['binding']==ref(B/'boundary-bindings.draft.json'),'failed activation exact original binding')
command=shlex.split(start['arguments']['cmd']);need(command[-4:]==[args['argv'][0],args['argv'][1],args['argv'][1],args['argv'][2]],'source bootstrap argument tail matches recorded argv')
readreturn=doc(L/'command-read-tool-return.json');need(readreturn['exit_code']==0 and readreturn['chunk_id']=='7a49e3' and same(json.loads(readreturn['output']),request),'retained command read return exact request')
issue=doc(L/'issue-tool-return.json');issued=json.loads(issue['tool_result']['output'])
need(issue['tool_result']['chunk_id']=='f22f08' and issue['tool_result']['exit_code']==0,'retained request issuance terminal')
need(issued['resource']==doc(L/'resource-observation.json'),'issued resource observation matches retained control')
restoration=doc(D/'restoration.json');restreturn=doc(D/'restoration-tool-return.json')
need(restreturn['tool_result']['chunk_id']=='ba495c' and restreturn['tool_result']['exit_code']==0 and same(json.loads(restreturn['tool_result']['output']),restoration),'exact successful restoration raw return')
need(restoration['restored_path']==str(RESTORED) and restoration['restored_sha256']==OLD and restoration['restored_bytes']==6075,'exact restored original descriptor')
need(restoration['preserved_new_source']=={'path':str(HELD),'sha256':NEW,'bytes':8828},'exact separately preserved collision descriptor')
read(RESTORED,OLD);read(HELD,NEW)
need(len(buffers[str(RESTORED)])==6075 and len(buffers[str(HELD)])==8828,'bounded source bytes verify restoration and retained replacement')
need(8828-6075==restoration['observed_stat_bytes_after_overwrite']-restoration['failed_expected_stat_bytes']==2753,'reported census drift exactly source byte difference')
need(rootdocs['held_selection']['checked_files'][str(RESTORED)]==NEW and base['input_refs'][str(RESTORED)]==OLD,'held review conflict exact and confined to historical descriptor')
failret=doc(D/'failure-review-tool-return.json');tr=failret.get('tool_result',failret)
need(tr['chunk_id']=='76f8ad' and tr['exit_code']==0,'root failure/correction actual terminal retained')
need(rootdocs['failure']['superseded_review_not_authority_for_new_admission']is True,'old e0de no new admission authority')

# Prove control flow from exact reviewed prepare source without importing it.
prep=ast.parse(buffers[args['source']['path']]);main=next(n for n in prep.body if isinstance(n,ast.FunctionDef)and n.name=='main')
preflight=next(n for n in prep.body if isinstance(n,ast.FunctionDef)and n.name=='preflight')
precall=[n for n in ast.walk(main)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='preflight']
fullcall=[n for n in ast.walk(main)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='full_prepare']
need(len(precall)==len(fullcall)==1 and precall[0].lineno<fullcall[0].lineno,'preflight dominates only full production prepare call')
need(any(isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='need'and len(n.args)==2 and isinstance(n.args[1],ast.Constant)and n.args[1].value=='exact selected input byte census'for n in ast.walk(preflight)),'retained failure message originates exact preflight check')
need(not any(isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id in ('read_leaf','full_prepare')for n in ast.walk(preflight)),'preflight contains no selected content capture or preparation')

# Independent explicit union; never recursively follows declared maps.
expected=dict(base['input_refs']);redirects=[]
def add(p,h,origin):
 q=str(HELD)if(p,h)==(str(RESTORED),NEW)else p
 if q!=p:redirects.append({'from':p,'to':q,'sha256':h,'declared_by':origin})
 need(q not in expected or expected[q]==h,'no physical descriptor conflict '+q)
 expected[q]=h
 return q
maps=[(str(ROOTS[k][0]),rootdocs[k]['checked_files'])for k in ROOTS]+[(accountref['path'],account['checked_files'])]
extras={str(B/'boundary-bindings.draft.json'):pins[str(B/'boundary-bindings.draft.json')],str(B/'history-selection.json'):pins[str(B/'history-selection.json')],**{str(p):h for p,h in ROOTS.values()},accountref['path']:accountref['sha256']}
for x in config['direct_metadata']+config['accountability_packet']:extras[x['path']]=x['sha256']
maps.append(('explicit actual control metadata',extras))
for origin,items in maps:
 for p,h in items.items():read(add(p,h,origin),h)
need(len(expected)==7719 and len(expected)-len(base['input_refs'])==149,'exact7719 selection and149 additive metadata leaves')
need(same(binding['input_refs'],dict(sorted(expected.items()))),'independently reconstructed full physical pin union')
need(all(binding['input_refs'][p]==h for p,h in base['input_refs'].items()),'all original7570 physical pins exactly conserved')
need(set(binding)==set(base) and all(same(binding[k],base[k])for k in base if k not in ('recorded_utc','input_refs')),'only binding timestamp and input map changed')
need(binding['recorded_utc']!=base['recorded_utc'],'successor binding timestamp is new')
need(same(closure['historical_pair_projections'],redirects),'exact recorded projection occurrences and provenance')
need({(x['from'],x['to'],x['sha256'])for x in redirects}=={(str(RESTORED),str(HELD),NEW)},'only exact historical helper projection')
addition={p:h for p,h in expected.items()if p not in base['input_refs']}
need(same(closure['added_input_refs'],dict(sorted(addition.items()))),'exact additive closure map')
need(all(p in pins and pins[p]==h for p,h in addition.items()),'all149 additions bounded source or metadata rehashed')
need(same(closure['direct_metadata'],config['direct_metadata']) and same(closure['accountability_packet'],config['accountability_packet']),'complete direct controls and accountability packet conserved')
expectedhist=copy.deepcopy(oldhist);expectedhist['binding']=ref(A/'boundary-bindings.draft.json');expectedhist['checked_metadata_files'][str(A/'boundary-bindings.draft.json')]=pins[str(A/'boundary-bindings.draft.json')]
need(same(history,expectedhist),'companion changes only binding and added binding metadata pin')
need(history['leader_count']==467 and len(history['control_pids'])==42 and len(binding['post_disposition_jobs'])==7,'467 leaders42 controls7 ordinary jobs unchanged')
need([x['session_id']for x in binding['post_disposition_jobs']]==[72360,87689,35992,None,46479,73700,64642],'ordinary session chronology and null unchanged')
need(39652 not in history['post_disposition_sessions'],'failed capture not invented ordinary history session')
for n in ('preparation-result.json','post-disposition-history.json','root-one-shot-gate.json'):
 need(str(E/'persistent-string-promotion-boundary-bindings-v6'/n)not in expected,'future prepared output excluded '+n)
statref=closure['stat_census'];stats=doc(statref['path'],statref['sha256']);rows=stats['rows']
need(set(rows)==set(expected) and stats['input_count']==len(expected),'stat declarations exact selected path set')
need(all(type(row['size'])is int and 0<=row['size']<=256*2**20 for row in rows.values()),'declared leaf sizes retain256MiB cap')
need(sum(row['size']for row in rows.values())==stats['total_input_bytes_stat_only']==1666193488,'declared total1666193488')
need(sum(rows[p]['size']for p in base['input_refs'])==1638318523,'declared base stat bytes unchanged')
need(sum(rows[p]['size']for p in addition)==27874965==closure['added_stat_bytes'],'declared149 additions sum27874965 bytes')
need(len(expected)<=8192 and stats['total_input_bytes_stat_only']<=2*2**30,'unchanged8192 and2GiB caps')
need(all(rows[p]['size']==len(buffers[p])for p in addition),'actual bounded addition lengths match stat declarations')
readref=closure['metadata_reads'];ledger=doc(readref['path'],readref['sha256']);logged=ledger['checked_metadata_files']
expectedreads={str(B/'boundary-bindings.draft.json'),str(B/'history-selection.json'),str(A/'boundary-bindings.draft.json'),*[str(p)for p,h in ROOTS.values()],accountref['path'],*[x['path']for x in config['direct_metadata']+config['accountability_packet']]}
for origin,items in maps:
 for p,h in items.items():expectedreads.add(str(HELD)if(p,h)==(str(RESTORED),NEW)else p)
need(set(logged)==expectedreads and len(logged)==827,'independent827 metadata-read ledger reconstruction')
need(all(logged[p]=={'sha256':pins[p],'bytes':len(buffers[p])}for p in logged),'every logged metadata digest and size independently verified')
for rec in (base,rootdocs['failure'],account):need(datetime.datetime.fromisoformat(rec['recorded_utc'])<=datetime.datetime.fromisoformat(binding['recorded_utc']),'binding timestamp follows supporting control')

# Execute only extracted pure dictionary/descriptor utilities on fictional mutations.
tree=ast.parse(source);names={'need','sha','encode','same','descriptor','project','merge','validate_failure'}
selected=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in names]
need(len(selected)==len(names),'exact pure helper AST selection')
ns={'hashlib':hashlib,'json':json,'Path':Path,'re':re,'RESTORED':RESTORED,'RESTORED_SHA':OLD,'HELD':HELD,'HELD_SHA':NEW,'ROOTS':ROOTS,'MAX_FILES':8192}
exec(compile(ast.Module(body=selected,type_ignores=[]),str(A/'assemble.final.py'),'exec',dont_inherit=True,optimize=0),ns)
fixturechecks=[]
def test(label,call,reject=False):
 try:call()
 except (ValueError,KeyError,TypeError):
  if not reject:raise
 else:
  if reject:raise AssertionError('fixture accepted '+label)
 fixturechecks.append(label)
test('actual failure metadata accepted',lambda:ns['validate_failure'](rootdocs['failure']))
for key in ('actual_full_preparation_accepted','actual_prepare_called','ordinary_proof_or_audit_job_created','proof_sources_modified','selected_payload_hashes_reverified','current_process_absence_observed','proof_acceptance','full_port_complete','gate_issued','compiler_launch_authorized'):
 d=copy.deepcopy(rootdocs['failure']);d[key]=True;test('reject widened '+key,lambda d=d:ns['validate_failure'](d),True)
for key,value in (('tool_session',True),('tool_terminal_exit_code',True),('payload_read_count',False),('superseded_review_not_authority_for_new_admission',False)):
 d=copy.deepcopy(rootdocs['failure']);d[key]=value;test('reject altered '+key,lambda d=d:ns['validate_failure'](d),True)
for p,h,out in ((str(RESTORED),NEW,str(HELD)),(str(RESTORED),OLD,str(RESTORED)),(str(HELD),NEW,str(HELD)),('/workspace/unrelated.py',NEW,'/workspace/unrelated.py')):
 test('exact projection '+p+h[:8],lambda p=p,h=h,out=out:need(ns['project'](p,h)==out,'fictional exact projection'))
test('merge retains restored and redirects held',lambda:need(ns['merge']({str(RESTORED):OLD},[('fictional',{str(RESTORED):NEW})])[0]=={str(RESTORED):OLD,str(HELD):NEW},'fictional merge two exact physical sources'))
test('merge rejects arbitrary same-path digest conflict',lambda:ns['merge']({str(RESTORED):OLD},[('fictional',{str(RESTORED):'a'*64})]),True)
test('merge rejects file cap overflow',lambda:ns['merge']({},[('fictional',{f'/workspace/fictional/{i}.json':'a'*64 for i in range(8193)})]),True)
test('descriptor rejects relative path',lambda:ns['descriptor']('relative.json','a'*64),True)
test('descriptor rejects traversal',lambda:ns['descriptor']('/workspace/../other.json','a'*64),True)
need(len(fixturechecks)==24,'24 independent pure source fixtures')

result={'schema':'persistent_string_promotion_boundary_selection_v8_independent_source_metadata_review_v1','reviewer':'history_union_peer','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'source_and_metadata_review_passed':True,'final_frozen_packet_review_passed':False,'blocking_findings':[],
 'pending':['Author final manifest/freeze and complete successful assembly tool-return binding.'],
 'source':ref(A/'assemble.final.py'),'configuration':ref(A/'configuration.final.json'),'binding':ref(A/'boundary-bindings.draft.json'),'history_selection':ref(A/'history-selection.json'),'incremental_closure':ref(A/'incremental-closure.json'),
 'checked_files':dict(sorted(pins.items())),'check_count':len(checks),'checks':checks,'pure_fixture_count':len(fixturechecks),'pure_fixtures':fixturechecks,
 'original_input_count':7570,'input_count':7719,'added_count':149,'total_stat_bytes_declared':1666193488,'metadata_read_ledger_count':827,
 'ordinary_jobs':7,'leaders':467,'controls':42,'failed_capture_session':39652,'failed_capture_terminal_exit':1,'failed_selected_payload_read_count':0,'failed_bootstrap_metadata_observations':6,
 'required_direct_control_inputs':direct,'required_accountability_packet':config['accountability_packet'],'required_checked_map_roots':{k:{'path':str(p),'sha256':h}for k,(p,h)in ROOTS.items()},
 'failure_accountability':accountref,'historical_projection':{'from':str(RESTORED),'sha256':NEW,'to':str(HELD)},
 'historical_failure_records_preserved':True,'ordinary_history_increment_required':False,'base7570_pins_unchanged':True,'prepared_history_timestamp_must_follow_new_binding':True,
 'limits':{'files':8192,'leaf_bytes':256*2**20,'total_bytes':2*2**30,'metadata_read_bytes':16*2**20},
 'scope_notes':['Retained failure control metadata and exact tool returns were joined; no missing start timestamp was invented.','All149 new selected leaves are bounded source/metadata; original7570 entries are preserved as labels. No recursive archive/inventory/payload expansion.','Original stat total and successor stat rows are retained declarations reviewed arithmetically, not a fresh physical census by this agent.','Root current_stat_census_matches_original is preserved as its historical claim; this review makes no current process absence or selected-payload equality claim.','Twenty-four fixtures execute extracted pure utility definitions only; no full source module, build, census, preparation or production main was invoked.'],
 'full_selected_leaf_census_performed':False,'selected_payload_contents_read':False,'actual_prepare_executed':False,'current_process_absence_observed':False,'physical_validator_modified':False,'compiler_launch_authorized':False,'gate_issued':False,'proof_acceptance':False,'full_port_complete':False}
b=enc(result)
with (H/'source-metadata-review.json').open('xb')as f:f.write(b)
print(json.dumps({'review':{'path':str(H/'source-metadata-review.json'),'sha256':sha(b)},'checked_files':len(pins),'checks':len(checks),'pure_fixtures':len(fixturechecks),'input_count':len(expected),'added_count':len(addition),'source_and_metadata_review_passed':True,'full_port_complete':False},sort_keys=True))
