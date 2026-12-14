"""Pure verifier of supplied immutable capture metadata. No filesystem access."""
import ast,collections,copy,datetime,hashlib,json,math,re,shlex,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
A=E/'persistent-string-promotion-boundary-preparation-v10';L=E/'persistent-string-promotion-boundary-preparation-root-launch-v10';D=E/'persistent-string-promotion-boundary-bindings-v10';H=E/'persistent-string-promotion-boundary-preparation-source-v9';S=E/'persistent-string-promotion-boundary-selection-v10-draft'
PYTHON='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
FIXED={'/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py': '35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py': '5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-acceptance-contract-v10.json': 'b811e0ca6ca182092d81272980556cac3d55af91af7149547f7adb726a5d5b46', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-root-launch-v10/confirm-preparation.py': '7bd9e63cbd564c6855c62ec3f1df3f1c8ad97ccac0643b6ec592ffa052b528c3', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-root-launch-v10/issue-request.py': '90a6a3fcc5ab86762928af4f8944381f5f4782e12da831bf7ac52c78f5a13396', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-source-v9/acceptance/confirm-preparation.candidate.py': '7bd9e63cbd564c6855c62ec3f1df3f1c8ad97ccac0643b6ec592ffa052b528c3', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-source-v9/command-template.json': 'be371b1bd1d8ddefedbb1b445fa3e5edcaaa81e64939674925f93f3ed9ee99bc', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-source-v9/prepare.py': '925277ef910d02dfdeb7f1d8ebb01ad23ad807d52c6aea8c870a91a926e8bbd8', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-source-v9/root-request-template.json': '3afd315c77c0401671d6c3172b626b63df987f4ddb909f9394009d3f43f19bb4', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-source-v9/terminal-collection-contract.json': '6f943562db81e770b700b3d7fb78570cd3b24d294d0fea9d4a8ed24fe05053a5', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v10-draft/boundary-bindings.draft.json': '7c89eb72c6d14d871fa3756b2d83594adf2ba1f0fa33ee58b042acfafe47721f', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v10-draft/capture-concrete-independent-v1/review.json': '633c4cf6ea213d9dfbe5f26c2c413aad771fa4d2505b8be05aeba6993a67f5cb', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v10-draft/history-selection.json': '43c0b071fc38fae02af18a60c8647ccf8656876e731bab831b46bc3a2e6dfbbc', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-historical-representation-summary-source-v1/summary_contract.py': '016d30d8b3769ffb3e23ef0d97faa4b4f91880ac1a1aa70bbd5a6944fae68277', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json': 'de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43', '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-boundary-builder-root-source-review-v8.json': 'aba1a9306377b4ca93ca66ad98700e3af75688d872bf1d4377a90688fd625188', '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-boundary-preparation-root-source-review-v9.json': '5d7683c660f93f8f42856ea53bc4082c1e47d9e521030b118529e2e750ff9d8b', '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-v13-capture-issuer-root-source-review-v1.json': 'c4d8e53d08e8cee9020235ae26a93174d120255931d9e1000465e4d7fafd7b25'}
ANCHOR_PATHS={'root_acceptance':str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v8.json'),'capture_collection':str(L/'tool-terminal-collection.json'),'capture_outcome':str(A/'outcome.json'),'confirmer_collection':str(L/'acceptance-tool-terminal-collection.json'),'issuer_return':str(L/'issue-tool-return.json'),'quiescence':str(L/'writer-quiescence.json')}
BIG_PATHS={str(A/'input-inventory.json'),str(A/'first-pass.jsonl'),str(A/'second-pass.jsonl'),str(D/'preparation-result.json')}
CONFIRMER_SCHEMA='persistent_string_promotion_boundary_preparation_confirmer_actual_tool_terminal_collection_v1'

def descriptor(value):
 if type(value)is not dict or set(value)!={'path','sha256'}:raise ValueError('closed metadata descriptor')
 p,h=value['path'],value['sha256']
 if type(p)is not str or str(Path(p))!=p or not p.startswith(str(C)+'/')or '\x00'in p or '\\'in p or any(x in ('','.','..','.env')or x.endswith('.env')for x in p[1:].split('/')):raise ValueError('canonical finite metadata path')
 if type(h)is not str or re.fullmatch('[0-9a-f]{64}',h)is None:raise ValueError('metadata SHA256')
 return p,h

def validate_parameters(parameters):
 if type(parameters)is not dict or set(parameters)!=set('schema anchors observed_big_bytes execution_authorization proof_acceptance full_port_complete'.split()):raise ValueError('closed verifier parameters')
 if parameters['schema']!='promotion_v13_preparation_actual_metadata_parameters_v1':raise ValueError('parameter schema')
 if any(parameters[k]is not False for k in ['execution_authorization','proof_acceptance','full_port_complete']):raise ValueError('no authority')
 anchors=parameters['anchors'];big=parameters['observed_big_bytes']
 if type(anchors)is not dict or set(anchors)!=set(ANCHOR_PATHS):raise ValueError('exact future anchors')
 for k,value in anchors.items():
  if descriptor(value)[0]!=ANCHOR_PATHS[k]:raise ValueError('fixed future anchor path '+k)
 if type(big)is not dict or set(big)!=BIG_PATHS or any(type(n)is not int or not 0<=n<=32*2**20 for n in big.values()):raise ValueError('four exact observed size exceptions within32MiB')
 return anchors,big

def acceptance_domain(q):
 if type(q)is not int or not 0<=q<=26:raise ValueError('poll count cannot exceed finite launch directory budget')
 expected={E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py',D/'post-disposition-history.json',D/'preparation-result.json',E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py',E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v10.json',S/'boundary-bindings.draft.json',S/'history-selection.json',C/'persistent-string-promotion-boundary-builder-root-source-review-v8.json',C/'persistent-string-promotion-boundary-preparation-root-disposition-v10.json',C/'persistent-string-promotion-boundary-preparation-root-source-review-v9.json'}
 expected|={L/n for n in ['command-request.json','start.json','tool-terminal-collection.json','confirm-preparation.py']}
 expected|={L/('poll-%03d.json'%i)for i in range(1,q+1)}
 expected|={H/n for n in ['command-template.json','prepare.py','terminal-collection-contract.json']}
 expected|={A/n for n in ['checked-input-refs.json','declared-input-refs.json','first-pass.jsonl','second-pass.jsonl','input-inventory.json','metadata-capture.json','outcome.json','source-arguments.json']}
 expected|={Path(p)for p in FIXED if p.endswith('/summary_contract.py')or p.endswith('/fixed-policy-v4.json')}
 if len(expected)!=27+q:raise ValueError('27+q derived map cardinality')
 return {str(p)for p in expected}

def metadata_domain(parameters,capture_collection):
 anchors,big=validate_parameters(parameters)
 if type(capture_collection)is not dict or type(capture_collection.get('collections'))is not list:raise ValueError('collection list')
 q=len(capture_collection['collections'])
 return set(FIXED)|set(ANCHOR_PATHS.values())|acceptance_domain(q)|{str(L/'resource-observation.json')}

def verify(parameters,metadata):
 anchors,BIG=validate_parameters(parameters)
 if type(metadata)is not dict or any(type(p)is not str or type(b)is not bytes for p,b in metadata.items()):raise ValueError('immutable supplied metadata')
 counts=collections.Counter();checked={};cache={}
 def check(label,value,detail=''):
  if not value:raise AssertionError(label+': '+str(detail))
  counts[label]+=1
 def strict(raw):
  def pairs(items):
   out={}
   for k,v in items:
    if k in out:raise ValueError('duplicate key '+k)
    out[k]=v
   return out
  def fail(v):raise ValueError('nonfinite '+v)
  def floating(v):
   f=float(v)
   if not math.isfinite(f):raise ValueError('nonfinite float')
   return f
  return json.loads(raw.decode(),object_pairs_hook=pairs,parse_constant=fail,parse_float=floating)
 def canonical(v):return (json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 def same(a,b):return canonical(a)==canonical(b)
 def read(p,h=None):
  p=str(p);check('explicit finite metadata domain',p in allowed,p)
  raw=metadata[p];limit=32*2**20 if p in BIG else 16*2**20
  check('bounded supplied metadata bytes',len(raw)<=limit,p)
  if p in BIG:check('exact supplied larger artifact size',len(raw)==BIG[p],p)
  digest=hashlib.sha256(raw).hexdigest();check('retained metadata hash',h is None or digest==h,p)
  check('repeat metadata digest',p not in checked or checked[p]==digest,p);checked[p]=digest;cache[p]=raw;return raw
 def doc(p,h=None):return strict(read(p,h))
 def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
 def byref(d):
  p,h=descriptor(d);return doc(p,h)
 def utc(v):
  check('UTC text',type(v)is str);t=datetime.datetime.fromisoformat(v);check('UTC offset',t.utcoffset()==datetime.timedelta(0));return t
 allowed=set(ANCHOR_PATHS.values())
 collection=byref(anchors['capture_collection']);allowed=metadata_domain(parameters,collection)
 check('supplied metadata exact finite domain',set(metadata)==allowed)
 for p,h in FIXED.items():read(p,h)
 for value in anchors.values():read(*descriptor(value))
 q=len(collection['collections']);rootpath=Path(ANCHOR_PATHS['root_acceptance']);root=byref(anchors['root_acceptance']);outcome=byref(anchors['capture_outcome'])
 contract=doc(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v10.json')
 check('closed24 actual acceptance schema',set(root)==set(contract['exact_fields'])and len(root)==24 and root['schema']==contract['future_record_schema']and root['issuer']=='root'and contract['future_record_path']==str(rootpath))
 for k in contract['required_true_fields']:check('root true attestation',root[k]is True,k)
 for k in contract['required_false_fields']:check('root false authority',root[k]is False,k)
 check('root observed session',root['actual_tool_session']==collection['session_id']and(root['actual_tool_session']is None or type(root['actual_tool_session'])is int))
 check('root typed exit/census',type(root['actual_tool_terminal_exit_code'])is int and root['actual_tool_terminal_exit_code']==0 and all(type(root[k])is int for k in ['input_count','input_bytes_per_pass','complete_input_count_with_history']))
 check('root exact census',root['input_count']==15714 and root['complete_input_count_with_history']==15715 and root['input_bytes_per_pass']==1879111469)
 expected=acceptance_domain(q);check('exact27+q metadata pins',type(root['checked_files'])is dict and set(root['checked_files'])==expected)
 for p in sorted(expected):read(p,root['checked_files'][p])
 sourcepeer=doc(S/'capture-concrete-independent-v1/review.json');requestpath=C/'persistent-string-promotion-boundary-preparation-root-disposition-v10.json'
 request=doc(requestpath);runnerroot=byref(request['runner_root_source_review']);matroot=byref(request['materializer_root_source_review']);binding=byref(request['binding']);template=doc(H/'command-template.json');terminal=doc(H/'terminal-collection-contract.json');requesttemplate=doc(H/'root-request-template.json')
 expected_request=copy.deepcopy(requesttemplate);expected_request['issued_utc']=request['issued_utc'];expected_request['runner_root_source_review']=request['runner_root_source_review'];check('request only late fields filled',same(expected_request,request))
 check('source peer exact source',sourcepeer['source_review_passed']is True and sourcepeer['blocking_findings']==[]and sourcepeer['proposed_runtime_checked_files'][str(H/'prepare.py')]==request['source']['sha256']and request['source']==ref(H/'prepare.py'))
 check('capture root exact peer',runnerroot['independent_source_review']==ref(S/'capture-concrete-independent-v1/review.json'))
 for review in [runnerroot,matroot]:check('root source authority',review['issuer']=='root'and review['source_review_passed']is True and review['blocking_findings']==[]and review['proof_acceptance']is False and review['full_port_complete']is False)
 for value in [request['source'],request['materializer'],request['materializer_root_source_review']]:check('runner root source join',runnerroot['checked_files'].get(value['path'])==value['sha256'])
 check('materializer source join',matroot['checked_files'].get(request['materializer']['path'])==request['materializer']['sha256'])
 argv=copy.deepcopy(template['argv']);check('reviewed nine args',len(argv)==9 and argv[8]is None and argv[5:8]==[str(H/'prepare.py'),checked[str(H/'prepare.py')],checked[str(H/'prepare.py')]]);argv[8]=checked[str(requestpath)]
 check('capture full11 schema',collection['schema']=='persistent_string_promotion_boundary_preparation_actual_tool_terminal_collection_v1'and set(collection)==set(terminal['collection_fields'])and len(collection)==11)
 post=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py';postsource=read(post).decode();names=set('require canon same strict_json integer utc no_acceptance validate_collection'.split());nodes=[n for n in ast.parse(postsource).body if isinstance(n,ast.FunctionDef)and n.name in names];check('selected pure terminal validator',set(n.name for n in nodes)==names)
 ns={'ROOT':str(R),'json':json,'math':math,'datetime':datetime,'shlex':shlex};exec(compile(ast.Module(body=nodes,type_ignores=[]),str(post),'exec'),ns)
 adapted=dict(collection);adapted['schema']='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1';ns['validate_collection'](adapted,argv,outcome)
 check('exact actual start',same(collection['start'],doc(L/'start.json')))
 for i,poll in enumerate(collection['collections'],1):check('exact actual poll',same(poll,doc(L/('poll-%03d.json'%i)))and set(poll)==set(terminal['poll_fields']))
 check('command-request exact dispatch',same(doc(L/'command-request.json')['arguments'],collection['start']['arguments']))
 calls=[collection['start'],*collection['collections']];terminal_result=calls[-1]['tool_result'];chunks=[call['tool_result']['chunk_id']for call in calls]
 check('actual stdout persisted bytes',''.join(call['tool_result']['output']for call in calls).encode()==read(A/'outcome.json'))
 check('closed actual outcome',set(outcome)==set(terminal['successful_outcome_fields'])and set(outcome['files'])==set(terminal['successful_file_keys']))
 for k in ['error','traceback','failure_observation']:check('no capture error',outcome[k]is None,k)
 for k in ['full_production_prepare_returned','fixed_outputs_complete']:check('full preparation completed',outcome[k]is True,k)
 for k in ['gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete']:check('outcome false authority',outcome[k]is False,k)
 for k in ['captured_input_count','second_full_read_count','final_identity_check_count']:check('complete15714 census',type(outcome[k])is int and outcome[k]==15714,k)
 check('exact captured bytes',type(outcome['captured_input_bytes'])is int and outcome['captured_input_bytes']==1879111469)
 check('outcome source args/request',same(outcome['source_arguments'],[argv[5],argv[7],argv[8]])and outcome['root_request']==ref(requestpath))
 for value in outcome['files'].values():read(*descriptor(value))
 check('root terminal/history/result links',root['tool_terminal_collection']==ref(L/'tool-terminal-collection.json')and root['preparation_result']==outcome['files']['preparation_result']and root['history']==outcome['files']['history'])
 pins=binding['input_refs'];declared=doc(A/'declared-input-refs.json');captured=doc(A/'checked-input-refs.json');inventory=doc(A/'input-inventory.json')
 check('exact input map metadata',type(pins)is dict and len(pins)==15714 and same(pins,declared)and same(pins,captured)and set(inventory)==set(pins))
 check('same declared/checked bytes',read(A/'declared-input-refs.json')==read(A/'checked-input-refs.json'))
 IDENTITY=set('mode uid gid dev ino nlink size mtime_ns ctime_ns'.split());ANCESTOR={'mode','dev','ino','nlink'};ROW={'path','expected_sha256','identity','ancestors','observed_sha256','bytes_observed','completed','error'}
 def canonical_descriptor(p,h):
  check('canonical declared metadata path',type(p)is str and p.startswith('/')and str(Path(p))==p and '\x00'not in p and '\\'not in p and all(v not in ('','.','..','.env')and not v.endswith('.env')for v in p[1:].split('/')),p)
  check('primitive declared SHA256',type(h)is str and re.fullmatch('[0-9a-f]{64}',h)is not None,p)
 def inventory_row(p,row,h):
  canonical_descriptor(p,h);check('inventory exact row fields',type(row)is dict and set(row)=={'path','expected_sha256','identity','ancestors'},p);check('inventory same path/digest',row['path']==p and row['expected_sha256']==h,p)
  identity=row['identity'];check('inventory primitive identity',type(identity)is dict and set(identity)==IDENTITY and all(type(v)is int for v in identity.values()),p);check('inventory regular single-link bounded leaf',stat.S_ISREG(identity['mode'])and identity['nlink']==1 and 0<=identity['size']<=256*2**20,p)
  ancestors=row['ancestors'];check('complete retained ancestor names',type(ancestors)is dict and set(ancestors)=={str(x)for x in Path(p).parents},p)
  for name,entry in ancestors.items():check('primitive retained directory identity',type(entry)is dict and set(entry)==ANCESTOR and all(type(v)is int for v in entry.values())and stat.S_ISDIR(entry['mode'])and entry['nlink']>=1,name)
  return identity['size']
 total=0
 for p,row in inventory.items():total+=inventory_row(p,row,pins[p])
 check('inventory exact total under2GiB',total==1879111469 and total<=2*2**30)
 journals={}
 for name in ['first-pass.jsonl','second-pass.jsonl']:
  raw=read(A/name);check('journal newline framing',raw.endswith(b'\n'));rows=raw.splitlines();check('journal exact15714 rows',len(rows)==15714,name);total=0
  for path,line in zip(sorted(pins),rows):
   row=strict(line);check('journal closed completed row',type(row)is dict and set(row)==ROW and row['completed']is True and row['error']is None,path);check('journal sorted exact path and hashes',row['path']==path and row['observed_sha256']==row['expected_sha256']==pins[path],path)
   check('journal typed byte size',type(row['bytes_observed'])is int and row['bytes_observed']==inventory[path]['identity']['size'],path);check('journal exact leaf and ancestor identity',same(row['identity'],inventory[path]['identity'])and same(row['ancestors'],inventory[path]['ancestors']),path);total+=row['bytes_observed']
  check('journal exact complete byte total',total==1879111469,name);journals[name]={'rows':len(rows),'bytes_observed':total,'retained_file_bytes':len(raw),'sha256':checked[str(A/name)]}
 check('both journal retained bytes identical',read(A/'first-pass.jsonl')==read(A/'second-pass.jsonl'))
 prepared_raw=read(D/'preparation-result.json');history_raw=read(D/'post-disposition-history.json');prepared=strict(prepared_raw);history=strict(history_raw);selected=doc(S/'history-selection.json')
 check('closed15 V13 prepared',set(prepared)==set('schema history history_ref complete_input_refs leaders required_absent_pids latest_history_utc post_disposition_sessions archive_representation physical_identity_or_current_absence_observed gate_issued compiler_launch_authorized proof_acceptance full_port_complete historical_representation'.split())and prepared['schema']=='persistent_string_promotion_v13_boundary_preparation_v1')
 check('same history raw/descriptor',same(prepared['history'],history)and history_raw==canonical(history)and prepared_raw==canonical(prepared)and prepared['history_ref']==ref(D/'post-disposition-history.json'))
 check('complete15715 map adds exact history',same(prepared['complete_input_refs'],{**pins,str(D/'post-disposition-history.json'):checked[str(D/'post-disposition-history.json')]}))
 check('closed V13 history',set(history)==set('schema issuer recorded_utc root_disposition jobs all_jobs_since_disposition_listed all_command_receipts_listed all_known_control_pids proof_acceptance full_port_complete'.split())and history['schema']=='persistent_string_promotion_post_disposition_history_v13'and history['issuer']=='root')
 check('history exact13jobs/root/timestamp',same(history['jobs'],binding['post_disposition_jobs'])and same(history['all_known_control_pids'],binding['all_known_control_pids'])and history['root_disposition']==binding['auditor_bundle']['root_disposition']and history['recorded_utc']==binding['recorded_utc']and len(history['jobs'])==13)
 sessions=sorted({j['session_id']for j in history['jobs']if j['session_id']is not None});check('12 positive sessions and null',sessions==[20696,35992,42707,46293,46479,48634,64642,70628,72360,73700,87576,87689]and sum(j['session_id']is None for j in history['jobs'])==1 and same(prepared['post_disposition_sessions'],sessions))
 check('704leaders68controls',same(prepared['leaders'],selected['leaders'])and len(prepared['leaders'])==704 and same(prepared['required_absent_pids'],selected['control_pids'])and prepared['required_absent_pids']==sorted(binding['all_known_control_pids'])and len(prepared['required_absent_pids'])==68)
 check('latest UTC/archive projection',prepared['latest_history_utc']==history['recorded_utc']and same(prepared['archive_representation'],{**binding['archive_representation'],'archive_decoded':False,'proof_acceptance':False,'full_port_complete':False}))
 for k in ['all_jobs_since_disposition_listed','all_command_receipts_listed']:check('history completeness',history[k]is True,k)
 for k in ['physical_identity_or_current_absence_observed','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete']:check('prepared false authority',prepared[k]is False,k)
 for k in ['proof_acceptance','full_port_complete']:check('history false authority',history[k]is False,k)
 # Extract only fixed pure metadata-summary definitions; never execute confirmer.
 source=read(L/'confirm-preparation.py');tree=ast.parse(source);fnames={'summary_need','load_metadata_summary','authenticated_inventory_sizes','validate_initial_preparation_summary'};anames={'HISTORICAL_SUMMARY_SOURCE','HISTORICAL_SUMMARY_POLICY'}
 chosen=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in fnames or isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in anames]
 check('exact pure summary extraction',len(chosen)==6 and {n.name for n in chosen if isinstance(n,ast.FunctionDef)}==fnames)
 summary={'hashlib':hashlib};exec(compile(ast.Module(body=chosen,type_ignores=[]),'<fixed-pure-summary-functions>','exec'),summary)
 summary['validate_initial_preparation_summary'](prepared,pins,inventory,history_raw,lambda value:read(*descriptor(value)))
 sourceargs=doc(A/'source-arguments.json');captured_metadata=doc(A/'metadata-capture.json');check('source arguments exact',same(sourceargs['argv'],outcome['source_arguments'])and sourceargs['source']==request['source']and sourceargs['proof_acceptance']is False and sourceargs['full_port_complete']is False)
 expected_meta=[request['source'],ref(requestpath),request['runner_root_source_review'],request['materializer_root_source_review'],request['binding'],request['materializer']]
 check('exact six bootstrap metadata observations',len(captured_metadata)==6 and [r['path']for r in captured_metadata]==[v['path']for v in expected_meta])
 for row,d in zip(captured_metadata,expected_meta):
  check('bootstrap retained complete row',set(row)==ROW and row['completed']is True and row['error']is None and row['expected_sha256']==row['observed_sha256']==d['sha256']and type(row['bytes_observed'])is int and row['bytes_observed']==len(read(d['path'],d['sha256'])),d['path'])
  inventory_row(row['path'],{k:row[k]for k in ['path','expected_sha256','identity','ancestors']},d['sha256']);check('bootstrap observed byte size',row['bytes_observed']==row['identity']['size'])
 boot=sourceargs['bootstrap_source_observation'];check('initial source bootstrap exact leaf',set(boot)==ROW and boot['path']==request['source']['path']and boot['expected_sha256']==boot['observed_sha256']==request['source']['sha256']and boot['completed']is True and boot['error']is None and type(boot['bytes_observed'])is int and boot['bytes_observed']==len(read(H/'prepare.py'))and same(boot['identity'],captured_metadata[0]['identity']))
 # Bootstrap ancestor link counts may legitimately change when the owned attempt directory is created; no equality to later ancestors is invented.
 check('capture request/terminal chronology',max(utc(x['recorded_utc'])for x in [binding,runnerroot,matroot])<=utc(request['issued_utc'])<=utc(outcome['started_utc'])<=utc(outcome['finished_utc'])<=utc(collection['recorded_utc'])<=utc(root['recorded_utc']))
 # Confirmer preserves default json.dumps output. Only this stdout comparison differs.
 acceptcall=byref(anchors['confirmer_collection']);check('confirmer full11 schema',acceptcall['schema']==CONFIRMER_SCHEMA)
 acceptout={'path':str(rootpath),'sha256':checked[str(rootpath)],'checked_files':27+q,'actual_full_preparation_accepted':True,'input_count':15714,'input_bytes_per_pass':1879111469,'prepared_result':root['preparation_result'],'history':root['history']}
 changed=0;clone=copy.deepcopy(nodes)
 for node in ast.walk(ast.Module(body=clone,type_ignores=[])):
  if isinstance(node,ast.Call)and isinstance(node.func,ast.Name)and node.func.id=='canon'and len(node.args)==1 and isinstance(node.args[0],ast.Name)and node.args[0].id=='outcome':
   node.func=ast.Attribute(value=ast.Name(id='json',ctx=ast.Load()),attr='dumps',ctx=ast.Load());changed+=1
 check('only confirmer stdout canon call specialized',changed==1)
 confirmer_ns={'ROOT':str(R),'json':json,'math':math,'datetime':datetime,'shlex':shlex};module=ast.fix_missing_locations(ast.Module(body=clone,type_ignores=[]));exec(compile(module,'<confirmer-full11-default-json>','exec'),confirmer_ns)
 adapted=dict(acceptcall);adapted['schema']='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1';confirmer_ns['validate_collection'](adapted,[PYTHON,'-I','-B',str(L/'confirm-preparation.py')],acceptout)
 check('confirmer collection after actual root output',utc(root['recorded_utc'])<=utc(acceptcall['recorded_utc']))
 issue=byref(anchors['issuer_return']);resource=doc(L/'resource-observation.json');quiescence=byref(anchors['quiescence']);issueout=strict(issue['result']['output'].encode())
 check('synchronous exact issuer actual return',issue['tool']=='exec_command'and type(issue['result']['exit_code'])is int and issue['result']['exit_code']==0 and 'session_id'not in issue['result'])
 check('exact issuer dispatch',issue['arguments']['cmd']==shlex.join([PYTHON,'-I','-B',str(L/'issue-request.py'),'--root-source-review-sha256',checked[str(C/'persistent-string-promotion-boundary-preparation-root-source-review-v9.json')]])and issue['arguments']['workdir']==str(R))
 check('issuer output links',issueout['root_request']==ref(requestpath)and same(issueout['resource'],resource)and issueout['command_request_path']==str(L/'command-request.json'))
 check('resource fixed constraints',all(type(resource[k])is int for k in ['cgroup_available_bytes','cgroup_current_bytes','cgroup_limit_bytes','host_available_bytes','disk_free_bytes'])and resource['cgroup_available_bytes']==resource['cgroup_limit_bytes']-resource['cgroup_current_bytes']and min(resource['host_available_bytes'],resource['cgroup_available_bytes'])>=11*2**30 and resource['disk_free_bytes']>=4*2**30)
 check('quiescence narrow scope',quiescence['issuer']=='root'and quiescence['last_ordinary_proof_audit_or_archive_session']==history['jobs'][-1]['session_id']and quiescence['physical_process_scan_performed']is False and quiescence['root_control_file_writes_only_during_capture']is True)
 check('resource/quiescence chronology',utc(quiescence['recorded_utc'])<=utc(resource['recorded_utc'])<=utc(request['issued_utc']))
 for k in ['gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete']:check('quiescence false authority',quiescence[k]is False,k)
 return {'schema':'promotion_v13_preparation_independent_actual_metadata_result_v1','check_count':sum(counts.values()),'check_categories':dict(counts),'checked_files':dict(sorted(checked.items())),'actual_capture_metadata_review_passed':True,'blocking_findings':[],'root_acceptance':ref(rootpath),'actual_capture_session':collection['session_id'],'actual_terminal_chunk':terminal_result['chunk_id'],'actual_terminal_exit_code':0,'actual_complete_tool_chunks':chunks,'actual_input_count':15714,'actual_input_bytes_per_pass':1879111469,'actual_complete_input_count_with_history':15715,'journals':journals,'jobs':13,'leaders':704,'control_pids':68,'positive_sessions':sessions,'same_inventory_preparation_and_history_bytes_validated':True,'physical_input_reread_or_stat_performed':False,'actual_prepare_or_capture_executed_by_reviewer':False,'current_process_absence_observed':False,'independent_actual_boundary_review_accepted':False,'gate_issued':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
