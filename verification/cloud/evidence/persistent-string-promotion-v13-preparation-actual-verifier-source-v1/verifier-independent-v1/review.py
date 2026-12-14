"""Independent source and fictional-helper review; no future actual verify call."""
import ast,copy,datetime,hashlib,json,math,shlex,sys,textwrap
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
P=E/'persistent-string-promotion-v13-preparation-actual-verifier-source-v1';O=Path(__file__).parent
files={};checks=[]
def ck(label,value):
 assert value,label
 checks.append(label)
def read(p,h=None):
 p=Path(p);ck('bounded ordinary source path '+str(p),p.is_relative_to(C)and p.is_file()and not p.is_symlink())
 raw=p.read_bytes();ck('bounded source metadata bytes '+str(p),len(raw)<16*2**20);sha=hashlib.sha256(raw).hexdigest()
 ck('exact source hash '+str(p),h is None or h==sha);files[str(p)]=sha;return raw
def enc(j):return(json.dumps(j,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def astsame(a,b):return ast.dump(a,include_attributes=False)==ast.dump(b,include_attributes=False)
def fnode(tree,name):
 ns=[n for n in ast.walk(tree)if isinstance(n,ast.FunctionDef)and n.name==name];ck('unique helper '+name,len(ns)==1);return ns[0]
ck('isolated bytecode-free review',sys.flags.isolated and sys.dont_write_bytecode)
selected=P/'verifier.draft02.py';raw=read(selected,'fd55952c5cadab0c17c5a2a07a3cb162dbab505f56fca0394684a2e95c28e10d');source=raw.decode();tree=ast.parse(raw)
oldpath=P/'verifier.draft01.py';oldraw=read(oldpath);old=oldraw.decode();oldtree=ast.parse(oldraw)
legacy=E/'persistent-string-promotion-boundary-preparation-independent-actual-v7/review-v2.py';legacyraw=read(legacy);legacytree=ast.parse(legacyraw)
changes=[("sourceargs=doc(A/'source-arguments.json');metadata=doc(A/'metadata-capture.json')","sourceargs=doc(A/'source-arguments.json');captured_metadata=doc(A/'metadata-capture.json')"),("len(metadata)==6 and [r['path']for r in metadata]","len(captured_metadata)==6 and [r['path']for r in captured_metadata]"),("zip(metadata,expected_meta)","zip(captured_metadata,expected_meta)"),("metadata[0]['identity']","captured_metadata[0]['identity']")]
expected=old
for a,b in changes:ck('single targeted shadow repair '+a,expected.count(a)==1);expected=expected.replace(a,b)
ck('all other selected bytes unchanged',expected==source)
for n in ast.walk(tree):
 if isinstance(n,ast.Call):
  if isinstance(n.func,ast.Attribute):ck('no filesystem or runtime method '+n.func.attr,n.func.attr not in ['read_bytes','read_text','open','stat','lstat','resolve','mkdir','write_bytes','write_text','unlink','prepare','materialize','create_owner'])
  if isinstance(n.func,ast.Name):ck('no filesystem or runtime direct call '+n.func.id,n.func.id not in ['open','main','prepare','materialize','create_owner'])
ck('module contains only imports declarations and pure definitions',all(isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef))or isinstance(n,ast.Expr)and isinstance(n.value,ast.Constant)and isinstance(n.value.value,str)for n in tree.body))
ns={'__name__':'_independent_inert_verifier','__file__':str(selected)}
exec(compile(raw,str(selected),'exec',dont_inherit=True,optimize=0),ns)
ck('fixed source metadata pin cardinality',len(ns['FIXED'])==18)
for p,h in ns['FIXED'].items():read(p,h)
ck('exact six observed anchors',set(ns['ANCHOR_PATHS'])=={'root_acceptance','capture_collection','capture_outcome','confirmer_collection','issuer_return','quiescence'})
domain_report=json.loads(read(P/'reader-domain-independent-v1/analysis-v2.json','b2884b561006208ba5b1eed2b682bc853c840697880f0dd09f2a38d9e85c2d01'))
for q in [0,1,2,26]:
 expected=set(domain_report['fixed_root_acceptance_domain'])|{str(ns['L']/('poll-%03d.json'%i))for i in range(1,q+1)}
 ck('independently derived 27+q domain '+str(q),ns['acceptance_domain'](q)==expected)
def refused(label,fn):
 try:fn()
 except Exception as exc:checks.append(label);return type(exc).__name__
 raise AssertionError(label)
for value in [-1,27,True,1.0,'1',None]:refused('reject invalid or out-of-budget q '+repr(value),lambda value=value:ns['acceptance_domain'](value))
params={'schema':'promotion_v13_preparation_actual_metadata_parameters_v1','anchors':{k:{'path':p,'sha256':'a'*64}for k,p in ns['ANCHOR_PATHS'].items()},'observed_big_bytes':{p:123 for p in ns['BIG_PATHS']},'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
ck('fictional closed params accepted without actual read',ns['validate_parameters'](params)==(params['anchors'],params['observed_big_bytes']))
for k in ['execution_authorization','proof_acceptance','full_port_complete']:
 x=copy.deepcopy(params);x[k]=True;refused('reject positive parameter authority '+k,lambda x=x:ns['validate_parameters'](x))
for k in ns['ANCHOR_PATHS']:
 x=copy.deepcopy(params);x['anchors'][k]['path']=str(C/'fictional-wrong.json');refused('reject anchor retarget '+k,lambda x=x:ns['validate_parameters'](x))
for path in ns['BIG_PATHS']:
 for value in [-1,32*2**20+1,True,'123']:
  x=copy.deepcopy(params);x['observed_big_bytes'][path]=value;refused('reject size exception '+path+repr(value),lambda x=x:ns['validate_parameters'](x))
for bad in [{'path':str(C/'x.json'),'sha256':'A'*64},{'path':str(C/'../x.json'),'sha256':'a'*64},{'path':str(C/'.env'),'sha256':'a'*64},{'path':str(C/'x.json'),'sha256':None},{'path':str(C/'x.json'),'sha256':'a'*64,'extra':0}]:refused('reject noncanonical descriptor '+repr(bad),lambda bad=bad:ns['descriptor'](bad))
for bad in [None,[],{'a':bytearray(b'{}')},{1:b'{}'}]:refused('reject mutable or malformed supplied metadata '+repr(bad),lambda bad=bad:ns['verify'](params,bad))
for q in [0,2,26]:ck('exact full metadata domain '+str(q),ns['metadata_domain'](params,{'collections':[{}]*q})==set(ns['FIXED'])|set(ns['ANCHOR_PATHS'].values())|ns['acceptance_domain'](q)|{str(ns['L']/'resource-observation.json')})
# The captured-observation rebinding was a real deterministic closure failure.
def shadow_probe(t):
 verify=fnode(t,'verify');reader=fnode(t,'read')
 assignments=[n for n in verify.body if isinstance(n,ast.Assign)and any(isinstance(x,ast.Name)and x.id in ['metadata','captured_metadata']for x in n.targets)]
 ck('one parsed bootstrap observation assignment',len(assignments)==1)
 setup=ast.parse("allowed={'/fictional/meta.json'}\nBIG={}\nchecked={}\ncache={}\nfirst=read('/fictional/meta.json')\n").body
 # The final read uses the exact extracted read function after the exact source assignment.
 body=setup[:4]+[copy.deepcopy(reader),setup[4],copy.deepcopy(assignments[0])]+ast.parse("return read('/fictional/meta.json')").body
 fn=ast.FunctionDef(name='probe',args=ast.arguments(posonlyargs=[],args=[ast.arg(arg='metadata')],kwonlyargs=[],kw_defaults=[],defaults=[]),body=body,decorator_list=[])
 m=ast.fix_missing_locations(ast.Module(body=[fn],type_ignores=[]));scope={'hashlib':hashlib,'A':Path('/fictional'),'doc':lambda p:[],'check':lambda label,v,*args:ck(label,v)}
 exec(compile(m,'<fictional-shadow-probe>','exec'),scope);return scope['probe']({'/fictional/meta.json':b'{}'})
failure=refused('draft01 closure rebind fails on later read',lambda:shadow_probe(oldtree));ck('draft01 failure is list indexing TypeError',failure=='TypeError')
ck('draft02 retains original immutable map after parsed observations',shadow_probe(tree)==b'{}')
for name in ['strict','canonical','same','canonical_descriptor','inventory_row']:
 ck('legacy helper AST conserved '+name,astsame(fnode(tree,name),fnode(legacytree,name)))
newtext=textwrap.dedent(source[source.index(' IDENTITY='):source.index(' prepared_raw=')])
oldtext=legacyraw.decode()[legacyraw.decode().index('IDENTITY='):legacyraw.decode().index('prepared=doc')]
normalized=newtext.replace('1879111469','1930776005').replace('15714','13200')
ck('entire legacy inventory plus two journal loops conserved except N/P',astsame(ast.parse(normalized),ast.parse(oldtext)))
post=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py';postraw=read(post,ns['FIXED'][str(post)])
names=set('require canon same strict_json integer utc no_acceptance validate_collection'.split());nodes=[n for n in ast.parse(postraw).body if isinstance(n,ast.FunctionDef)and n.name in names]
terminal_ns={'ROOT':str(R),'json':json,'math':math,'datetime':datetime,'shlex':shlex};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pinned-capture-full11>','exec'),terminal_ns)
clone=copy.deepcopy(nodes);changed=0
for n in ast.walk(ast.Module(body=clone,type_ignores=[])):
 if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='canon'and len(n.args)==1 and isinstance(n.args[0],ast.Name)and n.args[0].id=='outcome':n.func=ast.Attribute(value=ast.Name(id='json',ctx=ast.Load()),attr='dumps',ctx=ast.Load());changed+=1
ck('one stdout format specialization in fixed helper',changed==1)
confirm_ns={'ROOT':str(R),'json':json,'math':math,'datetime':datetime,'shlex':shlex};exec(compile(ast.fix_missing_locations(ast.Module(body=clone,type_ignores=[])),'<independent-confirmer-full11>','exec'),confirm_ns)
def fixture(q,out,default=False):
 argv=['/fictional/python','-I','-B','/fictional/confirm.py'];session=None if q==0 else 40001;stdout=(json.dumps(out)if default else terminal_ns['canon'](out))+'\n'
 args={'cmd':shlex.join(argv),'workdir':str(R),'max_output_tokens':1000,'yield_time_ms':1000}
 def result(i,last):return {'chunk_id':'fictional-'+str(i),'wall_time_seconds':0.0,'original_token_count':0,'output':stdout if last else '',**({'exit_code':0}if last else {'session_id':session})}
 start={'tool':'exec_command','arguments':args,'tool_result':result(0,q==0)};polls=[{'tool':'write_stdin','arguments':{'session_id':session,'chars':'','yield_time_ms':1000,'max_output_tokens':1000},'tool_result':result(i,i==q),'recorded_utc':'2026-01-01T00:00:00+00:00'}for i in range(1,q+1)];last=polls[-1]if polls else start
 c={'schema':'hol_remaining100_completed_audit_actual_tool_terminal_collection_v1','recorded_utc':'2026-01-01T00:00:00+00:00','session_id':session,'start':start,'collections':polls,**{k:last[k]for k in ['tool','arguments','tool_result']},'direct_tool_terminal_collected':True,'proof_acceptance':False,'full_port_complete':False}
 return c,argv,stdout
out={'path':'/fictional/root.json','sha256':'a'*64,'checked_files':27,'actual_full_preparation_accepted':True,'input_count':15714,'input_bytes_per_pass':1879111469,'prepared_result':{'path':'/fictional/prepared.json','sha256':'b'*64},'history':{'path':'/fictional/history.json','sha256':'c'*64}}
for q in [0,1,3]:
 for default,n in [(False,terminal_ns),(True,confirm_ns)]:
  c,argv,stdout=fixture(q,out,default);ck('fictional full11 output/session shape '+str((q,default)),n['validate_collection'](c,argv,out)==stdout)
for default,n in [(False,terminal_ns),(True,confirm_ns)]:
 mutations=[('positive authority',lambda c:c.update(proof_acceptance=True)),('wrong session',lambda c:c.update(session_id=2)),('premature terminal',lambda c:c['start']['tool_result'].update(exit_code=0)),('missing terminal',lambda c:c['tool_result'].pop('exit_code')),('nonempty polling input',lambda c:c['collections'][0]['arguments'].update(chars='x')),('wrong dispatch',lambda c:c['start']['arguments'].update(cmd='fictional-wrong')),('stdout mutation',lambda c:c['tool_result'].update(output='{}\n')),('earlier final timestamp',lambda c:c.update(recorded_utc='2025-01-01T00:00:00+00:00'))]
 for label,change in mutations:
  c,argv,stdout=fixture(2,out,default);change(c);refused('reject fictional full11 '+label+' '+str(default),lambda c=c,argv=argv,n=n:n['validate_collection'](c,argv,out))
c,argv,_=fixture(0,out,True);refused('capture compact checker refuses actual confirmer formatting',lambda:terminal_ns['validate_collection'](c,argv,out))
c,argv,_=fixture(0,out,False);refused('confirmer checker refuses altered compact formatting',lambda:confirm_ns['validate_collection'](c,argv,out))
check_tokens=["prepared_raw=read(D/'preparation-result.json');history_raw=read(D/'post-disposition-history.json');prepared=strict(prepared_raw);history=strict(history_raw)","summary['validate_initial_preparation_summary'](prepared,pins,inventory,history_raw,lambda value:read(*descriptor(value)))","history['jobs'][-1]['session_id']","len(prepared['leaders'])==704","len(prepared['required_absent_pids'])==68","len(history['jobs'])==13","utc(root['recorded_utc'])<=utc(acceptcall['recorded_utc'])","[PYTHON,'-I','-B',str(L/'confirm-preparation.py')]","[PYTHON,'-I','-B',str(L/'issue-request.py'),'--root-source-review-sha256'", "check('only confirmer stdout canon call specialized',changed==1)"]
for token in check_tokens:ck('required concrete source integration '+token,token in source)
read(Path(__file__))
report={'schema':'promotion_v13_preparation_actual_verifier_independent_source_review_v1','reviewer':'/root/control_actual_recovery/actual_verifier_peer','source':{'path':str(selected),'sha256':files[str(selected)]},'checked_files':dict(sorted(files.items())),'source_review_passed':True,'blocking_findings':[],'check_count':len(checks),'checks':checks,'draft01_shadowing_failure_reproduced':True,'draft02_shadowing_repair_is_only_source_change':True,'legacy_inventory_and_both_journal_loops_preserved_except_N_P':True,'fixed_source_metadata_pins':18,'future_anchor_count':6,'root_acceptance_domain_formula':'27+q','full_metadata_domain':'FIXED18 union fixed six anchors union acceptance_domain(q) union resource-observation.json','terminal_fixtures_in_memory_only':True,'capture_full11_unchanged':True,'confirmer_specialization':'Only canon(outcome) becomes json.dumps(outcome), retaining exact independently reconstructed eight-field output and all terminal shape/session/chronology/exit predicates.','same_authenticated_inventory_preparation_and_history_bytes_required':True,'complete_future_actual_verify_called':False,'future_actual_acceptance_asserted':False,'all_runtime_reader_files_admitted':False,'actual_direct_directory_census_performed':False,'q26_is_necessary_not_sufficient_directory_condition':True,'filesystem_read_or_stat_in_pure_verifier':False,'provider_or_consumer_entrypoint_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'review.json').open('xb')as f:f.write(enc(report))
print(json.dumps({'review':str(O/'review.json'),'sha256':hashlib.sha256(enc(report)).hexdigest(),'checks':len(checks),'source_metadata_files':len(files),'full_future_verify_called':False,'full_port_complete':False},sort_keys=True))
