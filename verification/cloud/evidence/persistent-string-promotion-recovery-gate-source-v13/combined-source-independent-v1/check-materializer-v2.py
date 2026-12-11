"""Independent MAT8 source reconstruction and isolated fictional caller checks.

Never invoke real prepare/materialize/module/provider entrypoints or payload maps.
Only AST-extracted functions receive tiny fictional objects in this check.
"""
import ast, hashlib, json, stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v13';M=E/'persistent-string-promotion-boundary-builder-source-v8';HERE=Path(__file__).parent
checked={};checks=[]
def raw(p,want=None):
 p=Path(p);assert p.is_relative_to(C) and p.suffix in ('.py','.json','.md','.txt');before=p.lstat();assert p.resolve(strict=True)==p and stat.S_ISREG(before.st_mode) and before.st_nlink==1 and before.st_size<=32*2**20
 b=p.read_bytes();after=p.lstat();assert all(getattr(before,k)==getattr(after,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 sha=hashlib.sha256(b).hexdigest();assert want is None or sha==want,(str(p),sha,want);assert str(p) not in checked or checked[str(p)]==sha;checked[str(p)]=sha;return b
def doc(p,h=None):return json.loads(raw(p,h))
def check(label,ok):assert ok,label;checks.append(label)
def definitions(s):
 nodes=[n for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))];assert len(nodes)==len({n.name for n in nodes});return {n.name:ast.get_source_segment(s,n)for n in nodes}
def assignments(s):return {n.targets[0].id:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
def selected(s,names,namespace):
 nodes=[n for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)and n.name in names];assert {n.name for n in nodes}==set(names);exec(compile(ast.Module(body=nodes,type_ignores=[]),'<independent isolated fictional function fixture>','exec'),namespace)
generator_path=M/'build-source-v3.py';generator=raw(generator_path,'070b5e2e997a0a1784933a6f084e4ea70612d82656007d796f318f6aeec523cd').decode()
marker="with out.open('xb')as f:f.write(new.encode())"
check('exact generator prefix stops before output writes',generator.count(marker)==1)
prefix=generator.split(marker)[0]
check('prefix contains no filesystem mutation calls',not any(isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and n.func.attr in ('write','write_text','write_bytes','mkdir','unlink','rename','open')for n in ast.walk(ast.parse(prefix))))
ns={'__name__':'independent_mat8_source_reconstruction','__file__':str(generator_path)}
exec(compile(prefix,str(generator_path)+'#prewrite','exec'),ns)
source_path=M/'materialize_boundary.draft02.py';source=raw(source_path,'d669d66b941f382a4a1c915b7e4c42ea4bbbabec5d51121fa3b25e31db514eae').decode()
check('concrete MAT8 byte exact reconstruction',source==ns['new'])
report=doc(M/'conservation-v2.json')
for p,h in report['checked_source_files'].items():raw(p,h)
check('retained source census exact independently reconstructed census',report['checked_source_files']=={**ns['checked'],str(generator_path):checked[str(generator_path)]})
old=raw(E/'persistent-string-promotion-boundary-builder-source-v7/materialize_boundary.py','428479310665bb196248277517a1f689094603b645132fd2056188c3db226f2d').decode()
before,after=definitions(old),definitions(source)
delta={'bind_audit_outputs','materialize','portable_decoder_job','prepare','retained_pure_functions','source_closure'}
check('exact six changed existing definitions',{n for n in before if before[n]!=after.get(n)}==delta)
check('exact two added context definitions',set(after)-set(before)=={'seal_prepared_context','reuse_prepared_context'})
check('all25 other definitions byte conserved',len(set(before)-delta)==25 and all(before[n]==after[n]for n in set(before)-delta))
check('only OUTPUT and SOURCES assignments change',{n for n in assignments(old)if assignments(old)[n]!=assignments(source).get(n)}=={'OUTPUT','SOURCES'} and set(assignments(old))==set(assignments(source)))
context=raw(E/'persistent-string-promotion-boundary-prepared-context-source-v1/prepared_context_v2.py','6645730c9a5a6d80e4a24825b463402ebb3782eda82f3b37fd275e87fbe17dca').decode()
check('context fragment definitions byte identical',all(after[n]==v for n,v in definitions(context).items()))
tree=ast.parse(source);sources=ast.literal_eval(next(n.value for n in tree.body if isinstance(n,ast.Assign)and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='SOURCES'))
check('exactly two final source review hashes deferred',[k for k,v in sources.items()if v[1] is None]==['source_root','source_peer'])
check('all other physical source pins well formed',all(type(h)is str and len(h)==64 for p,h in sources.values()if h is not None))
check('history added exactly once before factory',after['prepare'].count('history_ref=memory.add_history(history)')==1 and after['prepare'].index('history_ref=memory.add_history(history)')<after['prepare'].index("representation_provider=h['new_representation_provider'](inputs)"))
check('one provider created only during prepare',source.count("h['new_representation_provider'](inputs)")==1 and 'new_representation_provider'not in after['materialize'])
check('exact prepare phase completed before seal',after['prepare'].count("begin_phase('materializer.prepare')")==1 and after['prepare'].count('finish_phase()')==1 and after['prepare'].index('finish_phase()')<after['prepare'].index('return seal_prepared_context'))
check('exact one identity assertion in each MAT phase',after['prepare'].count('assert_same_physical_map(')==1 and after['materialize'].count('assert_same_physical_map(')==1 and source.count('assert_same_physical_map(')==2)
check('MAT does not directly request provider summary',not any(isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and n.func.attr=='summary'for n in ast.walk(tree)))
check('exact portable recipe represented scope and full loop',after['portable_decoder_job'].count("open_whole_map('mat.portable_decoder_job.recipe_inputs',outcome['recipe'],recipe['exact_input_sha256'])")==1 and "for path,pinned_sha in recipe['exact_input_sha256'].items():"in after['portable_decoder_job'] and 'if path in scope.represented_refs:scope.file(path,pinned_sha)'in after['portable_decoder_job'] and 'else:memory.file(path,pinned_sha)'in after['portable_decoder_job'] and after['portable_decoder_job'].count('scope.finish()')==1)
check('new provider propagated through every historical helper',all(t in after['prepare']for t in ("context=h['bundle_checks'](inputs,binding['auditor_bundle'],checked,legacy,previous,representation_provider=representation_provider)","leaders,pids,last,sessions=h['later_history'](memory,history_ref,context,legacy,checked['post']['strict_json'],representation_provider=representation_provider)",'bind_audit_outputs(binding,memory,history,checked,legacy,representation_provider)')))
check('materialize passes retained provider directly to helper validate',"checked['recovery']['validate'](snapshot,memory,gate,gate_ref,plan,base,previous,legacy,checked,representation_provider=representation_provider)"in after['materialize'])
root=doc(sources['prepared_context_root'][0],sources['prepared_context_root'][1]);peer=doc(sources['prepared_context_peer'][0],sources['prepared_context_peer'][1])
for p,h in root['checked_files'].items():raw(p,h)
check('prepared context fragment root and independent checks passed with integration explicitly separate',root['fragment_contract_review_passed']is True and peer['fragment_contract_review_passed']is True and root['integrated_mat_writer_provider_source_cleared']is False and peer['integration_source_cleared']is False)

# Execute the null-review guard only; its reviewed body cannot reach Memory.
inert={'SOURCES':sources,'Path':Path,'re':__import__('re')};selected(source,{'require','exact','descriptor','ref','prepare'},inert)
touch=[]
inert['Memory']=lambda *a:touch.append('Memory')
try:inert['prepare']({},{});raise AssertionError('inert source unexpectedly accepted')
except ValueError as e:check('null review pins refuse before any Memory constructor',not touch and 'sha256'in str(e).lower())

# Independent tiny fixture of the exact two context functions, not real Memory.
def require(value,message):
 if not value:raise ValueError(message)
def encode(v):return (json.dumps(v,sort_keys=True,separators=(',',':'))+'\n').encode()
def digest(v):return hashlib.sha256(v).hexdigest()
class Memory:pass
def prepared_snapshot(memory):require(memory.snapshot_token is memory.original_token,'fictional snapshot replaced');return memory.snapshot_token
fixture={'Memory':Memory,'require':require,'encode':encode,'digest':digest,'prepared_snapshot':prepared_snapshot};selected(source,{'seal_prepared_context','reuse_prepared_context'},fixture)
def fresh(existing=False):
 memory=Memory();raw_value=bytes(bytearray(b'fictional-source'));history={'fictional':True};hr=encode(history);hp='/fiction/history';p='/fiction/source'
 binding={'input_refs':{p:digest(raw_value)},'fictional':1};buffers={p:raw_value}
 if existing:binding['input_refs'][hp]=digest(hr);buffers[hp]=hr
 memory.pins={**binding['input_refs'],hp:digest(hr)};memory.buffers={**buffers,hp:hr};memory.snapshot_token=memory.original_token=object()
 result={'complete_input_refs':dict(memory.pins),'history_ref':{'path':hp,'sha256':digest(hr)},'history':history}
 returned=(result,memory,{}, {}, {}, {}, {});fixture['seal_prepared_context'](binding,buffers,returned);return binding,buffers,returned
for existing in (False,True):
 b,buf,t=fresh(existing);check('same original context succeeds '+str(existing),fixture['reuse_prepared_context'](b,buf,t)is t)
def rejection(label,change):
 b,buf,t=fresh();args=change(b,buf,t)or(b,buf,t)
 try:fixture['reuse_prepared_context'](*args);raise AssertionError('accepted '+label)
 except ValueError:check('context rejects '+label,True)
rejection('copied tuple',lambda b,x,t:(b,x,tuple(list(t))))
rejection('copied binding',lambda b,x,t:(dict(b),x,t))
rejection('copied caller buffer map',lambda b,x,t:(b,dict(x),t))
rejection('changed binding',lambda b,x,t:b.update(fictional=2))
rejection('changed result',lambda b,x,t:t[0].update(extra=True))
rejection('equal caller-only replacement bytes',lambda b,x,t:x.update({'/fiction/source':bytes(bytearray(x['/fiction/source']))}))
def coordinated(b,x,t):
 copied=bytes(bytearray(x['/fiction/source']));x['/fiction/source']=copied;t[1].buffers['/fiction/source']=copied
rejection('equal coordinated replacement bytes',coordinated)
rejection('added caller input',lambda b,x,t:x.update({'/fiction/extra':b'x'}))
rejection('changed Memory pin',lambda b,x,t:t[1].pins.update({'/fiction/source':'0'*64}))
rejection('changed generated history',lambda b,x,t:t[1].buffers.update({'/fiction/history':b'other'}))
rejection('replaced snapshot',lambda b,x,t:setattr(t[1],'snapshot_token',object()))
b,buf,t=fresh()
try:fixture['seal_prepared_context'](b,buf,t);raise AssertionError('reseal accepted')
except ValueError:check('context rejects repeated seal',True)

# Test the exact materialize caller with isolated fictional dependencies.
selected(source,{'materialize'},fixture)
def materialize_case(explicit):
 events=[];provider=type('FictionalProvider',(),{'assert_same_physical_map':lambda self,p,b:events.append(('identity',p,b))})();memory=Memory();memory.pins={'fiction':'a'};memory.buffers={'fiction':b'f'};memory._representation_provider=provider;memory.snapshot_token=memory.original_token=object();memory.raw=lambda r:events.append(('raw',r))
 prepared={'history':{'fiction':True},'history_ref':{'path':'history','sha256':'h'}};binding={'auditor_bundle':{}}
 plan={'base_plan':{},'destinations':{}};base={k:{}for k in ('recipe','concrete_recipe','resource_contract')};base['recipe']['sha256']='recipe';base.update(expected_request_sha256='request',command_argv=[])
 def validate(*args,**kwargs):events.append(('validate',args,kwargs));return {'fiction':True}
 checked_fixture={'recovery':{'validate':validate}};legacy={'v9_validate_observed_input_closure':lambda *a:events.append(('closure',a))};returned=(prepared,memory,checked_fixture,legacy,plan,base,{})
 def prep(b,bu):events.append(('prepare',b,bu));return returned
 def reuse(b,bu,r):events.append(('reuse',b,bu,r));require(r is returned,'wrong fictional context');return r
 fixture.update(prepare=prep,reuse_prepared_context=reuse,exact=lambda *a:None,false=lambda *a:None,utc=lambda x:x,GATE_PATH='/fiction/gate',FALSE={'proof_acceptance':False,'full_port_complete':False},ref=lambda x:{'path':x,'sha256':'f'})
 issuance={'schema':'persistent_string_promotion_v8_root_boundary_issuance_v1','issuer':'root','issued_utc':'fictional','one_shot':True,'serial_slot_assigned':True,'fresh_root_absence':{'path':'absence'},'independent_boundary_review':{'path':'review'}}
 buffers={};out=fixture['materialize'](binding,buffers,issuance,**({'prepared_context':returned}if explicit else{}))
 check('caller '+str(explicit)+' exact chosen prepare/reuse branch',sum(e[0]=='prepare'for e in events)==(not explicit)and sum(e[0]=='reuse'for e in events)==explicit)
 check('caller '+str(explicit)+' same provider once identity then validate',sum(e[0]=='identity'for e in events)==1 and sum(e[0]=='validate'for e in events)==1 and next(e for e in events if e[0]=='validate')[2]['representation_provider']is provider)
 check('caller '+str(explicit)+' no authority returned',all(out[k]is False for k in ('actual_guard_invoked','physical_identity_or_current_absence_observed','compiler_launch_authorized','proof_acceptance','full_port_complete')))
materialize_case(False);materialize_case(True)
raw(Path(__file__))
result={'schema':'promotion_v13_mat8_independent_source_component_v1','source':{'path':str(source_path),'sha256':checked[str(source_path)]},'checks_passed':len(checks),'checks':checks,'checked_files':checked,'source_reconstruction_passed':True,'fictional_context_and_caller_checks_passed':True,'blocking_findings':[],'finalizer_review_complete':False,'final_combined_clearance_issued':False,'actual_prepare_or_materialize_invoked':False,'payload_reads':False,'scope':'Exact finite source reconstruction, 25-definition conservation, reviewed prepared-context/root/peer metadata closure, and AST-extracted functions against tiny fictional objects only. Real prepare is never invoked beyond its null-review guard before Memory. No real materialization, provider construction, input maps, source finalizer, filesystem identity, process scans, compiler or proof calls.','execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
out=HERE/'materializer-source-checks.json'
with out.open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'report':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'checks_passed':len(checks),'checked_files':len(checked),'final_clearance_issued':False,'full_port_complete':False}))
