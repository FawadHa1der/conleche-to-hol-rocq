"""Independent pure helper-generator review; no concrete provider or payload execution."""
import ast,copy,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');H=R/'verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v13';HERE=Path(__file__).parent
checked={};checks=[]
def read(p,expected=None):
 p=Path(p);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert expected is None or d==expected,(str(p),d);checked[str(p)]=d;return b
def check(name,value):assert value,name;checks.append(name)
def sha(b):return hashlib.sha256(b).hexdigest()
generator_path=H/'helper-representation-integration-v1/build-helper-v3.py'
generator=read(generator_path,'85736d6c5c4073d8cbb15d158b192b6ab040302cc07caf3b861a7dbd9ca4e6d7')
baseline_path=H/'routes/recovery_operational_v13.draft03.py';baseline=read(baseline_path,'101d3facab7193a1fa7af0dd04b32071ffef27af36b83ad5dd56221698ea16b6').decode()
ns={'__name__':'independent_pure_helper_generator','__file__':str(generator_path)};exec(compile(generator,str(generator_path),'exec'),ns)
descriptors={k:{'path':str(H/('fictional-'+k+'.py')),'sha256':c*64}for k,c in zip(('provider','policy','verifier'),'abc')}
generated,changed=ns['generate'](baseline,descriptors)
def definitions(s):
 nodes=[n for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))];assert len(nodes)==len({n.name for n in nodes});return {n.name:ast.get_source_segment(s,n)for n in nodes}
old,new=definitions(baseline),definitions(generated)
expected={'bundle_checks','later_history','v13_failed_job_controls','v13_generation7_template_argv','v13_generation7_preservation_receipt','v13_generation7_collected_pair','validate'}
check('exact seven modified preexisting definitions',{n for n in old if old[n]!=new[n]}==expected==set(changed))
check('all52 remaining definitions conserved',sum(old[n]==new[n]for n in old)==52)
check('exact two additions',set(new)-set(old)=={'new_representation_provider','v13_representation_checked_map'})
check('unchanged physical Inputs source',old['Inputs']==new['Inputs'])
check('unchanged generic historical selector',old['v10_historical_checked_map']==new['v10_historical_checked_map'])
def assignments(s):return [ast.dump(n,include_attributes=False)for n in ast.parse(s).body if isinstance(n,(ast.Assign,ast.AnnAssign))]
check('all inherited assignments unchanged',assignments(generated)[:len(assignments(baseline))]==assignments(baseline))
def module_accesses(s):return sorted(ast.dump(n,include_attributes=False)for n in ast.walk(ast.parse(s))if isinstance(n,ast.Subscript)and isinstance(n.value,ast.Name)and n.value.id=='modules')
check('no provider module-frame insertion',module_accesses(generated)==module_accesses(baseline))
loaded={'__name__':'independent_generated_helper'};exec(compile(generated,'<fictional concrete helper>','exec'),loaded)
check('generated helper loads with inherited globals',loaded['V13_HOL_GUARD_PEER']['path']==str(R/'verification/cloud/hol-remaining100-independent-recovery-review-v2.json'))
for name in expected-{'validate'}:
 n=ast.parse(new[name]).body[0];check('explicit provider keyword '+name,'representation_provider'in[a.arg for a in n.args.kwonlyargs])
phase=ast.parse(new['validate']).body[0]
check('only optional new validate argument',[(a.arg,ast.dump(d))for a,d in zip(phase.args.kwonlyargs,phase.args.kw_defaults)]==[('representation_provider','Constant(value=None)')])
check('same-map validation before reuse phase',new['validate'].index('representation_provider.assert_same_physical_map(inputs.pins,inputs.buffers)')<new['validate'].index('representation_provider.begin_phase(representation_phase)'))
check('guard and materializer phase selection explicit',"representation_phase='guard.validate'"in new['validate']and"representation_phase='materializer.validate'"in new['validate'])
check('provider finish precedes exported summary',new['validate'].index('historical_representation=representation_provider.finish_phase()')<new['validate'].index("return {'historical_representation':historical_representation"))
check('full post result equality unchanged',"need(same(checked,result),'complete actual post-validator result differs')"in new['bundle_checks'])
policy=json.loads(read(H/'historical-representation-source-v1/fixed-policy-v4.json'))
tags=set(policy['G7']['map_contexts'])
source_tags={n.value for n in ast.walk(ast.parse(generated))if isinstance(n,ast.Constant)and isinstance(n.value,str)and n.value in tags}
check('all and only seven closed tags occur',source_tags==tags and len(tags)==7)
peer=json.loads(read(R/'verification/cloud/hol-remaining100-independent-recovery-review-v2.json','0a0846f4a85cdf29760d56b58b29a618f12e8099162a30ec90e4f48153306ecf'))
guard_spec=policy['whole_map_contexts']['helper.bundle_checks.guard_validate_peer'];whole=loaded['V13_HOL_FAILED_WHOLE']
check('guard992 exact logical map hash',len(peer['checked_files'])==guard_spec['logical_map_entry_count']==992 and sha(json.dumps(peer['checked_files'],sort_keys=True,separators=(',',':')).encode())==guard_spec['logical_map_canonical_sha256'])
check('only exact failed whole represented in guard map',guard_spec['represented_refs']=={whole['path']:whole['sha256']})
check('fixed post retains1163 logical entries',policy['fixed_post_replay']['logical_captured_map_count']==1163)

# Closed dispatcher exercised with small in-memory descriptors only. The fake
# scope authenticates the complete fixture map; it cannot access real payloads.
selected='/fictional/represented';physical='/fictional/current';pins={selected:'1'*64,physical:'2'*64};source_ref={'path':'/fictional/source.json','sha256':'3'*64};visited=[]
class Scope:
 def __init__(self):self.represented_refs={selected:'1'*64};self.seen=[]
 def file(self,p,h):assert self.represented_refs.get(p)==h and p not in self.seen;self.seen.append(p)
 def finish(self):assert self.seen==[selected];return {'covered':True}
class Provider:
 def open_g7_map(self,tag,source,mapping):assert tag=='failed48634.declared_inputs'and source==source_ref and mapping==pins;self.scope=Scope();return self.scope
provider=Provider();original_selector=loaded['v10_historical_checked_map']
loaded['v10_historical_checked_map']=lambda i,m,l,h:visited.append(m)
check('represented and current paths routed separately',loaded['v13_representation_checked_map'](None,pins,None,None,provider,'failed48634.declared_inputs',source_ref)=={'covered':True}and visited==[{physical:'2'*64}]and provider.scope.seen==[selected])
def refusal(name,call):
 try:call()
 except (AssertionError,ValueError,KeyError,TypeError):checks.append(name)
 else:raise AssertionError(name)
refusal('wrong scope refuses',lambda:loaded['v13_representation_checked_map'](None,pins,None,None,provider,'unknown',source_ref))
refusal('wrong source refuses',lambda:loaded['v13_representation_checked_map'](None,pins,None,None,provider,'failed48634.declared_inputs',{'path':'/fictional/other','sha256':'3'*64}))
refusal('missing represented pair refuses',lambda:loaded['v13_representation_checked_map'](None,{physical:'2'*64},None,None,provider,'failed48634.declared_inputs',source_ref))
refusal('wrong current hash refuses',lambda:loaded['v13_representation_checked_map'](None,{selected:'1'*64,physical:'4'*64},None,None,provider,'failed48634.declared_inputs',source_ref))
loaded['v10_historical_checked_map']=original_selector

# Factory loads only a tiny fictional provider source. Tests caller ownership,
# bytes-object identity handoff and repeat refusal; not the actual provider.
policy_bytes=b'fictional policy';verifier_bytes=b'fictional verifier'
provider_source=('POLICY_PATH='+repr(descriptors['policy']['path'])+'\nPOLICY_SHA='+repr(sha(policy_bytes))+'\nVERIFIER_SHA='+repr(sha(verifier_bytes))+'''\nclass Provider:
 def __init__(self,owner):self.owner=owner;self.assertions=0
 def assert_same_physical_map(self,pins,buffers):
  assert pins is self.owner[0] and buffers is self.owner[1];self.assertions+=1
def create_owner(pins,buffers):return (pins,buffers)
def make_provider(owner,verifier):
 assert verifier is owner[1][next(p for p in owner[1]if p.endswith('fictional-verifier.py'))]
 return Provider(owner)
''').encode()
factory_descriptors={k:{'path':descriptors[k]['path'],'sha256':sha(b)}for k,b in [('provider',provider_source),('policy',policy_bytes),('verifier',verifier_bytes)]}
loaded['V13_REPRESENTATION_SOURCES']=factory_descriptors
class Inputs:
 def __init__(self):
  self.buffers={factory_descriptors[k]['path']:b for k,b in [('provider',provider_source),('policy',policy_bytes),('verifier',verifier_bytes)]};self.pins={p:sha(b)for p,b in self.buffers.items()};self.reads=[]
 def raw(self,r):assert self.pins[r['path']]==r['sha256'];self.reads.append(r['path']);return self.buffers[r['path']]
inputs=Inputs();owner_provider=loaded['new_representation_provider'](inputs)
check('factory hands identical retained maps to one owner',owner_provider.owner==(inputs.pins,inputs.buffers)and owner_provider.assertions==1)
check('factory reads only explicit three sources',inputs.reads==[factory_descriptors[k]['path']for k in ('provider','policy','verifier')])
refusal('repeated factory refuses',lambda:loaded['new_representation_provider'](inputs))
missing=Inputs();missing.buffers.pop(factory_descriptors['policy']['path']);refusal('incomplete physical buffers refuse before construction',lambda:loaded['new_representation_provider'](missing))
for key,value in [('provider',None),('unscoped',{'path':'/fictional/outside','sha256':'0'*64})]:
 bad=copy.deepcopy(descriptors)
 if key=='unscoped':bad['provider']=value
 else:bad[key]=value
 refusal('invalid descriptor '+key,lambda bad=bad:ns['generate'](baseline,bad))
refusal('baseline hash mismatch refuses',lambda:ns['generate'](baseline+'\n',descriptors))
# Failed construction is sticky on the same Inputs even before an owner exists.
factory_text=new['new_representation_provider']
check('factory marker precedes every source read and compile',factory_text.index('inputs._v13_representation_factory_started=True')<factory_text.index("source=inputs.raw(V13_REPRESENTATION_SOURCES['provider'])")<factory_text.index('exec(compile(source'))
class ReadFail(Inputs):
 def __init__(self):super().__init__();self.attempts=0
 def raw(self,r):self.attempts+=1;raise ValueError('fictional read failure')
fault=ReadFail();refusal('first raw-source failure propagates',lambda:loaded['new_representation_provider'](fault))
check('failed read leaves sticky factory marker',fault._v13_representation_factory_started is True and fault.attempts==1 and not hasattr(fault,'_v13_representation_provider'))
refusal('failed raw-source retry refuses',lambda:loaded['new_representation_provider'](fault))
check('failed raw-source retry makes no further read',fault.attempts==1)
for label,replacement in [('compile',b'invalid Python !'),('owner',provider_source.replace(b'def create_owner(pins,buffers):return (pins,buffers)',b'def create_owner(pins,buffers):raise ValueError("fictional owner failure")'))]:
 faulty=Inputs();key=factory_descriptors['provider']['path'];faulty.buffers[key]=replacement;faulty.pins[key]=sha(replacement)
 altered=copy.deepcopy(factory_descriptors);altered['provider']['sha256']=sha(replacement);loaded['V13_REPRESENTATION_SOURCES']=altered
 try:loaded['new_representation_provider'](faulty)
 except (SyntaxError,ValueError):checks.append('first '+label+' failure propagates')
 else:raise AssertionError('did not fail '+label)
 check(label+' failure leaves sticky marker',faulty._v13_representation_factory_started is True and not hasattr(faulty,'_v13_representation_provider'))
 count=len(faulty.reads);refusal(label+' failure retry refuses',lambda:loaded['new_representation_provider'](faulty));check(label+' retry avoids reread',len(faulty.reads)==count)
loaded['V13_REPRESENTATION_SOURCES']=factory_descriptors
fresh=Inputs();fresh_provider=loaded['new_representation_provider'](fresh)
check('independent fresh Inputs remains usable',fresh_provider.assertions==1 and fresh._v13_representation_factory_started is True)
read(Path(__file__))
result={'schema':'promotion_v13_helper_independent_design_checks_v1','reviewer':'v11_history_boundary_peer','checks_passed':len(checks),'checks':checks,'checked_files':checked,'concrete_helper_reviewed':False,'provider_integration_executed_with_real_payloads':False,'scope':'Pure source generation, AST conservation, finite retained policy/guard-map descriptors and tiny dispatcher/factory fixtures. Final concrete provider/source descriptors remain pending; this is not production source clearance. No physical archive/proof/runtime operation.','proof_acceptance':False,'full_port_complete':False}
p=HERE/'design-checks-v3.json'
with p.open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'checks_passed':len(checks),'report':str(p),'sha256':sha(p.read_bytes()),'concrete_helper_reviewed':False,'proof_acceptance':False,'full_port_complete':False}))
