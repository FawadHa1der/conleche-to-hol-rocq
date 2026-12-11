"""Check/freeze the inert V12 composition and MAT7 template; no runtime input reads."""
import ast,datetime,hashlib,json,math,re,types
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v12';I=Path(__file__).parent;M=E/'persistent-string-promotion-boundary-builder-source-v7';files={};sizes={};checks=[]
def digest(b):return hashlib.sha256(b).hexdigest()
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.suffix in ('.py','.json','.md','.txt')
 b=p.read_bytes();s=digest(b);assert h is None or h==s,(str(p),h,s);files[str(p)]=s;sizes[str(p)]=len(b);return b
def doc(p,h=None):return json.loads(read(p,h))
def check(n,v):
 if not v:raise AssertionError(n)
 checks.append(n)
def encode(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def part(s,n):return ast.get_source_segment(s,next(x for x in ast.parse(s).body if isinstance(x,(ast.ClassDef,ast.FunctionDef))and x.name==n))
generation=doc(I/'source-generation.json');texts={k:read(v['path'],v['sha256']).decode()for k,v in generation.items()if k in ('plan','guard','outer','helper','migration')};plan=json.loads(texts['plan'])
oldmigration=read(E/'persistent-string-promotion-recovery-gate-source-v11/source_migration.py','acd8f18fc7a561196bc0b4eec6b6198732d0200230f62afc998695c94ff7417f').decode()
check('complete immutable V11 migration prefix',texts['migration'].startswith(oldmigration))
for n in ast.parse(oldmigration).body:
 if isinstance(n,(ast.FunctionDef,ast.ClassDef)):check('unchanged migration '+n.name,part(oldmigration,n.name)==part(texts['migration'],n.name))
for name in ('guard','outer'):check(name+' embeds exact complete migration once',texts[name].count(texts['migration'])==1)
conservation=doc(I/'conservation.json')
for name,oldpath,allowed in [('guard',E/'run-persistent-string-promotion-guard-v11.py',{'main_v7','v7_source_authority'}),('outer',E/'launch-persistent-string-promotion-actual-v11.py',{'main_v7','preflight_v7'})]:
 old=read(oldpath).decode();defs={n.name for n in ast.parse(old).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 check(name+' exact existing function changes',{n for n in defs if part(old,n)!=part(texts[name],n)}==allowed)
 check(name+' preserves migration/frame and all other definitions',all(part(old,n)==part(texts[name],n)for n in defs-allowed))
check('final Inputs exact independently reviewed count slice',digest(part(texts['helper'],'Inputs').encode())=='33c911be02b81f3fddd44e2e378bdeb5d30ad7778895519ce99a401b48804f23')
recipe=doc(plan['current_recipe']['path'],plan['current_recipe']['sha256']);deps=doc(recipe['plan']['path'],recipe['plan']['sha256']);pins=doc(recipe['pins']['path'],recipe['pins']['sha256'])
check('source-plan18 anchors remain null',len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values()))
check('source-recipe11 anchors remain null',len(recipe['actual_anchors'])==11 and all(v is None for v in recipe['actual_anchors'].values()))
check('source authorities remain false',all(plan[k]is False for k in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete')))
check('complete694 current source declarations',len(pins)==len(deps['modules'])==694 and all(plan['source_inputs'].get(str(R/row['path']))==pins[n]==row['sha256']for n,row in deps['modules'].items()))
check('canonical Pool809b selected',plan['source_inputs'][str(R/'rocq/AguaLArenaPoolCopy0.v')]=='809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617')
check('canonical Loop9b selected',plan['source_inputs'][str(R/'rocq/AguaLArenaPoolCopy0Loop.v')]=='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6')
check('original577 only and117 fresh',recipe['expected_reuse']==plan['expected_reuse']==577 and recipe['expected_fresh']==plan['expected_fresh']==117)
prior=doc(C/'persistent-string-promotion-launch-candidate-v6.json','6cb5364ce529e1e9ecb998cbc873891d7785840c0b01355c05faa38cf6d21ca1')
for k in ('resource_contract','producer','baseline_partial_result'):check('unchanged '+k,recipe[k]==prior[k])
template=doc(H/'guard-command-template.json','c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42');oldtemplate=doc(E/'persistent-string-promotion-recovery-gate-source-v11/guard-command-template.json','9ba19598bf58b01a1821e2e7848db6d96f6cdd03a782589e48074c811920ed1b')
check('exact nine-argument guard loader retained',len(template['argv'])==9 and template['argv'][:5]==oldtemplate['argv'][:5])
check('guard template future actual authority unissued',template['argv'][-1]is None and template['actual_gate']is None and template['actual_command_request']is None)
mat=read(M/'materialize_boundary.draft.py','86f3205b69b20acaf9192bd951cdb3feacf04a1242c12dd1602597176daa04f7').decode();mc=doc(M/'conservation.json')
check('MAT7 exact independent Memory count slice',digest(part(mat,'Memory').encode())=='9bf7de85fcb53d4952925890f73727d4d476e20471be0722a6a293b2ad467192')
tree=ast.parse(mat);node=next(n for n in tree.body if isinstance(n,ast.Assign)and n.targets[0].id=='SOURCES');sources=ast.literal_eval(node.value)
check('MAT only two future source review hashes unresolved',[k for k,v in sources.items()if v[1]is None]==['source_root','source_peer'])
check('MAT exact generated source refs',all(sources[k]==(generation[v]['path'],generation[v]['sha256'])for k,v in [('plan','plan'),('guard','guard'),('outer','outer'),('helper','helper'),('source_migration','migration')]))
check('MAT generates distinct typed V12 runtime history',"history={'schema':'persistent_string_promotion_post_disposition_history_v12'"in part(mat,'prepare'))
check('MAT preserves root binding timestamp',"'recorded_utc':binding['recorded_utc']"in part(mat,'prepare'))
ns={'Path':PurePosixPath,'json':json,'hashlib':hashlib,'re':re,'math':math,'datetime':datetime,'ast':ast,'types':types}
selected=[n for n in tree.body if isinstance(n,(ast.Assign,ast.FunctionDef,ast.ClassDef))]
exec(compile(ast.Module(body=selected,type_ignores=[]),'<MAT7 pending-review refusal fixture>','exec'),ns)
class Bomb:
 def __getattr__(self,name):raise AssertionError('reader touched before unresolved review refusal '+name)
def no_memory(*args,**kwargs):raise AssertionError('Memory constructed before unresolved review refusal')
ns['Memory']=no_memory
try:ns['prepare'](Bomb(),Bomb())
except ValueError:checks.append('MAT pending review refuses before Memory and binding reads')
else:raise AssertionError('pending MAT prepare accepted')
finalizer=read(M/'finalize-source.py','4615d5ff8877628c2206c2348156c6d5165b0bba9cf052f7a780e3d11864adfa').decode();fd=doc(M/'finalizer-derivation.json');prior_finalizer=read(fd['baseline']['path'],fd['baseline']['sha256']).decode()
for a,b in fd['exact_literal_changes'].items():assert prior_finalizer.count(a)==1;prior_finalizer=prior_finalizer.replace(a,b)
check('MAT finalizer exact four-literal source specialization',prior_finalizer==finalizer)
check('MAT finalizer never prepares boundary',"actual_prepare_performed':False"in finalizer and 'prepare('not in finalizer)
for p in sorted(I.iterdir()):
 if p.is_file():read(p)
for p in sorted(M.iterdir()):
 if p.is_file():read(p)
for p in [H/'migration/component-freeze.json',H/'migration/component-manifest.json',H/'routes/revision2/source-freeze.json',H/'routes/revision2/source-manifest.json',H/'migration-independent-v1/review.json',H/'migration-independent-v1/manifest.json',H/'migration-independent-v1/freeze.json',C/'persistent-string-promotion-v12-count-adjustment-independent-design-review-v1.json']:
 read(p)
report={'schema':'promotion_v12_combined_source_checks_v1','checks':checks,'check_count':len(checks),'declared_source_inputs':len(plan['source_inputs']),'current_canonical_payloads_rehashed':False,'scope':'Only source and retained metadata bytes. Pending-review MAT prepare is exercised with a bomb reader and blocked Memory constructor; no physical reader, capture, history issuance, gate, scan or compiler runs.','runtime_prepare_performed':False,'proof_acceptance':False,'full_port_complete':False}
p=I/'source-checks.json'
with p.open('xb')as f:f.write(encode(report))
read(p);manifest={'schema':'promotion_v12_inert_combined_source_manifest_v1','files':files,'file_sizes':sizes,'file_count':len(files),'total_bytes':sum(sizes.values()),'declared_physical_source_inputs':plan['source_inputs'],'declared_physical_sources_rehashed_by_author':False,'future_materializer_source_root_and_peer_pins_null':True,'proof_acceptance':False,'full_port_complete':False}
p=H/'manifest.json'
with p.open('xb')as f:f.write(encode(manifest))
freeze={'schema':'promotion_v12_inert_combined_source_freeze_v1','manifest':{'path':str(p),'sha256':digest(p.read_bytes())},'sources':{k:generation[k]for k in ('plan','guard','outer','helper','migration')},'materializer_draft':{'path':str(M/'materialize_boundary.draft.py'),'sha256':digest(mat.encode())},'materializer_finalizer':{'path':str(M/'finalize-source.py'),'sha256':digest(finalizer.encode())},'guard_template':{'path':str(H/'guard-command-template.json'),'sha256':digest((H/'guard-command-template.json').read_bytes())},'author_checks':len(checks),'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'freeze.json'
with p.open('xb')as f:f.write(encode(freeze))
print(json.dumps({'freeze_sha256':digest(p.read_bytes()),'manifest_sha256':freeze['manifest']['sha256'],'checks':len(checks),'files':len(files),'bytes':sum(sizes.values()),'sources':freeze['sources'],'materializer_draft':freeze['materializer_draft'],'full_port_complete':False},sort_keys=True))
