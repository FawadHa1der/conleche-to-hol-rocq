"""Independent post/issuer generator-only review; no writer code review or operational calls."""
import ast,copy,hashlib,json,re,datetime
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-gate-materialization-root-post-source-v8'
OWN=E/'persistent-string-promotion-gate-materialization-root-post-independent-source-v8'
OLD=E/'persistent-string-promotion-gate-materialization-root-launch-v7'
checked={};checks=[]
def ck(v,label):
 assert v,label
 checks.append(label)
def read(p,d=None):
 b=Path(p).read_bytes();sha=hashlib.sha256(b).hexdigest();ck(d is None or sha==d,'SHA '+str(p));checked[str(p)]=sha;return b
def doc(p,d=None):return json.loads(read(p,d))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def reject(f,label):
 try:f()
 except (ValueError,AssertionError,RuntimeError,TypeError,KeyError):checks.append(label)
 else:raise AssertionError(label)
def save(p,v):
 b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
manifest=doc(H/'source-manifest.json','57483cf53dc6e48ba0deea84266f649b72a27fe0b63c578e8129879ae1bba9e3')
freeze=doc(H/'source-freeze.json','35bb704bdcb165b51154f484aadfd02e2ce7f037c976cad2bb3d287b0dcf40ab')
ck(freeze['manifest']==ref(H/'source-manifest.json'),'author freeze exact manifest')
ck(manifest['file_count']==len(manifest['files'])==17,'finite17 author source/context closure')
for p,d in manifest['files'].items():ck(len(read(p,d))==manifest['file_sizes'][p],'pinned finite file size')
raw=read(H/'build-source.py','df0481aa9fbf5a6068659390511bc8b52e663de4f2a5cbd281b5b1c69314ae88')
tree=ast.parse(raw)
names={'need','digest','encode','descriptor','parameters','replace_once','definitions','replace_definition','replace_globals','conserve_post','render_post','render_issue'}
nodes=[n for n in tree.body if isinstance(n,ast.Assign)or isinstance(n,ast.FunctionDef)and n.name in names]
ck({n.name for n in nodes if isinstance(n,ast.FunctionDef)}==names,'pure generator functions only; excludes read_source and main')
ns={'ast':ast,'copy':copy,'hashlib':hashlib,'json':json,'re':re,'Path':Path}
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure generator selection>','exec'),ns)
pending=doc(H/'parameters.pending.json')
ck(all(row['sha256']is None for row in pending['descriptors'].values()),'all seven pending descriptors remain null')
postkeys=('writer','writer_review','command','guard_command','terminal')
issuekeys=('root_request','command','writer_review','preparation_acceptance')
reject(lambda:ns['parameters'](pending,postkeys),'pending post parameters rejected')
reject(lambda:ns['parameters'](pending,issuekeys),'pending issuer parameters rejected')
fixture=copy.deepcopy(pending)
for k,row in fixture['descriptors'].items():row['sha256']=hashlib.sha256(('EXTERNAL-FICTIONAL-'+k).encode()).hexdigest()
fixture['descriptors']['guard_command']['sha256']='c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42'
fixture['descriptors']['preparation_acceptance']['sha256']='a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1'
for stagekeys in (postkeys,issuekeys):ck(ns['parameters'](fixture,stagekeys)=={k:fixture['descriptors'][k]for k in stagekeys},'exact external descriptor slots for stage '+','.join(stagekeys))
for k in fixture['descriptors']:
 keys=postkeys if k in postkeys else issuekeys
 bad=copy.deepcopy(fixture);bad['descriptors'][k]['path']+='.wrong'
 reject(lambda bad=bad,keys=keys:ns['parameters'](bad,keys),'wrong fixed descriptor path '+k)
 bad=copy.deepcopy(fixture);bad['descriptors'][k]['sha256']=None
 reject(lambda bad=bad,keys=keys:ns['parameters'](bad,keys),'missing used descriptor hash '+k)
for key in ('execution_authorization','proof_acceptance','full_port_complete'):
 bad=copy.deepcopy(fixture);bad[key]=True
 reject(lambda bad=bad:ns['parameters'](bad,postkeys),'authority flag rejected '+key)
for key,keys in [('guard_command',postkeys),('preparation_acceptance',issuekeys)]:
 bad=copy.deepcopy(fixture);bad['descriptors'][key]['sha256']='0'*64
 reject(lambda bad=bad,keys=keys:ns['parameters'](bad,keys),'changed immutable pin rejected '+key)
bad=copy.deepcopy(fixture);bad['descriptors']['extra']={}
reject(lambda:ns['parameters'](bad,postkeys),'extra descriptor slot rejected')
# Stage-local dependencies remain acyclic: unused descriptors may stay unresolved.
for used in (postkeys,issuekeys):
 stage=copy.deepcopy(pending)
 for k in used:stage['descriptors'][k]=fixture['descriptors'][k]
 ck(ns['parameters'](stage,used)=={k:fixture['descriptors'][k]for k in used},'only stage-local pins required '+','.join(used))
baselines={n:read(OLD/n,d)for n,d in ns['BASELINES'].items()}
fragment=read(H/'current_base.py','768cba84ccec3d95317ccc03767e732dda4eea4df47338b71af16c9ec884e401').decode()
read(*ns['MIGRATION'])
post,postreport=ns['render_post'](fixture,baselines,fragment)
issue,issuereport=ns['render_issue'](fixture,baselines)
oldpost=baselines['review-writer.py'].decode();newpost=post['review-writer.py'].decode()
def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
a=defs(oldpost);b=defs(newpost);ck(set(a)==set(b)and len(a)==26,'same26 post definitions')
for name in a:ck(a[name]==b[name],'post definition byte-conserved '+name)
ck(b['current_base']==fragment.rstrip(),'exact current_base768c fragment unchanged')
changed=[];ot=ast.parse(oldpost);nt=ast.parse(newpost)
ck(len(ot.body)==len(nt.body),'post same module node count')
for old,new in zip(ot.body,nt.body):
 if ast.dump(old,include_attributes=False)!=ast.dump(new,include_attributes=False):
  ck(isinstance(old,ast.Assign)and isinstance(new,ast.Assign)and ast.dump(old.targets[0])==ast.dump(new.targets[0]),'post changed node only same-target assignment')
  changed.append(old.targets[0].id)
ck(set(changed)=={'H','SELF','OUT','ACCEPTANCE','COLLECTION','WRITER','WRITER_REVIEW','COMMAND','TERMINAL'}and len(changed)==9,'only actual nine changed post bindings; guard assignment identical')
ck(postreport['changed_module_assignments']==sorted(changed),'accurate actual-delta report')
assign=lambda s:{n.targets[0].id:ast.dump(n.value,include_attributes=False)for n in ast.parse(s).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
before_assign=assign(oldpost);after_assign=assign(newpost)
ck(before_assign['GUARD_COMMAND']==after_assign['GUARD_COMMAND'],'guard c2f assignment untouched')
for name in set(before_assign)-set(changed):ck(before_assign[name]==after_assign[name],'post unchanged module binding '+name)
oldtemplate=json.loads(baselines['post-command-template.json']);template=json.loads(post['post-command-template.json'])
expected=copy.deepcopy(oldtemplate);expected['argv'][5:8]=[str(ns['OUT']/'review-writer.py'),hashlib.sha256(post['review-writer.py']).hexdigest(),hashlib.sha256(post['review-writer.py']).hexdigest()]
ck(template==expected and len(template['argv'])==10 and template['argv'][-2:]==[None,None],'only template argv5/6/7 and unchanged exact10/two late args')
oldbuilder=baselines['build-post-request.py'].decode();builder=post['build-post-request.py'].decode()
builderrules=[
('persistent-string-promotion-gate-materialization-root-launch-v7','persistent-string-promotion-gate-materialization-root-launch-v8',3),
('persistent-string-promotion-gate-materialization-root-post-root-source-review-v7.json','persistent-string-promotion-gate-materialization-root-post-root-source-review-v8.json',1),
('persistent-string-promotion-gate-materialization-root-request-v7.json','persistent-string-promotion-gate-materialization-root-request-v8.json',1),
(ns['BASELINES']['review-writer.py'],hashlib.sha256(post['review-writer.py']).hexdigest(),1),
(ns['BASELINES']['post-command-template.json'],hashlib.sha256(post['post-command-template.json']).hexdigest(),2)]
inverse=builder
for old,new,count in reversed(builderrules):
 ck(inverse.count(new)==count,'post builder exact replacement count '+old[:40]);inverse=inverse.replace(new,old)
ck(inverse==oldbuilder and defs(builder)==defs(oldbuilder),'entire builder byte inverse and one helper unchanged')
oldissue=baselines['issue-request.py'].decode();newissue=issue['issue-request.py'].decode()
idefs=defs(oldissue);jdefs=defs(newissue);ck(set(idefs)==set(jdefs)and len(idefs)==3,'same3 issuer definitions')
for name in idefs:ck(idefs[name]==jdefs[name],'issuer helper byte-conserved '+name)
rules=issuereport['literal_substitutions'];ck(len(rules)==11 and sum(r['count']for r in rules)==12,'issuer exact11 rules/12 literal occurrences')
expected_rules=[
('persistent-string-promotion-gate-materialization-source-v4','persistent-string-promotion-gate-materialization-source-v5',1),
('persistent-string-promotion-gate-materialization-root-launch-v7','persistent-string-promotion-gate-materialization-root-launch-v8',1),
('persistent-string-promotion-gate-materialization-root-source-review-v4.json','persistent-string-promotion-gate-materialization-root-source-review-v5.json',1),
('persistent-string-promotion-final-boundary-review-root-capsule-v7.json','persistent-string-promotion-final-boundary-review-root-capsule-v8.json',1),
('persistent-string-promotion-final-boundary-review-v7/','persistent-string-promotion-final-boundary-review-v8/',1),
('persistent-string-promotion-final-boundary-review-root-actual-acceptance-v7.json','persistent-string-promotion-final-boundary-review-root-actual-acceptance-v8.json',1),
('persistent-string-promotion-gate-materialization-v7','persistent-string-promotion-gate-materialization-v8',1),
('persistent-string-promotion-gate-materialization-root-request-v7.json','persistent-string-promotion-gate-materialization-root-request-v8.json',2),
('43580c65ed0380f72aa769e4ccf51119d1c524cf9c3538cef2773d49eb4a661e',fixture['descriptors']['root_request']['sha256'],1),
('703b2a40e11be1febab1d9e66078339209122d2ab098375e90162d15c131a603',fixture['descriptors']['command']['sha256'],1),
('77fa577f7faf91b25215a5a897f5cc7dd82e15392caf75a16920d437c177d8fa',fixture['descriptors']['writer_review']['sha256'],1)]
ck(rules==[dict(old=a,new=b,count=c)for a,b,c in expected_rules],'independent closed issuer substitution list')
inverse=newissue
for old,new,count in reversed(expected_rules):ck(inverse.count(new)==count,'issuer literal multiplicity '+old[:40]);inverse=inverse.replace(new,old)
ck(inverse==oldissue,'issuer full source byte inverse')
ck(ast.dump(ast.parse(inverse),include_attributes=False)==ast.dump(ast.parse(oldissue),include_attributes=False),'issuer full AST inverse')
ck('expected_count<=16382 and expected_bytes<=2*2**30'in newissue and 'expected_count+2'in newissue,'unchanged issuer two-slot count and2GiB cap')
ck('persistent-string-promotion-boundary-bindings-v7/root-one-shot-gate.json'in newissue and 'a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1'in newissue,'fixed existing binding gate/preparation acceptance')
for record in (postreport,issuereport):ck(all(record[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete')),'generated source reports grant no authority')
main=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='main')
ms=ast.get_source_segment(raw.decode(),main)
ck(ms.index('refs=parameters(')<ms.index('files,report=')<ms.index('OUT.mkdir('),'runtime source-generation preconditions precede source outputs')
ck("read_source(row['path'],row['sha256'])"in ms and "review['checked_files'].get(refs['writer']['path'])==refs['writer']['sha256']"in ms,'real emission must authenticate external source refs and root writer coverage')
ck("for name in writes:need(not(OUT/name).exists()and not(OUT/name).is_symlink()"in ms and ".open('xb').write(raw)"in ms,'all target-source names prechecked then exclusive writes')
ck('read_source(*MIGRATION)'in ms and 'read_source(HERE/'in ms,'real emission authenticates migration/fragment source descriptors')
refusal=doc(C/'persistent-string-promotion-final-boundary-v7-root-refusal-disposition-v1.json','f7d1b81f79f473fa73b14262b873c6b5c0a1954af84c570ef2889681c1ca06b0')
peer=doc(C/'persistent-string-promotion-boundary-v7-refusal-independent-review-v1.json','c12200520ad8ef398e2ca381baf32b02a75034661f87c11e162e6acc64f8f39d')
ck(refusal['prior_root_review_not_authority_for_retry']is True and all(x['proof_acceptance']is False and x['full_port_complete']is False for x in (refusal,peer)),'frozen refusal context grants no retry/proof authority')
read(Path(__file__))
record={'schema':'persistent_string_promotion_root_post_generator_independent_source_review_v8','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'held_draft_independent; did not author this post/issuer generator','generator_review_passed':True,'blocking_findings':[],'generator':ref(H/'build-source.py'),'source_manifest':ref(H/'source-manifest.json'),'source_freeze':ref(H/'source-freeze.json'),'checked_files':dict(sorted(checked.items())),'checks':checks,'check_count':len(checks),'post_changed_module_bindings':sorted(changed),'post_definitions_byte_identical':26,'issuer_definitions_byte_identical':3,'issuer_literal_rules':11,'issuer_literal_occurrences':12,'post_builder_full_inverse_verified':True,'stage_specific_pending_parameters_rejected':True,'scope':'Only frozen source and finite refusal metadata reviewed. Selected pure generator renderers were evaluated with external fictional writer/source-review/template descriptors. Writer V5 code was not read/reviewed here because this reviewer authored it. No operational helper, current_base projection, issuer/post entry point, process/resource/payload read, source output emission or actual request occurred. Only the generator is cleared within this bounded scope; concrete generated source requires later exact comparison.','external_writer_source_independently_reviewed_here':False,'concrete_runtime_sources_generated':False,'final_concrete_source_review_pending':True,'operational_entrypoints_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
rr=save(OWN/'review.json',record);print(json.dumps({'review':rr,'checks':len(checks),'checked_files':len(checked),'generator_review_passed':True,'final_concrete_source_review_pending':True,'full_port_complete':False},sort_keys=True))

