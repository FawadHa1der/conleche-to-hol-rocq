"""Narrow final four-source reproduction; external writer algorithm not reviewed here."""
import ast,copy,hashlib,json,re,datetime
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-gate-materialization-root-post-source-v8';CON=H/'concrete-source-v1'
PREV=E/'persistent-string-promotion-gate-materialization-root-post-independent-source-v8'
OWN=E/'persistent-string-promotion-gate-materialization-root-post-independent-source-v8-final'
O=E/'persistent-string-promotion-gate-materialization-root-launch-v8';OLD=E/'persistent-string-promotion-gate-materialization-root-launch-v7'
checked={};checks=[]
def ck(v,label):
 assert v,label
 checks.append(label)
def read(p,d=None):
 b=Path(p).read_bytes();s=hashlib.sha256(b).hexdigest();ck(d is None or d==s,'SHA '+str(p));checked[str(p)]=s;return b
def doc(p,d=None):return json.loads(read(p,d))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def save(p,v):
 b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
prior=doc(PREV/'review.json','4183b6231c9059b4bef2c230f8946d19e3b9228bf321def1b5eed999ec63a66a')
pm=doc(PREV/'manifest.json','d234561bbe123ab242844f15a3c1168314bf8551d734927dfc87fdd07ab8b156')
pf=doc(PREV/'freeze.json','4d0765490572e95226f7c820be2e6e6b973750a59cc52cbdba402526257ee336')
ck(prior['generator_review_passed']is True and prior['blocking_findings']==[],'prior independent generator clear')
ck(pf['manifest']==ref(PREV/'manifest.json')and pf['review']==ref(PREV/'review.json'),'generator peer freeze joined')
# Reuse reviewed generator findings; hash only its directly selected source and declared author closure.
am=doc(CON/'manifest.json','2384e2b227ae1f63c7a6a479508dc5b89cdf3dfebcdb9bbaf91eb24cede6ebb4')
af=doc(CON/'freeze.json','881f285f452e465afa17e79113642dcac47d79e08dcf7b13921b37b98ca97ab1')
ck(af['manifest']==ref(CON/'manifest.json')and am['file_count']==len(am['files'])==30,'final author30-pin closure')
for p,d in am['files'].items():ck(len(read(p,d))==am['file_sizes'][p],'author finite pin byte size')
params=doc(CON/'parameters.json','0d9581766181edab9353a09169a9a29270159ed13d82b58c4b23015d50c87cbb')
gen=read(H/'build-source.py','df0481aa9fbf5a6068659390511bc8b52e663de4f2a5cbd281b5b1c69314ae88')
tree=ast.parse(gen);names={'need','digest','encode','descriptor','parameters','replace_once','definitions','replace_definition','replace_globals','conserve_post','render_post','render_issue'}
nodes=[n for n in tree.body if isinstance(n,ast.Assign)or isinstance(n,ast.FunctionDef)and n.name in names]
ck({n.name for n in nodes if isinstance(n,ast.FunctionDef)}==names,'only pure generator functions selected; no read_source/main')
ns={'ast':ast,'copy':copy,'hashlib':hashlib,'json':json,'re':re,'Path':Path}
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure final source reproduction>','exec'),ns)
refs=params['descriptors']
for name,descriptor in refs.items():read(descriptor['path'],descriptor['sha256'])
writerroot=doc(refs['writer_review']['path'],'767ba2be785339b5fe38163152edc40ce41408a9a19a539a97f8ac9a5ab9566e')
ck(writerroot['issuer']=='root'and writerroot['source_review_passed']is True and writerroot['blocking_findings']==[],'external writer root clearance authenticated')
ck(all(writerroot['checked_files'].get(r['path'])==r['sha256']for k,r in refs.items()if k!='writer_review'),'external writer root map covers exact source/template/preparation dependencies')
ck(all(writerroot[k]is False for k in ('proof_acceptance','full_port_complete','execution_authorization','compiler_launch_authorized')),'writer source clearance no runtime authority')
prep=doc(refs['preparation_acceptance']['path'],'a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1')
ck(prep['actual_full_preparation_accepted']is True and prep['issuer']=='root'and prep['proof_acceptance']is prep['full_port_complete']is False,'unchanged already accepted preparation metadata')
ck(refs['guard_command']['sha256']=='c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42','unchanged guard c2f')
baselines={n:read(OLD/n,d)for n,d in ns['BASELINES'].items()}
fragment=read(H/'current_base.py','768cba84ccec3d95317ccc03767e732dda4eea4df47338b71af16c9ec884e401').decode()
post,pr=ns['render_post'](params,baselines,fragment);issue,ir=ns['render_issue'](params,baselines)
expected={**post,**issue}
pins={'review-writer.py':'33b6796d7771e5747cf3486bcc0d6de2deeac353d5d5525d1027e03c2b506cde','post-command-template.json':'6193ac29c3abfe9eb8fd57f1e614d993a2d8ce0d171bddc77b7bcde46d0f9178','build-post-request.py':'4c382f468db688b771f8a9943fb73efa71143b5874d1db255f4f69a1ef5871ee','issue-request.py':'b01901d4e6791041e1fea723b04e97f1707d3cad026f66358b2c5e2654af036e'}
for n,d in pins.items():
 actual=read(O/n,d);ck(actual==expected[n],'exact concrete-source reproduction '+n)
ck(af['outputs']=={str(O/n):d for n,d in pins.items()},'author freeze exact4 output map')
for stage,report,keys in [('post',pr,('writer','writer_review','command','guard_command','terminal')),('issue',ir,('root_request','command','writer_review','preparation_acceptance'))]:
 report['parameters']=ref(CON/'parameters.json');report['generator']=ref(H/'build-source.py');report['source_descriptors']=ns['parameters'](params,keys)
 actual=doc(O/(stage+'-source-conservation.json'));ck(actual==report,'complete actual source conservation report '+stage)
def defs(raw):
 s=raw.decode();return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
for n,count in [('review-writer.py',26),('issue-request.py',3),('build-post-request.py',1)]:
 before=defs(baselines[n]);after=defs(expected[n]);ck(set(before)==set(after)and len(before)==count,'same definition set '+n)
 for name in before:ck(before[name]==after[name],'final helper bytes unchanged '+n+':'+name)
postbefore=ast.parse(baselines['review-writer.py']);postafter=ast.parse(post['review-writer.py']);changed=[]
ck(len(postbefore.body)==len(postafter.body),'same post module node count')
for a,b in zip(postbefore.body,postafter.body):
 if ast.dump(a,include_attributes=False)!=ast.dump(b,include_attributes=False):
  ck(isinstance(a,ast.Assign)and isinstance(b,ast.Assign)and ast.dump(a.targets[0])==ast.dump(b.targets[0]),'only post module binding changes')
  changed.append(a.targets[0].id)
ck(set(changed)=={'H','SELF','OUT','ACCEPTANCE','COLLECTION','WRITER','WRITER_REVIEW','COMMAND','TERMINAL'}and len(changed)==9,'exact9 actual post changes')
ck(defs(post['review-writer.py'])['current_base']==fragment.rstrip(),'current_base768c exact')
oldtemplate=json.loads(baselines['post-command-template.json']);newtemplate=json.loads(post['post-command-template.json']);want=copy.deepcopy(oldtemplate);want['argv'][5:8]=[str(O/'review-writer.py'),pins['review-writer.py'],pins['review-writer.py']]
ck(newtemplate==want and len(newtemplate['argv'])==10 and newtemplate['argv'][-2:]==[None,None],'exact template3source slots and2late args unchanged')
# Whole issuer inverse binds the already independently reviewed closed literal list.
inverse=issue['issue-request.py'].decode();rules=ir['literal_substitutions']
ck(len(rules)==11 and sum(x['count']for x in rules)==12,'closed11issuer rules12occurrences')
for x in reversed(rules):ck(inverse.count(x['new'])==x['count'],'actual issuer literal multiplicity');inverse=inverse.replace(x['new'],x['old'])
ck(inverse.encode()==baselines['issue-request.py'],'full actual issuer byte inverse')
ck(ast.dump(ast.parse(inverse),include_attributes=False)==ast.dump(ast.parse(baselines['issue-request.py']),include_attributes=False),'full actual issuer AST inverse')
issuer=issue['issue-request.py'].decode()
ck('expected_count<=16382 and expected_bytes<=2*2**30'in issuer and 'expected_count+2'in issuer,'unchanged issuer16382+2/2GiB cap')
ck('persistent-string-promotion-boundary-bindings-v7/root-one-shot-gate.json'in issuer and refs['preparation_acceptance']['sha256']in issuer,'actual preparationV7 and existing gate destination untouched')
# Preservation follows exact definition equality, rather than exercising operational functions.
ck(defs(baselines['review-writer.py'])['verify']==defs(post['review-writer.py'])['verify'],'full terminal/identity120s/cap predicates inherited unchanged')
oldpost=doc(C/'persistent-string-promotion-gate-materialization-root-post-independent-source-review-v7.json','ff7f18870b9b42c1fcd826b6e7ea2411c21c1495926c4709854c169adf6cebaf')
oldissuer=doc(C/'persistent-string-promotion-gate-materialization-issuer-independent-source-review-v7.json','4ffbf4690e1e1e1032706b0f3efeea43f2719973cb634366f7214783397ad333')
read(Path(__file__))
detail={'schema':'persistent_string_promotion_v8_concrete_post_issuer_independent_details_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checks':checks,'check_count':len(checks),'checked_files':dict(sorted(checked.items())),'generator_and_projection_prior_review':ref(PREV/'review.json'),'author_manifest':ref(CON/'manifest.json'),'author_freeze':ref(CON/'freeze.json'),'author_checks_bound_not_rerun':af['checks'],'sources':{n:ref(O/n)for n in pins},'actual_preparation_acceptance':refs['preparation_acceptance'],'external_writer_root_review':refs['writer_review'],'exact_four_source_reproduction':True,'post_definitions_conserved':26,'issuer_definitions_conserved':3,'builder_definitions_conserved':1,'post_changed_module_bindings':sorted(changed),'issuer_literal_rules':11,'issuer_literal_occurrences':12,'scope':'Narrow final generator-based four-source reproduction and bounded source/metadata authentication. External writer source bytes/templates were hashed as dependencies covered by separately issued root767ba; writer algorithm was not reviewed here because this reviewer authored it. No operational helper, issuer/post/writer/guard entrypoint, process/resource lookup, payload-map entry or physical capture was executed/read. Existing acceptancea263 is authenticated metadata, not a new actual acceptance.','operational_entrypoints_executed':False,'writer_algorithm_reviewed_here':False,'payload_or_process_reads':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
rr=save(OWN/'details.json',detail)
print(json.dumps({'details':rr,'checks':len(checks),'checked_files':len(checked),'all_four_sources_reproduced':True,'full_port_complete':False},sort_keys=True))

