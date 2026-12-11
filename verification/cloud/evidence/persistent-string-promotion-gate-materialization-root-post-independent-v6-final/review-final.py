"""Independent final post-source comparison only; no operational source execution."""
import ast,copy,hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-gate-materialization-root-post-source-v6'
O=E/'persistent-string-promotion-gate-materialization-root-launch-v6'
OLD=E/'persistent-string-promotion-gate-materialization-root-launch-v5'
HERE=E/'persistent-string-promotion-gate-materialization-root-post-independent-v6-final'
checked={};checks=[]
def check(name,condition):assert condition,name;checks.append(name)
def read(path,pin):
    raw=path.read_bytes();got=hashlib.sha256(raw).hexdigest();check('exact pin '+str(path),got==pin);checked[str(path)]=got;return raw
def record(path,value):
    raw=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with path.open('xb')as f:f.write(raw)
    return {'path':str(path),'sha256':hashlib.sha256(raw).hexdigest()}
generator=read(H/'build-source.py','6ddc70f9742bb83a62487e05347dd30bdd8cfffdf6bc16b5149e620fd70e2c3f')
fragment=read(H/'current_base.py','d857beec77ce2bee54cfc9c8b17ca90472a374f8b994472439e16f2f2bb5cc5c')
params=json.loads(read(H/'parameters.post-resolved.json','0a52f7182ecdb09558ac7692c4a9c18ea106c97d204bf211ac94f72012699011'))
report=json.loads(read(O/'post-source-conservation.json','a6d9b2e348395a3cce93097f2587e3d88077cb382718da2afafba80184ad80ef'))
actual={name:read(O/name,pin)for name,pin in {'review-writer.py':'7c8115a46629987a984115b980b5b05fd27e707929825efb071e15c9f55e41d0','post-command-template.json':'5557aa30a2b1a329a926f0fce73a3f22883457a0be5f83077880404867893cf5','build-post-request.py':'ae21b55b31079659b342720e1c593550bff3bee6d48585a6b9bc062ab4c33464'}.items()}
old={name:read(OLD/name,pin)for name,pin in {'review-writer.py':'401742d78cbdd037756d4cc14067377bd4619de675365d0caf5b844f000f99e4','build-post-request.py':'2a1852654432dd0b68f57e8183f6b325e0d0564faf03a6ee42596144ba57d38f','post-command-template.json':'c5ff6aac2d83d8a6c188295058f4d9282b83646b59df219561df943836066dba'}.items()}
prior=E/'persistent-string-promotion-gate-materialization-root-post-independent-v6/review.json'
read(prior,'3a226bf49c7b82046b7509549bc14e1c65039bb980511631103c2328b60c3633')
for label,row in params['descriptors'].items():
    if row is not None:read(Path(row['path']),row['sha256'])
check('actual capture acceptance remains unresolved',params['descriptors']['preparation_acceptance']is None)
review=json.loads(Path(params['descriptors']['writer_review']['path']).read_bytes())
check('actual source review clearance false authority',review['source_review_passed']is True and review['blocking_findings']==[] and review['proof_acceptance']is review['full_port_complete']is False)
check('source review binds writer source',review['checked_files'][params['descriptors']['writer']['path']]==params['descriptors']['writer']['sha256'])
# Evaluate only literal module assignments and already-reviewed pure render functions.
ns={'Path':Path,'ast':ast,'copy':copy,'hashlib':hashlib,'json':json,'re':re}
names={'need','digest','encode','descriptor','parameters','definitions','replace_definition','replace_globals','conserve_post','render_post'}
nodes=[n for n in ast.parse(generator).body if isinstance(n,ast.Assign)or(isinstance(n,ast.FunctionDef)and n.name in names)]
check('no generator main or source reader executed',not any(isinstance(n,ast.FunctionDef)and n.name in ['main','read_source']for n in nodes))
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<reviewed pure source renderer>','exec'),ns)
expected,render_report=ns['render_post'](params,old,fragment.decode())
for name in actual:check('byte exact already-reviewed render '+name,expected[name]==actual[name])
# Independent text/AST comparison, not solely the author's conservation helper.
oldtree=ast.parse(old['review-writer.py']);newtree=ast.parse(actual['review-writer.py'])
defs=lambda tree:{n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
od=defs(oldtree);nd=defs(newtree)
check('same 26 definitions',od.keys()==nd.keys()and len(nd)==26)
for name in od:
    if name!='current_base':check('byte-identical old definition '+name,ast.get_source_segment(old['review-writer.py'].decode(),od[name])==ast.get_source_segment(actual['review-writer.py'].decode(),nd[name]))
check('exact previously reviewed current_base fragment',ast.dump(nd['current_base'],include_attributes=False)==ast.dump(ast.parse(fragment).body[0],include_attributes=False))
changed={'H','SELF','OUT','ACCEPTANCE','COLLECTION','WRITER','WRITER_REVIEW','COMMAND','GUARD_COMMAND','TERMINAL'}
def projection(tree):
    return [ast.dump(n,include_attributes=False)for n in tree.body if not(isinstance(n,ast.FunctionDef)and n.name=='current_base')and not(isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in changed)]
check('all other module AST identical',projection(oldtree)==projection(newtree))
globals_ns={'Path':Path}
assignments=[n for n in newtree.body if isinstance(n,ast.Assign)]
exec(compile(ast.Module(body=assignments,type_ignores=[]),'<pure candidate globals>','exec'),globals_ns)
expected_refs={'WRITER':'writer','WRITER_REVIEW':'writer_review','COMMAND':'command','GUARD_COMMAND':'guard_command','TERMINAL':'terminal'}
for name,label in expected_refs.items():
    row=params['descriptors'][label];check('fixed descriptor interface '+name,globals_ns[name]==(Path(row['path']),row['sha256']))
check('fresh self/output/acceptance/collection interfaces',globals_ns['SELF']==O/'review-writer.py'and globals_ns['OUT']==E/'persistent-string-promotion-gate-materialization-root-post-v6'and globals_ns['ACCEPTANCE']==C/'persistent-string-promotion-gate-materialization-root-actual-acceptance-v6.json'and globals_ns['COLLECTION']==O/'tool-terminal-collection.json')
template=json.loads(actual['post-command-template.json']);prior_template=json.loads(old['post-command-template.json']);argv=template['argv']
check('exact ten arguments with only two late digests',len(argv)==10 and [i for i,v in enumerate(argv)if v is None]==[8,9])
check('exact duplicated source digest routing',argv[5:8]==[str(O/'review-writer.py'),checked[str(O/'review-writer.py')],checked[str(O/'review-writer.py')]])
comparison=copy.deepcopy(template);comparison['argv'][5:8]=prior_template['argv'][5:8]
check('only template argv 5 6 7 changed',comparison==prior_template)
builder=actual['build-post-request.py'].decode()
for before,after in [('persistent-string-promotion-gate-materialization-root-launch-v5','persistent-string-promotion-gate-materialization-root-launch-v6'),('persistent-string-promotion-gate-materialization-root-post-root-source-review-v5.json','persistent-string-promotion-gate-materialization-root-post-root-source-review-v6.json'),('persistent-string-promotion-gate-materialization-root-request-v5.json','persistent-string-promotion-gate-materialization-root-request-v6.json'),(checked[str(OLD/'review-writer.py')],checked[str(O/'review-writer.py')]),(checked[str(OLD/'post-command-template.json')],checked[str(O/'post-command-template.json')])]:builder=builder.replace(after,before)
check('request builder inverse literal changes recover exact old source',builder.encode()==old['build-post-request.py'])
check('source report exact candidate file map',report['files']=={str(O/name):checked[str(O/name)]for name in actual})
check('source report exact reviewed descriptor map',report['source_descriptors']=={label:params['descriptors'][label]for label in expected_refs.values()})
manifest=json.loads(read(H/'post-candidate-manifest.json','48e2f5e827053a68308930d11f23c0e5b1c390827f62ee0ca5a357f9290ca9b2'))
freeze=json.loads(read(H/'post-candidate-freeze.json','a4e5cad081e4d9ae22d5ecbbebbae5e116c29b66fe68cf938874ba78e2ba91c5'))
check('finite frozen source closure has 30 files',manifest['file_count']==len(manifest['files'])==len(manifest['file_sizes'])==30)
total=0
for path,pin in manifest['files'].items():
    raw=read(Path(path),pin);check('manifest exact source byte count '+path,len(raw)==manifest['file_sizes'][path]);total+=len(raw)
check('manifest exact source total bytes',total==manifest['total_bytes'])
check('frozen source closure claims no issue or runtime',manifest['issue_source_included']is False and manifest['runtime_payload_map_read']is False and freeze['actual_post_request_or_runtime_executed']is False and freeze['issue_source_pending_actual_capture_acceptance']is True)
checked[str(Path(__file__))]=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
result={'schema':'persistent_string_promotion_root_post_v6_final_independent_source_review_v1','scope':'Final parent-authored post-helper source candidate compared with previously independently reviewed generator and projection fragment; not an independent review of child-authored writer V3.','source_review_passed':True,'blocking_findings':[],'checks':checks,'checks_count':len(checks),'checked_files':dict(sorted(checked.items())),'generator_and_projection_prior_review':{'path':str(prior),'sha256':checked[str(prior)]},'actual_operational_source_executed':False,'actual_payload_or_process_reads':False,'actual_writer_review_or_gate_run':False,'actual_capture_acceptance_resolved':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
ref=record(HERE/'review.json',result);print(json.dumps({'review':ref,'checks':len(checks),'checked_files':len(checked),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
