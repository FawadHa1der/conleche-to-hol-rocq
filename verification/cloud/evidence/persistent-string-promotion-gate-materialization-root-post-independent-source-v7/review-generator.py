"""Independent source/fictional review. No target helper entrypoint is executed."""
import ast,copy,datetime,hashlib,json,re
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-gate-materialization-root-post-source-v7';O=E/'persistent-string-promotion-gate-materialization-root-post-independent-source-v7'
checked={};checks=[];findings=[]
def check(name,value):
 if not value:raise ValueError(name)
 checks.append(name)
def reject(name,fn):
 try:fn()
 except (ValueError,AssertionError,TypeError,KeyError):checks.append('refused '+name)
 else:raise ValueError('accepted '+name)
def read(p,h=None):
 p=Path(p);check('finite source path '+p.name,p.is_relative_to(C)and p.suffix in('.py','.json','.md')and not p.is_symlink());b=p.read_bytes()
 s=hashlib.sha256(b).hexdigest();check('bounded exact source '+p.name,len(b)<=16*1024**2 and(h is None or s==h));checked[str(p)]=s;return b
def parts(source):return {n.name:(n,ast.get_source_segment(source,n))for n in ast.parse(source).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def main():
 freeze=json.loads(read(H/'source-freeze.json','d57dcf030cab529c3380b8c0e0a66861f483f1ac41c8fa9c1e6fce3b9ca700cd'))
 manifest=json.loads(read(H/'source-manifest.json','b13e3f4d819decc69eafd681b4e888a9cdfc2bdd8585cb77e97916e8d93e019b'))
 check('frozen manifest binding',freeze['manifest']['sha256']==checked[str(H/'source-manifest.json')]and manifest['file_count']==17)
 for path,sha in manifest['files'].items():check('frozen file size '+Path(path).name,len(read(path,sha))==manifest['file_sizes'][path])
 source=read(H/'build-source.py','e2695815f6913d6f29c4d7378ed6b612895e929bab0a7cfd69e74ca46d1340e7').decode()
 nodes=[n for n in ast.parse(source).body if isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef))]
 ns={'__name__':'_independent_pure_generator','__file__':str(H/'build-source.py')};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<independent-renderer-definitions>','exec'),ns)
 baseline={n:read(ns['OLD']/n,h)for n,h in ns['BASELINES'].items()};fragment=read(H/'current_base.py','768cba84ccec3d95317ccc03767e732dda4eea4df47338b71af16c9ec884e401').decode()
 pending=json.loads(read(H/'parameters.pending.json'));check('all future hashes unresolved',all(v['sha256']is None for v in pending['descriptors'].values()))
 params=copy.deepcopy(pending)
 for i,v in enumerate(params['descriptors'].values()):v['sha256']=f'{i+101:064x}'
 for stage,keys in [('post',('writer','writer_review','command','guard_command','terminal')),('issue',('root_request','command','writer_review','preparation_acceptance'))]:
  reject(stage+' unresolved real bindings',lambda keys=keys:ns['parameters'](pending,keys))
  for name in keys:
   for value in (None,True,'F'*64,'a'*63):
    p=copy.deepcopy(params);p['descriptors'][name]['sha256']=value;reject(stage+' invalid '+name+' '+repr(value),lambda p=p,keys=keys:ns['parameters'](p,keys))
   p=copy.deepcopy(params);p['descriptors'][name]['path']='/fictional/wrong';reject(stage+' wrong closed path '+name,lambda p=p,keys=keys:ns['parameters'](p,keys))
 rendered,report=ns['render_post'](params,baseline,fragment);issued,issue_report=ns['render_issue'](params,baseline)
 old=baseline['review-writer.py'].decode();new=rendered['review-writer.py'].decode();before,after=parts(old),parts(new)
 check('26 post definitions unchanged in number',before.keys()==after.keys()and len(before)==26)
 for name,(node,text)in before.items():
  if name not in ('current_base','inventory_and_journals'):check('byte identical post definition '+name,after[name][1]==text)
 check('inventory comparator sole change',after['inventory_and_journals'][1]==before['inventory_and_journals'][1].replace('0<len(pins)<=8192','0<len(pins)<=16384'))
 expected_fragment=before['current_base'][1].replace('V11','V12').replace('source-v11','source-v12').replace('acd8f18fc7a561196bc0b4eec6b6198732d0200230f62afc998695c94ff7417f','520c1f0bd857c175ce05ad1edb3e0018a0fdda50c9745643e4525d815a9fa9b0').replace('V6','V7').replace('promotion_v6_recovery_source_plan_v1','promotion_v7_recovery_source_plan_v1')
 check('independent current-base literal derivation',fragment.strip()==expected_fragment==after['current_base'][1])
 def assignments(s):return {n.targets[0].id:n for n in ast.parse(s).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
 aa,bb=assignments(old),assignments(new);changed={k for k in aa if ast.dump(aa[k],include_attributes=False)!=ast.dump(bb[k],include_attributes=False)}
 check('exact ten closed post assignments',changed=={'H','SELF','OUT','ACCEPTANCE','COLLECTION','WRITER','WRITER_REVIEW','COMMAND','GUARD_COMMAND','TERMINAL'})
 numeric=lambda s:[n.value for n in ast.walk(ast.parse(s))if isinstance(n,ast.Constant)and type(n.value)is int and n.value==120]
 check('all120 second freshness checks unchanged',numeric(old)==numeric(new)and len(numeric(new))==2)
 ot=json.loads(baseline['post-command-template.json']);nt=json.loads(rendered['post-command-template.json']);compare=copy.deepcopy(nt);compare['argv'][5:8]=ot['argv'][5:8]
 check('only post argv slots5,6,7 changed',compare==ot and nt['argv'][-2:]==[None,None]and len(nt['argv'])==10)
 check('both post self hashes exact',nt['argv'][6]==nt['argv'][7]==hashlib.sha256(rendered['review-writer.py']).hexdigest())
 old_issue=baseline['issue-request.py'].decode();new_issue=issued['issue-request.py'].decode();check('all3 issuer helper bodies byte identical',{k:v[1]for k,v in parts(old_issue).items()}=={k:v[1]for k,v in parts(new_issue).items()}and len(parts(old_issue))==3)
 check('issuer exact5CLI values remain',"assert len(sys.argv)==6"in new_issue)
 # Independently locate the actual top-level count assertion; no target module execution.
 issue_tree=ast.parse(new_issue);count_asserts=[n for n in issue_tree.body if isinstance(n,ast.Assert)and any(isinstance(v,ast.Compare)and isinstance(v.left,ast.Name)and v.left.id=='expected_count'and len(v.ops)==1 and isinstance(v.ops[0],ast.LtE)for v in ast.walk(n.test))]
 check('one closed issuer count assertion',len(count_asserts)==1)
 expr=compile(ast.Expression(body=count_asserts[0].test),'<fictional-issuer-count>','eval')
 results={str(n):eval(expr,{}, {'expected_count':n,'expected_bytes':1})for n in (8190,8191,12274,16382,16383)}
 check('blocking old8190 limit reproduced',results=={'8190':True,'8191':False,'12274':False,'16382':False,'16383':False})
 findings.append({'severity':'blocking','id':'issuer_capsule_count_ceiling','source':str(H/'build-source.py'),'detail':'render_issue leaves expected_count<=8190; actual declared closure exceeds12274, so issuer rejects before issuance. Preserve total16384 by changing only capsule cap8190 to16382, reserving two capsule/report leaves.','required_change':'exact issuer top-level count literal8190→16382; preserve2GiB byte bound and3 helper bodies'})
 migration=read(*ns['MIGRATION']).decode();recipe_path=C/'persistent-string-promotion-launch-candidate-v7.json';recipe=json.loads(read(recipe_path,'183ed42735688f875bb58e58bc84b6473ce6462b536bc7f2eed061658be8d1f2'))
 pure={k:v[0]for k,v in parts(old).items()if k in ('need','compact','same','ref')};scope={'json':json};exec(compile(ast.Module(body=list(pure.values()),type_ignores=[]),'<original-type-sensitive-helpers>','exec'),scope)
 current=next(n for n in ast.parse(migration).body if isinstance(n,ast.FunctionDef)and n.name=='v12_current_plan');mn={'require':scope['need'],'same_json':scope['same']};exec(compile(ast.Module(body=[current],type_ignores=[]),'<pure-v12-plan>','exec'),mn)
 pn={**scope,'E':PurePosixPath(str(E)),'ast':ast};exec(compile(ast.parse(fragment),'<independent-current-base>','exec'),pn)
 rr={'path':str(recipe_path),'sha256':checked[str(recipe_path)]};plan={'recipe':rr,'current_recipe':rr};base={'resource_contract':copy.deepcopy(recipe['resource_contract']),'driver_sha256':recipe['producer']['sha256'],'partial_certificate_sha256':recipe['baseline_partial_result']['sha256'],'expected_reuse':577,'expected_fresh':117,'original583_evidence':{'fictional':'unchanged'}}
 class Memory:
  def __init__(self):self.value=copy.deepcopy(recipe)
  def raw(self,r):check('current-base exact migration read',r=={'path':str(ns['MIGRATION'][0]),'sha256':ns['MIGRATION'][1]});return migration.encode()
  def doc(self,r):check('current-base exact recipe read',r==rr);return copy.deepcopy(self.value)
 mat={'ref':lambda k:{'path':str(ns['MIGRATION'][0]),'sha256':ns['MIGRATION'][1]}if k=='source_migration'else None}
 memory=Memory();projected=pn['current_base'](memory,mat,plan,base);check('same V12 projection with real strict same semantics',scope['same'](projected,mn['v12_current_plan'](base,plan,recipe)))
 check('predecessor original583 evidence unchanged',projected['original583_evidence']==base['original583_evidence'])
 for name,mutation in [('old schema',lambda r:r.update(schema='persistent_string_promotion_v6_recovery_source_plan_v1')),('resource int-to-float',lambda r:r['resource_contract']['fixed_arguments'].update(compile_seconds=300.0)),('changed resource',lambda r:r['resource_contract']['fixed_arguments'].update(compile_seconds=301)),('changed origin',lambda r:r['baseline_partial_result'].update(sha256='0'*64)),('changed producer',lambda r:r['producer'].update(sha256='0'*64)),('changed reuse',lambda r:r.update(expected_reuse=578)),('changed fresh',lambda r:r.update(expected_fresh=118))]:
  memory=Memory();mutation(memory.value);reject(name,lambda:pn['current_base'](memory,mat,plan,base))
 value={'schema':'persistent_string_promotion_v7_post_generator_independent_source_review_v1','reviewer':'gen5_route_author','source_only':True,'generator':freeze['generator'],'fragment':freeze['fragment'],'author_manifest':freeze['manifest'],'author_freeze':{'path':str(H/'source-freeze.json'),'sha256':checked[str(H/'source-freeze.json')]},'checks_passed':len(checks),'checks':checks,'checked_files':checked,'blocking_findings':findings,'source_review_passed':False,'final_concrete_source_comparison_pending':True,'source_rendered_in_memory_only':True,'actual_helpers_or_issuer_executed':False,'physical_payload_or_process_reads':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 p=O/'review-attempt01.json';raw=(json.dumps(value,indent=2,sort_keys=True)+'\n').encode();p.open('xb').write(raw)
 print(json.dumps({'review':{'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()},'checks':len(checks),'blocking_findings':len(findings),'full_port_complete':False}))
if __name__=='__main__':main()
