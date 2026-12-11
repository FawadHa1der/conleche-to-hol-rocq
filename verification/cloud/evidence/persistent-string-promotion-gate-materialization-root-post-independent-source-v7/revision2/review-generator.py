"""Independent exact correction and reserve-boundary source review."""
import ast,copy,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-gate-materialization-root-post-source-v7';N=H/'revision2';O=Path(__file__).resolve().parent
checked={};checks=[]
def check(name,value):
 if not value:raise ValueError(name)
 checks.append(name)
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.suffix in('.py','.json','.md')and not p.is_symlink();b=p.read_bytes();s=hashlib.sha256(b).hexdigest();assert len(b)<=16*1024**2 and(h is None or s==h);checked[str(p)]=s;return b
def load(raw,file):
 ns={'__name__':'_independent_pure_successor','__file__':str(file)};nodes=[n for n in ast.parse(raw).body if isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef))]
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure-successor-generator>','exec'),ns);return ns
def main():
 previous=json.loads(read(O.parent/'review.json','5c6418a6140f6bf4a4b4da4c81530e809cbebdb16570a13fd859041dfb693722'))
 check('prior independent review has exactly count blocker',previous['checks_passed']==182 and len(previous['blocking_findings'])==1 and previous['blocking_findings'][0]['id']=='issuer_capsule_count_ceiling')
 freeze=json.loads(read(N/'source-freeze.json','5c3dfaa1097a2a93032fb2b53ff6ef1bf654dd8a9a818a4feba323f1a19c9fef'))
 manifest=json.loads(read(N/'source-manifest.json','5ff84230faf77ea5a94a9e501ce9de579b2ae252ea950a9da6d92ee0101fe628'))
 check('new freeze joins manifest',freeze['manifest']['sha256']==checked[str(N/'source-manifest.json')]and manifest['file_count']==22)
 for p,sha in manifest['files'].items():check('exact sealed finite pin '+Path(p).name,len(read(p,sha))==manifest['file_sizes'][p])
 old=read(H/'build-source.py','e2695815f6913d6f29c4d7378ed6b612895e929bab0a7cfd69e74ca46d1340e7').decode();new=read(N/'build-source.py','0e2c67b30701911a1e1effd7aba0a4d8e702357793f1ce9f676366e8cef71afe').decode()
 expected=old.replace("HERE=E/'persistent-string-promotion-gate-materialization-root-post-source-v7'","HERE=E/'persistent-string-promotion-gate-materialization-root-post-source-v7'/'revision2'")
 needle="    substitutions=(\n";assert expected.count(needle)==1;expected=expected.replace(needle,needle+"        ('expected_count<=8190','expected_count<=16382',1),\n")
 check('generator only HERE and exact count rule changed',new==expected)
 a,b=load(old,H/'build-source.py'),load(new,N/'build-source.py')
 pending=json.loads(read(N/'parameters.pending.json'));check('all actual hashes stay null',all(v['sha256']is None for v in pending['descriptors'].values()))
 params=copy.deepcopy(pending)
 for i,v in enumerate(params['descriptors'].values()):v['sha256']=f'{i+201:064x}'
 baseline={n:read(b['OLD']/n,h)for n,h in b['BASELINES'].items()};fragment=read(N/'current_base.py','768cba84ccec3d95317ccc03767e732dda4eea4df47338b71af16c9ec884e401').decode()
 old_post,_=a['render_post'](params,baseline,fragment);new_post,_=b['render_post'](params,baseline,fragment)
 check('all three post emitted bytes unchanged for identical fictional pins',old_post==new_post)
 old_issue,_=a['render_issue'](params,baseline);new_issue,report=b['render_issue'](params,baseline)
 before=old_issue['issue-request.py'];after=new_issue['issue-request.py'];check('issuer only count literal changed',before.count(b'expected_count<=8190')==1 and after==before.replace(b'expected_count<=8190',b'expected_count<=16382'))
 def definitions(raw):return {n.name:ast.get_source_segment(raw.decode(),n)for n in ast.parse(raw).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 check('all3 issuer helper bodies unchanged',definitions(before)==definitions(after)and len(definitions(after))==3)
 tree=ast.parse(after);assertions=[n for n in tree.body if isinstance(n,ast.Assert)and any(isinstance(v,ast.Compare)and isinstance(v.left,ast.Name)and v.left.id=='expected_count'and len(v.ops)==1 and isinstance(v.ops[0],ast.LtE)for v in ast.walk(n.test))]
 check('one exact capsule count/byte assertion',len(assertions)==1 and ast.unparse(assertions[0].test)=='expected_count <= 16382 and expected_bytes <= 2 * 2 ** 30')
 expr=compile(ast.Expression(body=assertions[0].test),'<only-fictional-count-assertion>','eval')
 for count,accepted in [(8190,True),(8191,True),(12274,True),(16381,True),(16382,True),(16383,False),(16384,False)]:check('capsule count boundary '+str(count),eval(expr,{}, {'expected_count':count,'expected_bytes':1})is accepted)
 for size,accepted in [(2*2**30-1,True),(2*2**30,True),(2*2**30+1,False)]:check('unchanged byte boundary '+str(size),eval(expr,{}, {'expected_count':16382,'expected_bytes':size})is accepted)
 check('two reserved leaves exactly reach writer ceiling',16382+2==16384 and "'writer_input_count':expected_count+2"in after.decode())
 check('existing capsule/report combined byte cap retained',"assert expected_bytes+capsule_bytes+report_bytes<=2*2**30"in after.decode())
 check('initial reported generator refusal retained',any('attempt01' in p for p in manifest['files']))
 for refs in [('writer','writer_review','command','guard_command','terminal'),('root_request','command','writer_review','preparation_acceptance')]:
  try:b['parameters'](pending,refs)
  except ValueError:checks.append('unresolved operational stage remains refused '+refs[0])
  else:raise ValueError('unresolved stage accepted')
 value={'schema':'persistent_string_promotion_v7_post_generator_independent_source_review_v2','reviewer':'gen5_route_author','source_only':True,'generator':freeze['generator'],'fragment':freeze['fragment'],'author_manifest':freeze['manifest'],'author_freeze':{'path':str(N/'source-freeze.json'),'sha256':checked[str(N/'source-freeze.json')]},'prior_independent_review':{'path':str(O.parent/'review.json'),'sha256':checked[str(O.parent/'review.json')]},'prior_independent_checks':182,'checks_passed':len(checks),'checks':checks,'checked_files':checked,'blocking_findings':[],'resolved_finding':'issuer_capsule_count_ceiling','source_review_passed':True,'generator_only_clearance':True,'final_concrete_source_comparison_pending':True,'source_rendered_in_memory_only':True,'actual_helpers_or_issuer_executed':False,'physical_payload_or_process_reads':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 raw=(json.dumps(value,indent=2,sort_keys=True)+'\n').encode();(O/'review.json').open('xb').write(raw)
 print(json.dumps({'review':{'path':str(O/'review.json'),'sha256':hashlib.sha256(raw).hexdigest()},'checks':len(checks),'prior_checks':182,'source_review_passed':True,'full_port_complete':False}))
if __name__=='__main__':main()
