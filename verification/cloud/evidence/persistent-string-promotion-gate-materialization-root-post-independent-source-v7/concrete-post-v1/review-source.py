"""Independent final concrete post-source reconstruction; no operational execution."""
import ast,copy,hashlib,json,types
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';A=E/'persistent-string-promotion-gate-materialization-root-post-source-v7';G=A/'revision2';H=A/'concrete-post-v1';O=Path(__file__).resolve().parent;OUT=E/'persistent-string-promotion-gate-materialization-root-launch-v7'
checked={};checks=[]
def check(name,value):
 if not value:raise ValueError(name)
 checks.append(name)
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.suffix in('.json','.py','.md')and not p.is_symlink();raw=p.read_bytes();sha=hashlib.sha256(raw).hexdigest();assert len(raw)<=16*1024**2 and(h is None or sha==h);checked[str(p)]=sha;return raw
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def parts(text):return {n.name:ast.get_source_segment(text,n)for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def main():
 manifest=json.loads(read(H/'manifest.json','cdb1d37a7fa162cd1ace3b382a02ffc532f155d2d963395a78e2ff8c6d11d041'));freeze=json.loads(read(H/'freeze.json','a231c0f35410049b8113e34c80e3662cace9e230a1fcaf968e9d1c63189b6170'))
 check('final author freeze manifest join',freeze['manifest']==ref(H/'manifest.json')and manifest['file_count']==19)
 for path,sha in manifest['files'].items():check('all19 exact finite source pins '+Path(path).name,len(read(path,sha))==manifest['file_sizes'][path])
 peer_path=O.parent/'revision2/review.json';peer=json.loads(read(peer_path,'ecae4bf9def593c8a6cc29fe42c64a85bf9cd15cac1f8f09cdf2c3246e75bacf'))
 check('corrected generator independent clearance',peer['source_review_passed']is True and peer['blocking_findings']==[] and peer['generator_only_clearance']is True)
 source=read(G/'build-source.py','0e2c67b30701911a1e1effd7aba0a4d8e702357793f1ce9f676366e8cef71afe');fragment=read(G/'current_base.py','768cba84ccec3d95317ccc03767e732dda4eea4df47338b71af16c9ec884e401').decode()
 tree=ast.parse(source);nodes=[n for n in tree.body if isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef))];ns={'__name__':'_independent_final_render','__file__':str(G/'build-source.py')};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure-render-only>','exec'),ns)
 params=json.loads(read(H/'parameters.json','dafa79a1ab1db230827f9b8bb31e71ed4c8728dc3ee421c881a2da9b0e5a9c0a'));refs=ns['parameters'](params,('writer','writer_review','command','guard_command','terminal'))
 check('actual capture acceptance still unresolved',params['descriptors']['preparation_acceptance']['sha256']is None and manifest['actual_capture_acceptance_unresolved']is True)
 root=json.loads(read(refs['writer_review']['path'],refs['writer_review']['sha256']))
 check('real writerV4 root clear',root['source_review_passed']is True and root['blocking_findings']==[]and root['proof_acceptance']is root['full_port_complete']is False and root['checked_files'].get(refs['writer']['path'])==refs['writer']['sha256'])
 baseline={n:read(ns['OLD']/n,h)for n,h in ns['BASELINES'].items()};rendered,report=ns['render_post'](params,baseline,fragment)
 for name,raw in rendered.items():check('exact real-pin reconstruction '+name,read(OUT/name)==raw and freeze['outputs'][str(OUT/name)]==hashlib.sha256(raw).hexdigest())
 conservation=json.loads(read(OUT/'post-source-conservation.json','93a822c3a4e82b495bafb228e6de2c965a08e0111a40278a86f5ee0a99db5430'))
 expected={**report,'parameters':ref(H/'parameters.json'),'generator':ref(G/'build-source.py'),'source_descriptors':refs}
 check('full exact source-conservation report',conservation==expected)
 record=json.loads(read(H/'generation-tool-return.json'));check('retained generation terminal exact',record['chunk_id']=='86e59a'and type(record['exit_code'])is int and record['exit_code']==0)
 summary=json.loads(record['output']);check('retained generation outputs join frozen files',summary['files']==freeze['outputs']and summary['report']==freeze['conservation_report']and summary['stage']=='post')
 before=parts(baseline['review-writer.py'].decode());after=parts(rendered['review-writer.py'].decode())
 check('same26 operational post definitions',before.keys()==after.keys()and len(before)==26)
 for name in before:
  if name not in ('current_base','inventory_and_journals'):check('final byte identical definition '+name,before[name]==after[name])
 check('final fragment exact',after['current_base']==fragment.strip())
 check('final inventory count only',after['inventory_and_journals']==before['inventory_and_journals'].replace('0<len(pins)<=8192','0<len(pins)<=16384'))
 nt=json.loads(rendered['post-command-template.json']);ot=json.loads(baseline['post-command-template.json']);rebuilt=copy.deepcopy(nt);rebuilt['argv'][5:8]=ot['argv'][5:8]
 check('entire template unchanged except3 source slots',rebuilt==ot and nt['argv'][6]==nt['argv'][7]==checked[str(OUT/'review-writer.py')])
 check('two deferred actual terminal/request arguments',len(nt['argv'])==10 and nt['argv'][-2:]==[None,None])
 loader=ast.parse(nt['argv'][4]);rewrite=[n for n in loader.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Attribute)and isinstance(t.value,ast.Name)and t.value.id=='sys'and t.attr=='argv'for t in n.targets)]
 check('exact one pure loader argv rewrite',len(rewrite)==1)
 fictional=list(nt['argv']);fictional[-2:]=['c'*64,'d'*64];fake=types.SimpleNamespace(argv=['-c',*fictional[5:]])
 exec(compile(ast.Module(body=rewrite,type_ignores=[]),'<only-fictional-sys-argv-rewrite>','exec'),{'sys':fake,'p':fictional[5]})
 check('post main receives sourcehash collectionhash requesthash exactly',fake.argv==[fictional[5],fictional[7],'c'*64,'d'*64]and len(fake.argv)==4)
 check('both120 second freshness predicates unchanged',after['verify'].count('<=120')==before['verify'].count('<=120')==1 and after['main'].count('<=120')==before['main'].count('<=120')==1)
 builder=rendered['build-post-request.py'].decode();check('builder binds exact concrete post source/template',checked[str(OUT/'review-writer.py')]in builder and checked[str(OUT/'post-command-template.json')]in builder and 'root-post-root-source-review-v7.json'in builder)
 check('no issuer included in final post generation',set(rendered)=={'review-writer.py','post-command-template.json','build-post-request.py'}and 'issue-request.py'not in [Path(p).name for p in freeze['outputs']])
 read(Path(__file__))
 result={'schema':'persistent_string_promotion_root_post_v7_final_independent_source_review_v1','scope':'Final parent-authored post-helper, post-command template and build-post-request source reconstructed from independently cleared generator with real writerV4 pins. Issuer was not emitted and is not granted final source clearance. No operational post, writer, gate or payload execution.','source_review_passed':True,'blocking_findings':[],'checked_files':checked,'checks':checks,'checks_count':len(checks),'generator_and_projection_prior_review':ref(peer_path),'actual_capture_acceptance_resolved':False,'actual_operational_source_executed':False,'actual_payload_or_process_reads':False,'actual_writer_review_or_gate_run':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 raw=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode()
 for path in (O/'review.json',C/'persistent-string-promotion-gate-materialization-root-post-independent-source-review-v7.json'):
  with path.open('xb')as f:f.write(raw)
 print(json.dumps({'canonical_review':{'path':str(C/'persistent-string-promotion-gate-materialization-root-post-independent-source-review-v7.json'),'sha256':hashlib.sha256(raw).hexdigest()},'checks':len(checks),'checked_files':len(checked),'source_review_passed':True,'issuer_final_source_reviewed':False,'full_port_complete':False}))
if __name__=='__main__':main()
