"""Independent final issuer source comparison and fictional expression checks."""
import ast,copy,hashlib,json,re,types
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=Path(__file__).resolve().parent;H=E/'persistent-string-promotion-gate-materialization-root-post-source-v7/concrete-issuer-v1';G=H.parent/'revision2';OUT=E/'persistent-string-promotion-gate-materialization-root-launch-v7'
checked={};checks=[]
def check(name,value):
 if not value:raise ValueError(name)
 checks.append(name)
def reject(name,fn):
 try:fn()
 except (ValueError,AssertionError,KeyError,TypeError):checks.append('refused '+name)
 else:raise ValueError('accepted '+name)
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.suffix in('.json','.py','.md')and not p.is_symlink()and p.resolve(strict=True)==p;raw=p.read_bytes();sha=hashlib.sha256(raw).hexdigest();assert len(raw)<=16*1024**2 and(h is None or sha==h);checked[str(p)]=sha;return raw
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def defs(raw):return {n.name:ast.get_source_segment(raw.decode(),n)for n in ast.parse(raw).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def main():
 manifest=json.loads(read(H/'manifest.json','a74f25d482ea37b68d74306a7d0b78b746ecdea01af7f7561a0874f70430cee3'));freeze=json.loads(read(H/'freeze.json','1528618a190d046842b3caba78857efa24f2284321a9026edfdacc16dab761b0'))
 check('author freeze and20pins',freeze['manifest']==ref(H/'manifest.json')and manifest['file_count']==20)
 for path,sha in manifest['files'].items():check('exact author pin '+Path(path).name,len(read(path,sha))==manifest['file_sizes'][path])
 params=json.loads(read(H/'parameters.json','80de778f0181058309976f6567533d64af21005bf7854cb7c4e8fec9e96024eb'))
 current=read(OUT/'issue-request.py','75269522ce5f9bc0c446166577d6a872de998df980a3c49cd3cae28d7e0ae02f');baseline_path=E/'persistent-string-promotion-gate-materialization-root-launch-v6/issue-request.py';baseline=read(baseline_path,'e854952a3bd9a894094eae69a5564e8bce5d011faf04e7701aeb9a3bf4ad0baf')
 generator=read(G/'build-source.py','0e2c67b30701911a1e1effd7aba0a4d8e702357793f1ce9f676366e8cef71afe');peer_path=E/'persistent-string-promotion-gate-materialization-root-post-independent-source-v7/revision2/review.json';peer=json.loads(read(peer_path,'ecae4bf9def593c8a6cc29fe42c64a85bf9cd15cac1f8f09cdf2c3246e75bacf'))
 check('generator independent source clearance',peer['source_review_passed']is True and peer['blocking_findings']==[])
 nodes=[n for n in ast.parse(generator).body if isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef))];ns={'__name__':'_independent_issuer_render','__file__':str(G/'build-source.py')};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure-render-definitions>','exec'),ns)
 refs=ns['parameters'](params,('root_request','command','writer_review','preparation_acceptance'));baselines={n:read(ns['OLD']/n,h)for n,h in ns['BASELINES'].items()};generated,report=ns['render_issue'](params,baselines)
 check('exact real-pin renderer bytes',generated=={'issue-request.py':current})
 rules=[('expected_count<=8190','expected_count<=16382',1),('persistent-string-promotion-gate-materialization-source-v3','persistent-string-promotion-gate-materialization-source-v4',1),('persistent-string-promotion-gate-materialization-root-launch-v6','persistent-string-promotion-gate-materialization-root-launch-v7',1),('persistent-string-promotion-gate-materialization-root-source-review-v3.json','persistent-string-promotion-gate-materialization-root-source-review-v4.json',1),('persistent-string-promotion-final-boundary-review-root-capsule-v6.json','persistent-string-promotion-final-boundary-review-root-capsule-v7.json',1),('persistent-string-promotion-final-boundary-review-v6/','persistent-string-promotion-final-boundary-review-v7/',1),('persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json','persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json',1),('persistent-string-promotion-final-boundary-review-root-actual-acceptance-v6.json','persistent-string-promotion-final-boundary-review-root-actual-acceptance-v7.json',1),('persistent-string-promotion-gate-materialization-v6','persistent-string-promotion-gate-materialization-v7',1),('persistent-string-promotion-boundary-bindings-v6/','persistent-string-promotion-boundary-bindings-v7/',1),('persistent-string-promotion-gate-materialization-root-request-v6.json','persistent-string-promotion-gate-materialization-root-request-v7.json',2),('d8bb7531395581960ea97b1a324726fbe2f8263c56c74b45ac696bc8cc58edd8',refs['root_request']['sha256'],1),('3ac795447c10d793d7cc78cce2856b572f9ed08441202592a636174edc04019a',refs['command']['sha256'],1),('8ade21c4ce0a0ca1e388a380dfdfb094e5630a64fcfe6acd125deddac2117157',refs['writer_review']['sha256'],1),('b0855bf10f00e5787264921cbf4f040e18da320ae973ebc09008d8621c3b449a',refs['preparation_acceptance']['sha256'],1)]
 text=baseline.decode()
 for old,new,count in rules:check('independent exact literal occurrence '+old[:55],text.count(old)==count);text=text.replace(old,new)
 check('independent15rule16occurrence full-byte derivation',text.encode()==current and len(rules)==15 and sum(r[2]for r in rules)==16)
 reverse=current.decode()
 for old,new,count in reversed(rules):check('inverse literal occurrence '+new[:55],reverse.count(new)==count);reverse=reverse.replace(new,old)
 check('exact inverse original source bytes',reverse.encode()==baseline)
 check('all3 helper definitions byte-identical',defs(current)==defs(baseline)and len(defs(current))==3)
 conservation=json.loads(read(OUT/'issue-source-conservation.json','64ad4a97202822a374804b54921ef6ae82a13d6b5a084d89146e18d20037cf37'))
 check('complete exact conservation report',conservation=={**report,'parameters':ref(H/'parameters.json'),'generator':ref(G/'build-source.py'),'source_descriptors':refs})
 capture=json.loads(read(refs['preparation_acceptance']['path'],refs['preparation_acceptance']['sha256']));root=json.loads(read(refs['writer_review']['path'],refs['writer_review']['sha256']))
 check('actual capturea263 scoped prior root metadata',refs['preparation_acceptance']['sha256']=='a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1'and capture['issuer']=='root'and capture['actual_full_preparation_accepted']is True and capture['actual_tool_terminal_collected']is True and type(capture['actual_tool_terminal_exit_code'])is int and capture['actual_tool_terminal_exit_code']==0 and capture['proof_acceptance']is capture['full_port_complete']is False)
 check('writer root77fa clear',refs['writer_review']['sha256']=='77fa577f7faf91b25215a5a897f5cc7dd82e15392caf75a16920d437c177d8fa'and root['source_review_passed']is True and root['blocking_findings']==[]and root['proof_acceptance']is root['full_port_complete']is False)
 command=json.loads(read(refs['command']['path'],refs['command']['sha256']));request=json.loads(read(refs['root_request']['path'],refs['root_request']['sha256']))
 check('request template is inert prior to issuance',request['proof_acceptance']is request['full_port_complete']is False and request['issued_utc']is None)
 # Execute only the contiguous primitive five-argument validation prefix.
 tree=ast.parse(current);first=next(i for i,n in enumerate(tree.body)if isinstance(n,ast.Assert)and 'len(sys.argv)'in ast.unparse(n));last=next(i for i,n in enumerate(tree.body)if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='request'for t in n.targets))
 prefix=tree.body[first:last];check('primitive argument prefix has no filesystem calls',all(not(isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and n.func.attr in('read_bytes','read_text','stat','lstat','open'))for node in prefix for n in ast.walk(node)))
 code=compile(ast.Module(body=prefix,type_ignores=[]),'<fictional-five-cli-validation-only>','exec')
 def argv(count='13204',size='1930776005',values=None):
  args=['issuer.py','a'*64,'b'*64,'c'*64,count,size]if values is None else values
  scope={'sys':types.SimpleNamespace(argv=args),'re':re};exec(code,scope);return scope
 for count in ('8190','8191','12274','13204','16382'):check('closed count accepted '+count,argv(count)['expected_count']==int(count))
 for count in ('0','-1','01','16383','16384','True'):reject('closed count rejected '+count,lambda count=count:argv(count))
 check('byte limit boundary accepted',argv('16382',str(2*2**30))['expected_bytes']==2*2**30)
 reject('over2GiB byte count',lambda:argv('16382',str(2*2**30+1)))
 reject('missing actual CLI field',lambda:argv(values=['issuer.py','a'*64,'b'*64,'c'*64,'1']))
 reject('noncanonical actual SHA',lambda:argv(values=['issuer.py','A'*64,'b'*64,'c'*64,'1','1']))
 check('two count reserves and all byte caps unchanged',"'boundary_input_count':expected_count+1"in text and "'writer_input_count':expected_count+2"in text and 'assert expected_bytes+capsule_bytes+report_bytes<=2*2**30'in text and 'st.st_size<=256*2**20'in text and '>=11*2**30 and disk>=4*2**30'in text)
 actual_argv=command['argv'];check('nine-token command with one future request hash',len(actual_argv)==9 and actual_argv[-1]is None)
 loader=ast.parse(actual_argv[4]);rewrites=[n for n in loader.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Attribute)and isinstance(t.value,ast.Name)and t.value.id=='sys'and t.attr=='argv'for t in n.targets)]
 check('one existing loader argv rewrite',len(rewrites)==1)
 fake=types.SimpleNamespace(argv=['-c',*actual_argv[5:-1],'d'*64]);exec(compile(ast.Module(body=rewrites,type_ignores=[]),'<only-fictional-loader-rewrite>','exec'),{'sys':fake,'p':actual_argv[5]})
 check('writer receives sourceSHA and exact late root-request SHA',fake.argv==[actual_argv[5],actual_argv[7],'d'*64]and actual_argv[6]==actual_argv[7]==params['descriptors']['writer']['sha256'])
 prior_post=C/'persistent-string-promotion-gate-materialization-root-post-independent-source-review-v7.json';read(prior_post,'ff7f18870b9b42c1fcd826b6e7ea2411c21c1495926c4709854c169adf6cebaf');check('separate final post clearance unchanged',True)
 generation=json.loads(read(H/'generation-tool-return.json'));check('retained source generation terminal',generation['chunk_id']=='eaf7fd'and generation['exit_code']==0 and json.loads(generation['output'])['files']=={str(OUT/'issue-request.py'):checked[str(OUT/'issue-request.py')]})
 author_checks=json.loads(read(H/'source-checks.json'));check('six author source checks bound only',author_checks['check_count']==6)
 read(Path(__file__))
 details={'schema':'persistent_string_promotion_gate_materialization_issuer_independent_checks_v7','source':ref(OUT/'issue-request.py'),'author_manifest':ref(H/'manifest.json'),'author_freeze':ref(H/'freeze.json'),'prior_generator_review':ref(peer_path),'checked_files':checked,'checks':checks,'independent_checks_passed':len(checks),'blocking_findings':[],'closed_substitution_rules':15,'changed_literal_occurrences':16,'unchanged_complete_functions':3,'two_reserved_input_slots':True,'all_byte_resource_and_five_argument_contracts_conserved':True,'source_review_passed':True,'actual_metadata_accepted_by_this_review':False,'actual_request_writer_gate_or_proof_executed':False,'compiler_launch_authorized':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 raw=(json.dumps(details,indent=2,sort_keys=True)+'\n').encode();(O/'final-checks.json').open('xb').write(raw)
 print(json.dumps({'details':{'path':str(O/'final-checks.json'),'sha256':hashlib.sha256(raw).hexdigest()},'checks':len(checks),'checked_files':len(checked),'source_review_passed':True,'full_port_complete':False}))
if __name__=='__main__':main()
