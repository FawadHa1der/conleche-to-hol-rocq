"""Source-only historical issuer contract and retry path analysis; no execution."""
import ast,copy,hashlib,json
from pathlib import Path
O=Path(__file__).parent;R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D0=E/'persistent-string-promotion-boundary-selection-v10-draft';D1=E/'persistent-string-promotion-boundary-selection-v11-draft'
checked={};checks=[]
def read(path,digest=None):
 p=Path(path);assert p.is_relative_to(C)
 b=p.read_bytes();h=hashlib.sha256(b).hexdigest();assert len(b)<=16*2**20 and(digest is None or h==digest)
 checked[str(p)]=h;return b
def check(label,v):
 assert v,label
 checks.append(label)
def doc(path,h=None):return json.loads(read(path,h))
oldgen=doc(D0/'capture-issuer-generation-v1/source-generation.json','f095d24cff247dca6ebdca9b6c2f95595d6acf7b36f793f008dbfeb423343441')
oldheld=read(D0/'capture-issuer-generation-v1/issue-request.held.py','90a6a3fcc5ab86762928af4f8944381f5f4782e12da831bf7ac52c78f5a13396')
oldparams=doc(D0/'capture-issuer-generation-v1/parameters.json')
oldgenerator=read(D0/'capture-issuer-generation-v1/generate.py')
oldreview=doc(D0/'capture-issuer-independent-v1/review.json')
oldreviewsource=read(D0/'capture-issuer-independent-v1/review.py')
directory=doc(D0/'capture-issuer-independent-v1/directory-contract.json')
adapter=read(E/'persistent-string-promotion-v13-control-adapter-source-v1/build.draft02.py','ff6c53226d00b23c3c18f869cbead411806bdf81ba8b0980227d07e01b577f87')
baseline=read(E/'persistent-string-promotion-boundary-preparation-root-launch-v9/issue-request.py','5bc926feb64d76445a38d0082517018ef13667e0954d19d78ef9580e2f17be34')
proposal=doc(E/'persistent-string-promotion-v13-root-path-proposal-v2/paths.json','55b15c2509667ad54756b9e52658a78af765204175220d85989c4dcbb7e06028')
newgen=doc(D1/'capture-packet-generation-v1/source-generation.json','5ec9fb0c1776e25c201eaa4f0ae91d3080469e67061a6b5ca1a9d20d98cce5e4')
oldcommand=doc(E/'persistent-string-promotion-boundary-preparation-source-v8/command-template.json','4281a7c422848549fade921553e5e5a7cf2e90aea0766701f4ea73c1703d9ff2')
command=doc(E/'persistent-string-promotion-boundary-preparation-source-v10/command-template.json','a986dbb34a780944f893e7cd458b2d12fd0b92c0875e7015c483ff26f8e76a8a')
request=doc(E/'persistent-string-promotion-boundary-preparation-source-v10/root-request-template.json','c8e96474918e53bf05d991bf971c0e44b2e8a166bb03094cbc30245ef2d89ea1')
check('old source generation and independent review agree',oldparams==oldgen['parameters']and oldreview['source']['sha256']==oldgen['candidate_sha256']==hashlib.sha256(oldheld).hexdigest()and oldreview['source_review_passed']is True)
check('old generator authenticates20 metadata leaves',len(oldgen['checked_source_metadata'])==20)
mapping={
 'persistent-string-promotion-boundary-preparation-source-v8':'persistent-string-promotion-boundary-preparation-source-v10',
 'persistent-string-promotion-boundary-preparation-root-launch-v9':'persistent-string-promotion-boundary-preparation-root-launch-v11',
 'persistent-string-promotion-boundary-preparation-root-source-review-v8.json':'persistent-string-promotion-boundary-preparation-root-source-review-v10.json',
 'persistent-string-promotion-boundary-preparation-root-disposition-v9.json':'persistent-string-promotion-boundary-preparation-root-disposition-v11.json',
 'persistent-string-promotion-boundary-preparation-v9':'persistent-string-promotion-boundary-preparation-v11',
 'persistent-string-promotion-boundary-bindings-v7':'persistent-string-promotion-boundary-bindings-v10'}
constants=[v.value for v in ast.walk(ast.parse(baseline))if isinstance(v,ast.Constant)and type(v.value)is str]
check('six baseline literals each occur exactly once',all(constants.count(k)==1 for k in mapping))
check('unchanged unused DESTv10',proposal['paths']['capture']['DEST']==str(E/'persistent-string-promotion-boundary-bindings-v10'))
check('old held issuer requires five changed paths, while baseline still six',len([r for r in oldgen['conservation']['exact_literal_changes']if mapping[r['old']]!=r['new']])==5)
check('resource floors preserved by literal-only conservation',"min(mem['MemAvailable'],limit-used)>=11*2**30 and disk>=4*2**30"in baseline.decode())
check('issuer hashes actual root review at late explicit CLI argument',"p.add_argument('--root-source-review-sha256',required=True)"in baseline.decode()and 'review=read(review_path,a.root_source_review_sha256)'in baseline.decode())
check('actual request template stays unissued and avoids source/review cycle',len(request)==10 and request['issued_utc']is None and request['runner_root_source_review']=={'path':str(C/'persistent-string-promotion-boundary-preparation-root-source-review-v10.json'),'sha256':None})
check('new exact prepare source join',request['source']=={'path':str(E/'persistent-string-promotion-boundary-preparation-source-v10/prepare.py'),'sha256':'78f0b3b4eb7cdfa012a45ffc15b0eb14be448e389ceaaf38d9f003f648748214'})
expected=copy.deepcopy(oldcommand);expected['argv'][5:8]=[request['source']['path'],request['source']['sha256'],request['source']['sha256']];expected['root_request_path']=proposal['paths']['capture']['REQUEST']
check('entire command only source triple and request path changed',command==expected and len(command['argv'])==9 and command['argv'][-1]is None)
check('binding remains separate direct runtime metadata',request['binding']=={'path':str(D1/'boundary-bindings.draft.json'),'sha256':'77419c40ae666bcf0864a5d138fe36d1bae08aa4ea6b9ba9f1bb8b0e89796011'})
check('new capture generation has exactly six placed source pins',newgen['schema']=='promotion_v13_retry_capture_packet_root_source_generation_v1'and len(newgen['actual_placed_files'])==6 and newgen['actual_prepare_or_capture_executed']is False)
check('old capsule direct directory budget is necessary only',directory['direct_child_limit']==32 and directory['planned_fixed_count']==6 and directory['necessary_count_equation']=='6 + q + a <= 32; equivalently q + a <= 26'and directory['future_census_admitted']is False)
anchors={}
for label,raw in [('historical_generator',oldgenerator),('historical_issuer',baseline),('reviewed_adapter',adapter),('historical_independent_review',oldreviewsource)]:
 anchors[label]={}
 for v in ast.parse(raw).body:
  if isinstance(v,(ast.FunctionDef,ast.ClassDef)):anchors[label][v.name]={'first_line':v.lineno,'last_line':v.end_lineno}
result={'schema':'promotion_v13_retry_issuer_independent_preflight_v1','historical_contract_analysis_passed':True,'selected_successor_not_yet_reviewed':True,'checks':checks,'check_count':len(checks),'checked_files':dict(sorted(checked.items())),'baseline_six_literal_mapping':mapping,'source_line_anchors':anchors,'mandatory_constraints':['Preserve the pinned v9 baseline, all other issuer AST, exact read/save helper bytes, 11GiB RAM floor and 4GiB disk floor.','Retarget the adapter proposal pin to exact proposal-v2 explicitly; preserve all remaining adapter behavior.','Require actual root/peer capture clearances, exact ten runtime source pins covering all six generated outputs, and exact separate binding/history descriptors.','Adapt the capture generation schema explicitly; new actual_placed_files descriptors omit old outputs byte lengths.','Keep request source-review SHA and issuance time null until actual issuer invocation; pass actual root-source-review hash at dispatch.','Do not admit issuer/source-review/request self references into capture source checked maps; root and peer actual clearances remain separate input descriptors.','Preserve full11 actual collection and every poll; 6+q+a<=32 is only a necessary future direct-directory condition, not present admission.'],'candidate_imported_or_executed':False,'actual_root_review_assumed':False,'root_launch_or_actual_targets_written':False,'actual_request_issued':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode()
with(O/'preflight.json').open('xb')as f:f.write(b)
print(json.dumps({'preflight_sha256':hashlib.sha256(b).hexdigest(),'checks':len(checks),'source_metadata_pins':len(checked),'selected_successor_not_yet_reviewed':True,'full_port_complete':False},sort_keys=True))
