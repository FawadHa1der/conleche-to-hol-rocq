"""Prepare directed attempt3: proof-local reserved identifier only, no compiler launch."""
from pathlib import Path
import copy,hashlib,json,ast,difflib,re,shutil
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';S='rocq-parallel-order-signal';sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();load=lambda p:json.loads(Path(p).read_text())
def put(p,d):
 assert not p.exists();p.write_text(json.dumps(d,indent=2)+'\n')
P2=L/(S+'-firstcheck-proposal-v2.json');p2=load(P2);failed=L/(S+'-firstcheck-attempt2-checkpoint.json');f=load(failed)
assert sha(failed)=='b7d22c864f82d7cbeb5c3d57bc34aed49b5360fc1f7daccfe40dba8c776cd192' and f['helper_exit_code']==1 and f['helper_exited_and_reaped'] and not f['passed_modules']
source=R/'rocq/SourceParallelSignalWaitValue.v';assert sha(source)==p2['sources']['SourceParallelSignalWaitValue']['sha256']=='369cf98f32e91d01cd6704240796ee721b7977e7b944cdace3ed358686acd69d'
old=source.read_text();archive=L/(S+'-attempt2-SourceParallelSignalWaitValue.v');assert not archive.exists();archive.write_text(old)
new=old.replace('intros Set Bound Actual.','intros Write Bound Actual.').replace('armed old Set)as','armed old Write)as');assert old!=new
strip=lambda t:re.sub(r'Proof\..*?Qed\.','Proof. Qed.',t,flags=re.S);assert strip(old)==strip(new)
source.write_text(new);diff=L/(S+'-signal-proof-repair-v3.diff');assert not diff.exists();diff.write_text(''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='attempt2',tofile='attempt3')))
b=load(p2['source_proposal']);b['sources']['SourceParallelSignalWaitValue'].update(source_text=new,sha256=sha(source));b.update(status='directed_reserved_identifier_proof_repair_only_uncompiled',exact_source_diff=str(diff),exact_source_diff_sha256=sha(diff),correction='Rename proof-local reserved Set binder and its single use to Write. Approved attempt2 statements/definitions/imports and every other byte unchanged.',approved_semantic_source_sha256=sha(archive),approved_semantic_source=str(archive),attempt2_receipt=str(failed),attempt2_receipt_sha256=sha(failed))
SP=L/(S+'-firstcheck-source-binding-v3.json');put(SP,b)
p=copy.deepcopy(p2);p.update(source_proposal=str(SP),source_proposal_sha256=sha(SP),sources=b['sources'],status='directed_attempt3_proof_binder_rename_no_launch',prior_wrapper=str(L/(S+'-firstcheck-v2.py')),prior_wrapper_sha256=sha(L/(S+'-firstcheck-v2.py')),exact_parameter_only_correction=False,exact_proof_only_correction=True,metadata_generator=str(Path(__file__).resolve()),metadata_generator_sha256=sha(__file__))
for key,suffix in [('log','-firstcheck-attempt3.log'),('receipt','-firstcheck-attempt3-checkpoint.json'),('stdoutstderr','-firstcheck-attempt3-stdoutstderr.log')]:p[key]=str(L/(S+suffix));assert not Path(p[key]).exists()
p['command']=['python3',p['strict_builder'],'--prior-checkpoint',p['prior_checkpoint'],'--log',p['log'],'--time']+p['new_modules']
for x in [P2,Path(p2['source_proposal']),Path(p['prior_wrapper']),failed,L/(S+'-firstcheck-attempt2.log'),L/(S+'-firstcheck-attempt2-stdoutstderr.log'),archive,diff,SP]:p['preserved_evidence'][str(x)]=sha(x)
P=L/(S+'-firstcheck-proposal-v3.json');put(P,p)
text=Path(p['prior_wrapper']).read_text().replace(P2.name,P.name).replace(sha(P2),sha(P));ast.parse(text);H=L/(S+'-firstcheck-v3.py');assert not H.exists();H.write_text(text)
for name,row in p['retained_local_pairs'].items():
 assert sha(R/'rocq'/(name+'.v'))==row['source_sha256']
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(W/'.proof-native/build'/(name+ext))==row[key]
print(json.dumps({'proposal':sha(P),'helper':sha(H),'source':sha(source),'diff':sha(diff),'proof_only_equal':True,'retained_pairs':True},indent=2))
