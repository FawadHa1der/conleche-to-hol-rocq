"""Prepare the qualified-source retry; no compiler, kernel or parent action."""
from pathlib import Path
import hashlib,json,copy,ast,re
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';S='rocq-parallel-concrete-record'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def put(p,v):
 assert not p.exists(),p
 p.write_text(json.dumps(v,indent=2)+'\n')
oldP=L/(S+'-firstcheck-proposal-v1.json');oldH=L/(S+'-firstcheck-v1.py');p=copy.deepcopy(load(oldP));sp=copy.deepcopy(load(p['source_proposal']))
Q=L/(S+'-qualification-repair-v2.json');V=L/(S+'-qualification-review-v2.py');report=L/(S+'-qualification-review-v2.json')
assert sha(Q)=='c82f39d32fe6ac4543aec2439546ea59891d05ed6ef39c9a0f2ac73e6c455059';q=load(Q)
for m,row in sp['sources'].items():
 path=Path(row['path']);assert sha(path)==q['rows'][m]['final_sha256']
 row['source_text']=path.read_text();row['sha256']=sha(path)
sp.update(status='qualified_source_and_proof_only_retry_uncompiled',original_source_proposal=p['source_proposal'],original_source_proposal_sha256=p['source_proposal_sha256'],qualification_proposal=str(Q),qualification_proposal_sha256=sha(Q),qualification_reviewer=str(V),qualification_reviewer_sha256=sha(V),qualification_report=str(report),qualification_report_sha256=sha(report))
SP=L/(S+'-source-proposal-v2.json');put(SP,sp)
sr=copy.deepcopy(load(p['source_fidelity_review']));sr.update(source_proposal=str(SP),source_proposal_sha256=sha(SP),sources={m:x['sha256'] for m,x in sp['sources'].items()},qualification_proposal_sha256=sha(Q),qualification_report_sha256=sha(report),measured_reduction_claim=False,semantic_change='Only local alias removal/full qualification plus apply→eapply in proof bodies; no normalized definition or theorem statement change.')
SR=L/(S+'-source-fidelity-review-v2.json');put(SR,sr)
p.update(status='prepared_qualified_two_source_attempt2_not_launched',source_proposal=str(SP),source_proposal_sha256=sha(SP),sources=sp['sources'],source_fidelity_review=str(SR),source_fidelity_review_sha256=sha(SR),prior_wrapper=str(oldH),prior_wrapper_sha256=sha(oldH),predecessor_proposal=str(oldP),predecessor_proposal_sha256=sha(oldP),qualification_proposal=str(Q),qualification_proposal_sha256=sha(Q),qualification_reviewer=str(V),qualification_reviewer_sha256=sha(V),qualification_report=str(report),qualification_report_sha256=sha(report),metadata_generator=str(Path(__file__).resolve()),metadata_generator_sha256=sha(__file__))
for k,suffix in [('log','-firstcheck-attempt2.log'),('receipt','-firstcheck-attempt2-checkpoint.json'),('stdoutstderr','-firstcheck-attempt2-stdoutstderr.log')]:p[k]=str(L/(S+suffix));assert not Path(p[k]).exists()
p['command']=['python3',p['strict_builder'],'--prior-checkpoint',p['prior_checkpoint'],'--log',p['log'],'--time']+p['new_modules']
files=[SP,SR,Q,V,report,oldP,oldH,Path(__file__).resolve(),L/(S+'-qualification-prepare-v2.py'),L/(S+'-firstcheck-attempt1-checkpoint.json'),L/(S+'-firstcheck-attempt1.log'),L/(S+'-firstcheck-attempt1-stdoutstderr.log')]
for row in q['rows'].values():files.extend(Path(row[k]) for k in ['original','qualification_only','final_candidate','qualification_diff','tactic_diff'])
p['preserved_evidence'].update({str(x):sha(x) for x in files})
P=L/(S+'-firstcheck-proposal-v2.json');put(P,p)
h=oldH.read_text().replace(oldP.name,P.name).replace(sha(oldP),sha(P));ast.parse(h)
H=L/(S+'-firstcheck-v2.py');assert not H.exists();H.write_text(h)
print(json.dumps({'proposal_sha256':sha(P),'helper_sha256':sha(H),'source_binding_sha256':sha(SP),'source_fidelity_sha256':sha(SR),'qualification_report_sha256':sha(report)},indent=2))
