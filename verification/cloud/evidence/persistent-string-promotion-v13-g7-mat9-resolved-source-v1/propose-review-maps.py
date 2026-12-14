"""Finite source-only map proposal; no review issuance or operational imports."""
import ast,hashlib,json
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence'
O=E/'persistent-string-promotion-v13-g7-mat9-resolved-source-v1'
D=E/'persistent-string-promotion-boundary-selection-v11-draft'
reads={};checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def need(x,label):
 if not x:raise AssertionError(label)
 checks.append(label)
def raw(p,h):
 with open(p,'rb')as f:b=f.read(16*2**20+1)
 need(len(b)<=16*2**20 and sha(b)==h,'bounded pin '+str(p));reads[str(p)]={'sha256':h,'bytes':len(b)};return b
def doc(p,h):return json.loads(raw(p,h))
def source_refs(b):return ast.literal_eval(next(n.value for n in ast.parse(b).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='SOURCES'for t in n.targets)))
mat=E/'persistent-string-promotion-boundary-builder-source-v9/materialize_boundary.py'
mh='3f5ca42afef8c951f974ffbde208ed73bb4eb373c67ea71aadbacfd4854dce2c'
newraw=raw(mat,mh);roles=source_refs(newraw)
need(len(roles)==27,'exact27 source roles')
proposed={str(mat):mh}
for p,h in roles.values():raw(p,h);need(p not in proposed,'distinct direct source role');proposed[p]=h
need(len(proposed)==28,'new direct peer map28')
oldmat=E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py'
oldraw=raw(oldmat,'5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71')
oldroles=source_refs(oldraw);old_direct={str(oldmat):sha(oldraw),**dict(oldroles.values())}
oldroot=doc(C/'persistent-string-promotion-boundary-builder-root-source-review-v8.json','aba1a9306377b4ca93ca66ad98700e3af75688d872bf1d4377a90688fd625188')
oldpeer=doc(C/'persistent-string-promotion-boundary-builder-independent-source-review-v8.json','675f88b5d2ac037796f7a66c71f60ed87938af566382ae47ef859f1f310686aa')
decl=doc(D/'source-resolution-observation-v1/declaration.json','3b38cf56142243822c0c69c8bcf7fc1a60e842eaa32f983c32b208f4d22e8447')
oldsc=decl['input_refs'];need(len(oldsc)==15721,'exact existing SC declaration')
for label,record in (('oldroot',oldroot),('oldpeer',oldpeer)):
 need(all(oldsc.get(p)==h for p,h in record['checked_files'].items()),label+' complete old map remains in old SC')
need(all(p not in oldsc or oldsc[p]==h for p,h in proposed.items()),'no old SC conflict')
old_present={p:h for p,h in proposed.items()if oldsc.get(p)==h}
new={p:h for p,h in proposed.items()if p not in oldsc}
need(len(old_present)==21 and len(new)==7,'21 retained direct roles and7 new pairs')
readers={
 'planner':(D/'assembler-source-v1/planner.draft04.py','0c95c3390961da7f48e3a834e537045e5857fa5d5e60218e5d4d471ba5cf7194'),
 'binding_builder':(D/'binding-source-v1/build.draft03.py','696e84ba4202865adad464440e4106569b1c73800689235f6660ba5b0908ba5b'),
 'capture_builder':(D/'capture-packet-source-v1/build.draft02.py','7b40531d5445c4c939c22c758629506cfa33a8642daa57c6db42ce89bcc7e4b3'),
 'capture':(E/'persistent-string-promotion-boundary-preparation-source-v10/prepare.py','78f0b3b4eb7cdfa012a45ffc15b0eb14be448e389ceaaf38d9f003f648748214')}
for p,h in readers.values():raw(p,h)
trace={
 'planner':'derive_declared_selection lines118-123 merges whole exact named checked_files maps; map count is explicitly supplied. Descriptor-shaped offline provenance is not followed. Future D12 must retain old15721 and old maps explicitly.',
 'binding_builder':'build_records lines161-163 reads active combined/MAT root and peer pass flags and UTC chronology. It does not expand arbitrary offline provenance.',
 'capture_builder':'clearance lines44-50 requires source pin and root/peer join for component APIs; build_packet lines106-113 must be given actual MAT9 dependencies and selects MAT source/root. Retargeting D12 config alone does not update frozen downstream parameters.',
 'capture':'source_review lines114-117 and run lines219-223 require materializer source in root checked_files plus root issuer/pass/no blockers/false acceptance. No MAT review strict schema or exact map-size predicate.',
 'MAT9':'source_closure lines197-206 reads combined root and peer, requires root closed10 and V13 schema, derives full required combined map, then reads its entire map. Other direct SOURCES remain unchanged and historical maps are followed separately. This direct28 map does not replace those transitive contracts.'}
report={'schema':'promotion_v13_g7_mat9_direct_source_review_map_proposal_v1','source_only':True,'proposal_checks_passed':True,'blocking_findings':[],
 'candidate':{'path':str(mat),'sha256':mh},'proposed_peer_checked_files':dict(sorted(proposed.items())),
 'proposed_root_checked_files_without_pending_peer':dict(sorted(proposed.items())),
 'pending_canonical_MAT9_peer':None,'pending_canonical_MAT9_root':None,'resolved_root_count_if_distinct_peer_added':29,
 'old_peer_map_count':len(oldpeer['checked_files']),'old_root_map_count':len(oldroot['checked_files']),
 'old_peer_overlap_with_old_direct28':len(set(oldpeer['checked_files'])&set(old_direct)),
 'new_map_is_not_inherited_old_map_shape':True,'old_review_maps_fully_retained_in_old_SC':True,
 'old_SC_count':15721,'old_SC_retained_direct_pairs':old_present,'new_direct_pairs':new,
 'known_new_direct_pair_bytes':sum(reads[p]['bytes']for p in new),'known_union_count_before_new_reviews_and_D12_controls':len(oldsc|proposed),
 'reader_source_refs':{k:{'path':str(p),'sha256':h}for k,(p,h)in readers.items()},'reader_trace':trace,
 'offline_audit_pins':reads,'check_count':len(checks),'checks':checks,
 'scope':'New direct-source review-map proposal only. All old selection pairs and historical checked maps remain. Actual D12 declaration, new root/peer bytes, captures, final U/K/R and phase fit remain separate.',
 'all_future_SC_obligations_enumerated':False,'runtime_reader_executed':False,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(report,sort_keys=True,indent=2)+'\n').encode();p=O/'review-map-proposal.json'
with p.open('xb')as f:f.write(b)
print(json.dumps({'proposal':{'path':str(p),'sha256':sha(b),'bytes':len(b)},'checks':len(checks),'new_direct_bytes':report['known_new_direct_pair_bytes'],'known_union_count':report['known_union_count_before_new_reviews_and_D12_controls'],'full_port_complete':False},sort_keys=True))
