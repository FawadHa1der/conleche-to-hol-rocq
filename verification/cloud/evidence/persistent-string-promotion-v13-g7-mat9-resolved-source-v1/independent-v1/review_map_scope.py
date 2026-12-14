"""Finite source-only review of the proposed MAT9 direct28/root29 map shape."""
import ast,hashlib,json
from pathlib import Path
I=Path(__file__).parent;Q=I.parent;E=Q.parent;C=E.parent
pins={};sizes={};checks=[]
def read(p,h,size=None):
    with Path(p).open('rb')as f:b=f.read(16*2**20+1)
    assert len(b)<=16*2**20 and hashlib.sha256(b).hexdigest()==h and(size is None or len(b)==size)
    pins[str(p)]=h;sizes[str(p)]=len(b);return b
def yes(label,v):
    assert v,label
    checks.append(label)
def assignment(b,n):return next(x.value for x in ast.parse(b).body if isinstance(x,ast.Assign)and len(x.targets)==1 and isinstance(x.targets[0],ast.Name)and x.targets[0].id==n)
def func(b,n):
    text=b.decode();return ast.get_source_segment(text,next(x for x in ast.parse(b).body if isinstance(x,ast.FunctionDef)and x.name==n))
proposal_path=Q/'review-map-proposal.json'
p=json.loads(read(proposal_path,'490d8c6501782d0cd944ace8c12060643097f2b6081e8fb5933baffb459cc853',36517))
candidate=p['candidate'];mat=read(candidate['path'],candidate['sha256'],62250)
sources=ast.literal_eval(assignment(mat,'SOURCES'))
expected={path:h for path,h in sources.values()};expected[candidate['path']]=candidate['sha256']
yes('proposal is exact actualMAT9 plus all27 unique direct source descriptors',len(sources)==27 and len(expected)==28 and p['proposed_peer_checked_files']==expected and p['proposed_root_checked_files_without_pending_peer']==expected)
direct={path:read(path,h)for path,h in expected.items()}
yes('all28 direct leaves authenticated as bounded source or JSON metadata',len(direct)==28 and all(Path(path).suffix in['.py','.json']for path in direct))
oldmat_path=E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py'
oldmat=read(oldmat_path,'5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71')
old_sources=ast.literal_eval(assignment(oldmat,'SOURCES'));old_direct={path:h for path,h in old_sources.values()};old_direct[str(oldmat_path)]=pins[str(oldmat_path)]
oldroot_path=C/'persistent-string-promotion-boundary-builder-root-source-review-v8.json'
oldroot=json.loads(read(oldroot_path,'aba1a9306377b4ca93ca66ad98700e3af75688d872bf1d4377a90688fd625188'))
oldpeer_ref=oldroot['independent_source_review'];oldpeer=json.loads(read(oldpeer_ref['path'],oldpeer_ref['sha256']))
yes('old28peer and30root counts authenticated',len(oldpeer['checked_files'])==28 and len(oldroot['checked_files'])==30)
common={path:h for path,h in old_direct.items()if oldpeer['checked_files'].get(path)==h}
old_peer_only={path:h for path,h in oldpeer['checked_files'].items()if path not in old_direct}
old_direct_only={path:h for path,h in old_direct.items()if path not in oldpeer['checked_files']}
yes('oldpeer28 is different shape:11shared and17 audit/source swaps',len(common)==11 and len(old_peer_only)==len(old_direct_only)==17 and oldpeer['checked_files']!=old_direct)
root_extras={path:h for path,h in oldroot['checked_files'].items()if path not in oldpeer['checked_files']}
yes('oldroot extras are oldpeer plus root review script',set(root_extras)=={oldpeer_ref['path'],str(E/'persistent-string-promotion-boundary-builder-root-source-v8/review.py')})
decl_path=E/'persistent-string-promotion-boundary-selection-v11-draft/source-resolution-observation-v1/declaration.json'
declaration=json.loads(read(decl_path,'3b38cf56142243822c0c69c8bcf7fc1a60e842eaa32f983c32b208f4d22e8447',5300509));old_sc=declaration['input_refs']
yes('oldSC metadata declares exact15721 without claiming payload capture',len(old_sc)==declaration['file_count']==15721 and declaration['exact_payload_contents_hashed']is False)
yes('all oldMAT root30 and peer28 obligations remain in oldSC',all(old_sc.get(path)==h for d in[oldroot,oldpeer]for path,h in d['checked_files'].items()))
yes('old review records themselves remain in oldSC',old_sc.get(str(oldroot_path))==pins[str(oldroot_path)]and old_sc.get(oldpeer_ref['path'])==oldpeer_ref['sha256'])
retained={path:h for path,h in expected.items()if old_sc.get(path)==h};added={path:h for path,h in expected.items()if path not in old_sc}
yes('new direct map has exact21 retained and7 fresh pairs with no conflict',len(retained)==21 and len(added)==7 and len(retained)+len(added)==28 and retained==p['old_SC_retained_direct_pairs']and added==p['new_direct_pairs'])
yes('known union15728 is only priorSC plus seven direct additions',len(old_sc|added)==p['known_union_count_before_new_reviews_and_D12_controls']==15728 and all((old_sc|added).get(path)==h for path,h in old_sc.items()))
yes('new seven direct byte total1084993 is exact',sum(len(direct[path])for path in added)==p['known_new_direct_pair_bytes']==1084993)
yes('future MAT9 peer/root remain pending and29 count is conditional',p['pending_canonical_MAT9_peer']is p['pending_canonical_MAT9_root']is None and p['resolved_root_count_if_distinct_peer_added']==29)
G=E/'persistent-string-promotion-v13-g7-anchor-key-repair-source-v1'
offline_five={str(G/n)for n in['recovery_operational_v13.candidate.py','source-manifest.json','freeze.json','independent-v1/final-review.json']}|{str(C/'persistent-string-promotion-v13-g7-anchor-key-repair-root-source-review-v1.json')}
yes('five new offline repair leaves excluded from direct28',offline_five.isdisjoint(expected))
readers={name:read(ref['path'],ref['sha256'])for name,ref in p['reader_source_refs'].items()}
capture=func(readers['capture'],'source_review')
yes('capture requires source subset and falseproof flags with no fixedMAT map count',"all(value['checked_files'].get(p)==d for p,d in pins.items())"in capture and "value['issuer']=='root'"in capture and "value['proof_acceptance']is False"in capture and 'len('not in capture and "['schema']"not in capture)
clearance=func(readers['capture_builder'],'clearance')
yes('capture builder requires root peer join and source pin on both reviews',"root['independent_source_review']==peer_ref"in clearance and "record['checked_files'].get(source_ref['path'])==source_ref['sha256']"in clearance and 'len('not in clearance)
binding=func(readers['binding_builder'],'build_records')
yes('binding reads four current review pass/false flags andUTC chronology',"('combined_source_root','combined_source_peer','materializer_root','materializer_peer')"in binding and "utc(review['recorded_utc'])<=stamp"in binding)
planner=func(readers['planner'],'derive_declared_selection')
yes('planner merges whole explicitly named checked maps with supplied counts',"len(addition)==row['declared_count']"in planner and "_merge(pins,origins,addition,row['role']+'.checked_files',forbidden)"in planner and "row['field']=='checked_files'"in planner)
closure=func(mat,'source_closure')
combined_root=json.loads(direct[sources['source_root'][0]]);combined_peer=json.loads(direct[sources['source_peer'][0]])
yes('MAT still consumes distinct full combined901 root and900 peer',len(combined_root['checked_files'])==901 and len(combined_peer['checked_files'])==900 and "memory.map(root['checked_files'])"in closure and "memory.map(plan['source_inputs'])"in closure)
yes('all materializer source_closure bytes including historical delegation unchanged',closure==func(oldmat,'source_closure')and "guard['v7_bind_base_source_closure']"in closure)
boundary_path=E/'persistent-string-promotion-final-boundary-review-source-v6/review.py'
boundary=read(boundary_path,'23384f1a1c7d68d1c478902d432be0b4e0c73d9b8d530f3542fa262dfdb10f68',35330)
boundary_clearance=func(boundary,'source_clearance')
yes('separate final-boundary own source map must remain completely capsule-bound',"all(pins.get(p)==d for p,d in review['checked_files'].items())"in boundary_clearance and "required={str(SELF):source_sha"in boundary_clearance)
yes('proposal explicitly disclaims completeSC fit and operational execution',p['all_future_SC_obligations_enumerated']is False and p['runtime_reader_executed']is False and all(p[k]is False for k in['runtime_admission','execution_authorization','proof_acceptance','full_port_complete']))
with Path(__file__).open('rb')as f:b=f.read(16*2**20+1)
assert len(b)<=16*2**20;pins[str(Path(__file__))]=hashlib.sha256(b).hexdigest()
report={'schema':'promotion_v13_g7_mat9_direct_review_map_independent_scope_v1','proposal_review_passed':True,'blocking_findings':[],
'proposal':{'path':str(proposal_path),'sha256':pins[str(proposal_path)]},'candidate':candidate,'checks':checks,'check_count':len(checks),
'checked_files':{},'offline_audit_checked_files':dict(sorted(pins.items())),
'proposed_direct_peer_map':expected,'peer_direct_count':28,'root_count_if_fresh_observed_peer_added':29,'pending_peer_descriptor':None,'pending_root_descriptor':None,
'old_map_shape':{'peer_count':28,'root_count':30,'direct_source_overlap':11,'old_peer_only_audit_pairs':old_peer_only,'old_direct_only_source_pairs':old_direct_only,'root_extra_pairs':root_extras,'all_old_review_pairs_retained_in_oldSC':True},
'known_selection_delta':{'old_SC':15721,'retained_direct_pairs':21,'new_direct_pairs':added,'new_direct_bytes':1084993,'known_union_before_new_reviews_controls':15728,'complete_future_selection':False},
'conclusion':'The proposed28 direct source leaves and distinct current peer addition to29 meet the finite inspected source-review membership contracts. This is a new explicit map shape, not inherited old28/30 shape. All old maps and15721 physical-selection pairs remain mandatory; nested combined901 and separate historical/final-boundary contracts remain unchanged.',
'conditions':['Observe/authenticate actual MAT9 peer bytes at a distinct current path before adding its digest; no invented peer/root record is issued here.','The future root must join that actual peer, source, UTC chronology and false authority fields; known29 is not a completeSC inventory.','Future configuration must select whole named maps with exact declared counts and retain all old15721 pairs and required aliases.','Generated future capture/boundary/writer consumers and final capsule source clearances remain separately reviewable; this finite trace is not blanket end-to-end admission.'],
'whole_nested_maps_replayed':False,'selected_payloads_read_or_statted':False,'runtime_reader_executed':False,'actual_target_writes':False,'new_root_authority_issued':False,'complete_future_SC_or_phase_fit_established':False,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
raw=(json.dumps(report,sort_keys=True,indent=2)+'\n').encode()
with(I/'review-map-scope.json').open('xb')as f:f.write(raw)
print(json.dumps({'report_sha256':hashlib.sha256(raw).hexdigest(),'checks':len(checks),'metadata_pins':len(pins),'direct_peer_count':28,'conditional_root_count':29,'complete_future_SC_or_phase_fit_established':False,'full_port_complete':False},sort_keys=True))
