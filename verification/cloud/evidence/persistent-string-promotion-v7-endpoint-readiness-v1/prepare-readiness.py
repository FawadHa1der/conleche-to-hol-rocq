#!/usr/bin/env python3
"""Source-only endpoint audit preparation. Never read a proof build."""
import ast,hashlib,json,pathlib,stat
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
O=E/'persistent-string-promotion-v7-endpoint-readiness-v1'
H=E/'persistent-string-promotion-launch-source-v7'
checked={};sizes={};checks=[]
def check(v,msg):
 if not v:raise AssertionError(msg)
 checks.append(msg)
def raw(p,h=None):
 p=pathlib.Path(p);s=p.lstat()
 check(p.is_relative_to(C)and p.resolve(strict=True)==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<16*1024**2,'finite canonical source metadata '+str(p))
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest()
 if h is not None:check(d==h,'exact source metadata SHA '+p.name)
 checked[str(p)]=d;sizes[str(p)]=len(b);return b
def obj(p,h=None):return json.loads(raw(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def save(p,j):
 b=(json.dumps(j,sort_keys=True,indent=2)+'\n').encode();p.open('xb').write(b);checked[str(p)]=hashlib.sha256(b).hexdigest();sizes[str(p)]=len(b)
false={'execution_authorization':False,'compiler_launch_authorized':False,'actual_endpoint_review_performed':False,'proof_acceptance':False,'full_port_complete':False,'usable_as_origin':False}
candidate=obj(C/'persistent-string-promotion-launch-candidate-v7.json','183ed42735688f875bb58e58bc84b6473ce6462b536bc7f2eed061658be8d1f2')
recipe=obj(H/'concrete-launch-recipe.json','f6aba9760ad98ef08d890a5dd9b584dec84258c592befccddf68d1b9b9c33534')
request=obj(H/'expected-request.json','51427b3d099dc8716206cafd5fbfa217831493b98d980ba48cd215ce2ff60506')
derivation=obj(H/'original583-reuse-derivation.json','4acaa9d0464f9ce1fa076bfb5a87a98804c0e2cd527f6425e2b8c5c8c60f00f3')
plan=obj(candidate['plan']['path'],candidate['plan']['sha256']);pins=obj(candidate['pins']['path'],candidate['pins']['sha256'])
check(len(plan['modules'])==len(plan['order'])==plan['module_count']==len(pins)==694,'exact694 source plan census')
check(sum(len(v['imports'])for v in plan['modules'].values())==6675,'exact6675 dependency edges')
check(pins=={n:v['sha256']for n,v in plan['modules'].items()},'all694 source pins agree with dependency plan')
check(len(set(plan['order']))==694 and set(plan['order'])==set(pins),'complete distinct694 ordering')
positions={n:i for i,n in enumerate(plan['order'])}
check(all(positions[d]<positions[n]for n,v in plan['modules'].items()for d in v['imports']),'strict topological dependency order')
check(len(derivation['reuse_in_new_topological_order'])==derivation['reuse_count']==577 and len(derivation['fresh_compile_in_order'])==derivation['fresh_count']==117,'exact577 reuse and117 fresh')
check(set(derivation['reuse_in_new_topological_order']).isdisjoint(derivation['fresh_compile_in_order'])and set(derivation['reuse_in_new_topological_order'])|set(derivation['fresh_compile_in_order'])==set(pins),'disjoint complete reuse/fresh partition')
check(candidate['command_argv']==recipe['producer_argv'],'candidate exact producer argv equals concrete recipe')
check(request['partial_result_sha256']==candidate['baseline_partial_result']['sha256']==derivation['original_partial583_certificate_sha256']=='66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3','only original accepted583 origin selected')
check(request['resource_contract']==candidate['resource_contract']==recipe['resource_contract'],'frozen resource contract joins')
check(request['build']==candidate['destinations']['build']==recipe['fresh_build'],'exact fresh V7 build path')
driver=raw(candidate['producer']['path'],candidate['producer']['sha256']).decode()
auditorpath=C/'review_rocq_extension_v3.py';auditor=raw(auditorpath,'35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281').decode()
rootpath=E/'rocq-extension-readonly-root-review-v3/review.json';root=obj(rootpath,'69934a6a281a8882cc08a932774abfa8f811ac30ad1543f24f2f83ab9f48a1d0')
peerpath=E/'rocq-extension-independent-adversarial-v3/independent-source-review-v3.json';peer=obj(peerpath,'85f1f4a8b40a8e8ef6df034f5b438262ce3b0f11224f10168dc32d8fc58fe1bd')
check(root['verifier_sha256']==peer['candidate_sha256']==checked[str(auditorpath)],'existing root/peer exact auditor source clearance')
check(root['independent_peer_review_sha256']==checked[str(peerpath)]and peer['blockers']==[],'root binds nonwithdrawn V3 peer clearance')
check(peer['compiler_or_kernel_executed']is False and peer['usable_as_origin']is False and root['actual_build_invocation']is False,'historical source clearance is not actual result acceptance')
helperpins=None
for n in ast.parse(auditor).body:
 if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='PINNED'for t in n.targets):helperpins=ast.literal_eval(n.value)
check(type(helperpins)is dict and len(helperpins)==6,'exact six auditor helper dependencies')
for name,h in helperpins.items():raw(C/name,h)
check(helperpins['rocq_extend_partial_v3.py']==candidate['producer']['sha256'],'auditor supports exact selected partial producer')
functions={n.name:ast.get_source_segment(auditor,n)for n in ast.parse(auditor).body if isinstance(n,ast.FunctionDef)}
for phrase in ['complete passed whole-kernel result required','complete terminal command sequence differs','whole result reconstruction/counts differ','complete origin changed during review','complete toolchain inventory changed before review completed']:
 check(phrase in functions['verify_completed_extension'],'immutable auditor obligation '+phrase)
check('verify_completed_extension' in functions['main'] and 'print(json.dumps(report' in functions['main'],'existing auditor produces stdout report only')
check("fields = {'driver_sha256': identity['driver_sha256'], 'plan_sha256': identity['plan_sha256']"in functions['check_launch'],'exact flat launch projection interface')
projection={'schema':'persistent_string_promotion_v7_endpoint_readonly_launch_projection_v1','command_argv':candidate['command_argv'],'driver_sha256':candidate['producer']['sha256'],'plan_sha256':candidate['plan']['sha256'],'source_pins_sha256':candidate['pins']['sha256'],'partial_certificate_sha256':candidate['baseline_partial_result']['sha256'],'source_candidate':ref(C/'persistent-string-promotion-launch-candidate-v7.json'),'concrete_recipe':ref(H/'concrete-launch-recipe.json'),'expected_request':ref(H/'expected-request.json'),'projection_scope':'Exact source-only field projection for the existing read-only auditor check_launch interface. No runtime request, result, identity, terminal or permission is inferred.',**false}
save(O/'reviewed-launch-projection.json',projection)
command=['python3','-B',str(auditorpath),'--result',str(pathlib.Path(request['build'])/'partial-extension-result.json'),'--prefix',request['prefix'],'--result-sha256',None,'--identity-sha256',None,'--request-sha256',None,'--launch-plan',str(O/'reviewed-launch-projection.json'),'--launch-plan-sha256',checked[str(O/'reviewed-launch-projection.json')]]
save(O/'command-template.json',{'schema':'persistent_string_promotion_v7_endpoint_readonly_command_template_v1','argv':command,'cwd':str(R),'auditor':ref(auditorpath),'source_root_review':ref(rootpath),'source_peer_review':ref(peerpath),'actual_terminal_collection':None,'actual_result_descriptor':None,'actual_identity_descriptor':None,'actual_request_descriptor':None,'holds':'Do not invoke before the exact full guarded proof terminal and independently selected actual result/identity/request hashes are supplied. Actual audit stdout/terminal must be retained separately; no proof tools may be invoked.',**false})
obligations=['Authenticate the complete guarded proof outer start/all polls/final terminal for the future V7 session, whose actual identifier has not yet been issued against reviewed dispatch and consumed one-shot gate; require primitive exit zero for success, no missing or replayed chunks.','Independently pin actual partial-extension-result.json, identity.json and request.json only after completed terminal; actual request bytes must equal frozen expected-request51427b3d.','Run the already reviewed read-only auditor35c on those explicit anchors with this exact launch projection; retain complete stdout and tool terminal. It must not invoke compiler, kernel or HOL tools.','Require exact694 sources/objects/compile markers,577 original583 reuse copies and117 fresh successful compiler receipts; reject all failed generations and isolated diagnostic objects as origins.','Require both retained coqdep sort and adjacency outputs to reconstruct the exact694/6675 plan, current/staged source hashes and complete dependency-closed reuse.','Require full original583/preflight/ultimate original lineage, unchanged metadata snapshots, exact inherited/current object bytes and fixed toolchain library inventory on both auditor passes.','Require exactly120 new command receipts in order:2 dependency passes,117 fresh compiles and1 whole-target recursive kernel audit. Require fixed source-dependent policies and complete linked raw attempts.','Require whole-target coqchk recursive success and each of the four parsed assumption categories explicitly present and empty; missing, duplicate or nonempty categories fail.','Require exact result/identity reconstruction, proof_acceptance=false,full_port_complete=false,usable_as_origin=false and no inferred mathematical correspondence acceptance.','Perform auditor final artifact/source/control/path-binding/topology/file-set/toolchain rechecks. Its report outer_process_exit_status remains null; the independent outer terminal review is a separate required join.','If the actual producer fails or its evidence audit fails, issue an honest failure record and preserve/archive that exact generation; do not issue success or reusable-origin authority.']
save(O/'obligations.json',{'schema':'persistent_string_promotion_v7_endpoint_independent_obligations_v1','obligations':obligations,'expected_counts':{'sources':694,'dependency_edges':6675,'reuse':577,'fresh_compiles':117,'new_command_receipts':120},'source_origin':candidate['baseline_partial_result'],'future_actual_anchors':{'full_terminal':None,'result':None,'identity':None,'request':None,'read_only_auditor_report':None},**false})
for p in sorted(O.glob('*tool-return.json')):raw(p)
raw(pathlib.Path(__file__).resolve())
result={'schema':'persistent_string_promotion_v7_endpoint_readiness_source_checks_v1','checks_passed':len(checks),'checks':list(checks),'checked_files':dict(checked),'file_sizes':dict(sizes),'scope':'Only immutable C source/metadata read; no proof build, toolchain payload, current generated source, live result, process scan or proof tool touched. Existing auditor reused unchanged; no new actual reviewer required.','source_ready_for_root_review':True,**false}
save(O/'readiness-checks.json',result)
print(json.dumps({'checks_passed':len(checks),'checked_files':len(result['checked_files']),'projection':ref(O/'reviewed-launch-projection.json'),'command_template':ref(O/'command-template.json'),'obligations':ref(O/'obligations.json'),'readiness':ref(O/'readiness-checks.json'),'full_port_complete':False},sort_keys=True))
