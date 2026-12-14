"""Root clearance of initial SC+H capture under existing runtime checks."""
import datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
A=E/'persistent-string-promotion-v13-initial-capture-phase-source-v1';O=Path(__file__).parent
checked={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.is_file()and not p.is_symlink()
 b=p.read_bytes();assert len(b)<=32*2**20;sha=hashlib.sha256(b).hexdigest()
 assert h is None or h==sha,(str(p),sha,h)
 assert str(p)not in checked or checked[str(p)]==sha;checked[str(p)]=sha;return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def save(p,d):
 b=(json.dumps(d,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
assert sys.flags.isolated and sys.dont_write_bytecode
ledger=doc(A/'ledger-v4.json','717c0678f90d4fed68a96f90e01dc1f439de283b608761c489968e5f36d9a4b7')
peer=doc(A/'independent-v1/review.json','a9585428b38705a45397f6966ffb2edd48ccc39d9ff4ea4b6f09480abdea840a')
assert ledger['source_phase_review_passed']is True and ledger['blocking_findings']==[]
assert peer['source_review_passed']is True and peer['blocking_findings']==[]
for j in [ledger,peer]:
 assert j['proof_acceptance']is j['full_port_complete']is False
 for p,h in j['checked_files'].items():read(p,h)
pa=ledger['provider_accounting']
assert pa['SC_files']==15714 and pa['prepared_files']==15715 and pa['count_limit']==16384
assert pa['SC_bytes_advisory']==1879111469 and pa['H_successful_shape_bytes']==142293
assert pa['P_SC_plus_H_bytes']==1879111469+142293
assert pa['I_reserved_bytes']==16777216 and pa['W_reserved_bytes']==50331648 and pa['D_max_failed_whole_bytes']==132759064
assert pa['sum_bytes']==pa['P_SC_plus_H_bytes']+pa['I_reserved_bytes']+pa['W_reserved_bytes']+pa['D_max_failed_whole_bytes']==2079121690
assert pa['unchanged_limit']==2147483648 and pa['remaining_bytes']==2147483648-2079121690==68361958
assert pa['leaf_limit']==268435456 and pa['failure_poison_keeps_D_and_reservations_charged']is True
B=3209725;I=16003938;J=16328537;M=2883764;H=142293;Q=3243304;T=2079121690;CTX=1179744
assert ledger['persistent_external_raw']['sum_B_source_max']==B
expected=[B+3*I,1879878851+B+3*J,T+B+CTX+H+3*Q,T+B+CTX+H+Q+2*1048576+3*J,T+B+CTX+H+Q+J,T+B+CTX+H+Q+3*M]
assert [v['conditional_value']for v in ledger['phase_payload_and_reservation_formulas']]==expected
assert max(expected)==2137979519
resource=ledger['resource_enforcement']
assert resource['issuer_before_request_min_effective_headroom_bytes']==11*2**30
assert resource['issuer_before_request_min_disk_bytes']==4*2**30
assert resource['capture_has_continuous_RSS_or_time_watchdog']is False
for k in ['actual_current_payload_hashes_or_identities_accepted','actual_request_or_capture_performed','all_later_U_K_R_counted','final_phase_budget_admitted','hard_python_heap_or_RSS_bound_proved','initial_stage_root_admission_decision_issued','provider_prepare_or_runtime_consumer_called']:assert ledger[k]is False
contract_path=E/'persistent-string-promotion-boundary-selection-v10-draft/role-static-contract-v1/contract-v2.json'
contract=doc(contract_path,'f337ea7bede08bcaa53c15ec032db92eec0334870c32424a19554b4cac72a83e')
assert contract['phase_equations']['captured_preparation']=='S_C disjoint-union H'
assert contract['limits']['necessary_provider_physical_max_bytes']==1947615720
capture_path=C/'persistent-string-promotion-boundary-preparation-root-source-review-v9.json'
capture=doc(capture_path,'5d7683c660f93f8f42856ea53bc4082c1e47d9e521030b118529e2e750ff9d8b')
issuer_path=C/'persistent-string-promotion-v13-capture-issuer-root-source-review-v1.json'
issuer=doc(issuer_path,'c4d8e53d08e8cee9020235ae26a93174d120255931d9e1000465e4d7fafd7b25')
for j in [capture,issuer]:
 assert j['issuer']=='root'and j['source_review_passed']is True and j['blocking_findings']==[]
 assert j['proof_acceptance']is j['full_port_complete']is False
 for p,h in j['checked_files'].items():read(p,h)
source=read(capture['source']['path'],capture['source']['sha256']).decode()
assert "complete=={**original,history_ref['path']:history_ref['sha256']}"in source
assert 'need(total<=MAX_TOTAL' in source and "need(total==EXPECTED_BYTES"in source
assert 'MAX_FILES = 16384;MAX_LEAF=256*2**20;MAX_TOTAL=2*2**30'in source
assert 'block=os.read(fd,min(1048576,remaining))'in source
issuer_source=read(issuer['source']['path'],issuer['source']['sha256']).decode()
assert "assert min(mem['MemAvailable'],limit-used)>=11*2**30 and disk>=4*2**30"in issuer_source
read(Path(__file__))
stamp=datetime.datetime.now(datetime.timezone.utc).isoformat()
audit=save(O/'source-review.json',{'schema':'promotion_v13_initial_capture_phase_root_source_review_v1','issuer':'root','recorded_utc':stamp,'checked_files':dict(sorted(checked.items())),'ledger':ref(A/'ledger-v4.json'),'independent_source_review':ref(A/'independent-v1/review.json'),'source_review_passed':True,'blocking_findings':[],'provider_sum_independently_recomputed':T,'all_six_conditional_payload_formulas_recomputed':expected,'source_only':True,'actual_capture_started':False,'proof_acceptance':False,'full_port_complete':False})
admission=save(C/'persistent-string-promotion-v13-initial-capture-stage-root-admission-v1.json',{'schema':'promotion_v13_initial_capture_stage_root_admission_v1','issuer':'root','recorded_utc':stamp,'source_review':audit,'capture_root_source_review':ref(capture_path),'request_issuer_root_source_review':ref(issuer_path),'role_contract':ref(contract_path),'initial_capture_stage_admitted':True,'capture_request_issuance_authorized':True,
 'scope':'Only initial SC+H preparation capture, using exact reviewed command and unchanged issuer resource and runner preflight checks. No compiler, boundary, writer or final U/K/R admission.',
 'pre_dispatch_conditions':['All source writers quiescent; root serial orchestration.','Exact issuer observes at least11GiB effective headroom and4GiB disk before request.','Request follows source clearances and binding; no output generation reuse.'],
 'runtime_conditions':['Preflight actual15714 leaves/1879111469B with256MiB per-leaf and2GiB aggregate caps.','Provider SC+H accounting retains unchanged16MiB index,48MiB work and132759064B failed-whole reservation.','Both complete hash/identity passes and final identity checks; full actual terminal collection retained.','Root and independent actual preparation acceptance required before fresh scan and later stages.'],
 'provider_conditional_sum_bytes':T,'provider_margin_bytes':68361958,'prepared_count':15715,'conditional_raw_and_reservation_max_bytes_excluding_other_heap':max(expected),
 'remaining_allocations':'Fixed source-arguments/metadata/outcome/error encodings, parsed objects, Unicode/container overhead, namespaces and cycles remain separately documented. No whole-process peak or hard heap bound is asserted.',
 'future_identity_widths_guaranteed':False,'continuous_capture_RSS_watchdog_present':False,'all_later_U_K_R_counted':False,'final_phase_budget_admitted':False,'actual_capture_started':False,'compiler_launch_authorized':False,'gate_issued':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'source_review':audit,'stage_admission':admission,'checked_source_metadata':len(checked),'initial_capture_only':True,'actual_capture_started':False,'full_port_complete':False},sort_keys=True))
