"""Root admission for the retry's initial SC plus H capture stage only."""
import copy,datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
P=E/'persistent-string-promotion-v13-initial-capture-retry-phase-source-v1'
HERE=Path(__file__).resolve().parent
checked={}
def read(p,h):
    p=Path(p);assert p.is_relative_to(C) and p.is_file() and not p.is_symlink() and p.stat().st_size<=16*2**20
    b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h
    assert str(p)not in checked or checked[str(p)]==h
    checked[str(p)]=h;return b
def doc(p,h):return json.loads(read(p,h))
def save(p,x):
    b=(json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
    with p.open('xb')as f:f.write(b)
    return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
m=doc(P/'final-ledger-v1/manifest.json','a6a2ee9d62d60fb87852ff26319db4d100e15956f9c1fb8012e7b5876a7973a9')
for d in m['artifacts'].values():assert len(read(d['path'],d['sha256']))==d['bytes']
doc(P/'final-ledger-v1/freeze.json','32f8356604a4bdc7d2b11cbd126313196a4a24efc6a639a3b2a65658479e99bc')
ledger_ref={'path':str(P/'final-ledger-v1/ledger-v1.json'),'sha256':'d86f95efe8b79db7859cef6fb3e3dade32accd2944192247968cb3334214593d'}
peer_ref={'path':str(P/'independent-v5/final-review-v1.json'),'sha256':'2e3f2bb2dd4166a837f6fe3c26f324f20c362c595d490b697df850a74af03648'}
ledger=doc(ledger_ref['path'],ledger_ref['sha256']);peer=doc(peer_ref['path'],peer_ref['sha256'])
assert ledger['source_phase_review_passed']is True and peer['source_phase_review_passed']is True
assert ledger['blocking_findings']==peer['blocking_findings']==[] and peer['independent_check_count']==134
assert peer['reviewed_ledger']==ledger_ref
for r in (ledger,peer):
    for k in ('execution_authorization','proof_acceptance','full_port_complete','initial_stage_root_admission_decision_issued','final_phase_budget_admitted','hard_python_heap_or_RSS_bound_proved','all_later_U_K_R_counted','actual_request_or_capture_performed'):
        assert r[k]is False
for p,h in ledger['checked_files'].items():read(p,h)
for p,h in peer['checked_source_metadata'].items():read(p,h)
a=ledger['provider_accounting'];b=ledger['persistent_external_raw'];enforcement=ledger['resource_enforcement']
assert a['SC_files']==15721 and a['SC_bytes_advisory']==1879160269
assert a['H_source_forecast_bytes']==142293 and a['conditional_prepared_files']==15722
assert a['conditional_P_SC_plus_H_bytes']==a['SC_bytes_advisory']+a['H_source_forecast_bytes']==1879302562
assert a['I_reserved_bytes']==16777216 and a['W_reserved_bytes']==50331648 and a['D_max_failed_whole_bytes']==132759064
total=a['conditional_P_SC_plus_H_bytes']+a['I_reserved_bytes']+a['W_reserved_bytes']+a['D_max_failed_whole_bytes']
assert total==a['conditional_sum_bytes']==2079170490
assert a['unchanged_limit']==2147483648 and a['conditional_remaining_bytes']==a['unchanged_limit']-total==68313158
assert a['count_limit']==16384 and a['leaf_limit']==268435456 and a['conditional_prepared_files']<=a['count_limit']
assert a['failure_poison_keeps_D_and_reservations_charged']is True
assert b['main_request_raw_source_max']==1512 and b['sum_B_source_max']==3211238
assert b['sum_B_source_max']==sum(b[k]for k in ('loader_capture_source','main_binding_raw','main_materializer_source','main_request_raw_source_max'))
assert b['MAT_binding_encoded_bytes']==3126408 and b['successful_result_raw_forecast']==3244813
assert b['successful_result_raw_forecast']>=b['MAT_binding_encoded_bytes']
totals=[row['conditional_value']for row in ledger['phase_payload_and_reservation_formulas']]
assert totals==[51249740,1932151074,2093438204,2138057915,2103285973,2095604271]
assert enforcement['issuer_before_request_min_effective_headroom_bytes']==11*2**30
assert enforcement['issuer_before_request_min_disk_bytes']==4*2**30
assert enforcement['capture_has_continuous_RSS_or_time_watchdog']is False and enforcement['ordinary_proof_sampled_guards_unchanged']is True
capture_ref=ledger['concrete_capture_source_review'];issuer_ref=ledger['concrete_issuer_source_review']
assert capture_ref['sha256']=='be96850c3850a5c91b6bf8fa8e3a14902fa175f8cd78e0134679fde1de6ef5df'
assert issuer_ref['sha256']=='20d0a340f66204ccc07921821db78696e672ec73d8cd82e69fa1a46e79bc4a0b'
capture=doc(capture_ref['path'],capture_ref['sha256']);issuer=doc(issuer_ref['path'],issuer_ref['sha256'])
assert capture['source_review_passed']is issuer['source_review_passed']is True
assert len(capture['checked_files'])==10 and len(issuer['checked_files'])==5
for p,h in issuer['checked_files'].items():read(p,h)
role_ref={'path':str(E/'persistent-string-promotion-boundary-selection-v11-draft/role-static-contract-v1/contract-v1.json'),'sha256':'26835a71806d796e19f684fa26e642ab660fa74d0637ace97c3f94f141801fa2'}
role=doc(role_ref['path'],role_ref['sha256']);assert role['runtime_admission']is False
source_review=save(HERE/'source-review.json',{'schema':'promotion_v13_retry_initial_capture_phase_root_source_review_v1','issuer':'root',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'ledger':ledger_ref,'independent_source_review':peer_ref,
    'checked_source_metadata':dict(sorted(checked.items())),'source_phase_review_passed':True,'blocking_findings':[],
    'conditional_payload_reservation_totals':totals,'hard_python_heap_or_RSS_bound_proved':False,
    'proof_acceptance':False,'full_port_complete':False})
record={
    'schema':'promotion_v13_initial_capture_stage_root_admission_v2','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'scope':'Only initial retry SC+H preparation capture, exact reviewed command and unchanged issuer/resource/runner preflight checks. No compiler, boundary, writer or final U/K/R admission.',
    'source_review':source_review,'capture_root_source_review':capture_ref,'request_issuer_root_source_review':issuer_ref,'role_contract':role_ref,
    'initial_capture_stage_admitted':True,'capture_request_issuance_authorized':True,
    'prepared_count':15722,'provider_conditional_sum_bytes':total,'provider_margin_bytes':68313158,
    'conditional_raw_and_reservation_max_bytes_excluding_other_heap':max(totals),
    'pre_dispatch_conditions':ledger['root_remaining_preconditions'],
    'runtime_conditions':['Preflight actual15721 leaves/1879160269B with unchanged256MiB leaf and2GiB aggregate caps.',
        'Provider SC+H retains16MiB index,48MiB work and132759064B failed-whole reservation.',
        'Both complete hash/identity passes and final identity checks; every actual terminal return retained.',
        'Root and independent actual preparation acceptance required before fresh scan and later stages.'],
    'remaining_allocations':'Fixed source-arguments/metadata/outcome/error encodings, parsed objects, Unicode/container overhead, namespaces and cycles remain separately documented. No whole-process peak or hard heap/RSS bound is asserted.',
    'future_identity_widths_guaranteed':False,'continuous_capture_RSS_watchdog_present':False,
    'actual_capture_started':False,'all_later_U_K_R_counted':False,'final_phase_budget_admitted':False,
    'compiler_launch_authorized':False,'gate_issued':False,'proof_acceptance':False,'full_port_complete':False}
admission=save(C/'persistent-string-promotion-v13-initial-capture-stage-root-admission-v2.json',record)
print(json.dumps({'source_review':source_review,'initial_stage_admission':admission,'checked_source_metadata_files':len(checked),
    'provider_conditional_sum_bytes':total,'initial_stage_only':True,'actual_capture_started':False,'full_port_complete':False},sort_keys=True))
