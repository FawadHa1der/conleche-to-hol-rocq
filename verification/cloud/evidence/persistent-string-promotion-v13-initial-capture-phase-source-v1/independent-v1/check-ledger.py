"""Independently review the exact held initial-capture phase ledger."""
import hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
A=E/'persistent-string-promotion-v13-initial-capture-phase-source-v1';O=Path(__file__).parent
checked={};checks=[]
def need(v,label):
 assert v,label
 checks.append(label)
def raw(p,h=None):
 p=Path(p);need(p.is_relative_to(C),'explicit source/metadata '+p.name)
 b=p.read_bytes();need(len(b)<=16*2**20,'bounded source/metadata '+p.name)
 d=hashlib.sha256(b).hexdigest();need(h is None or h==d,'pinned bytes '+p.name)
 need(str(p)not in checked or checked[str(p)]==d,'consistent pin '+p.name);checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
need(bool(sys.flags.isolated and sys.dont_write_bytecode),'isolated bytecode-free source review')
facts=doc(O/'source-facts.json','3b0ee5e2b39ce158c60b724dc8e287be790b9cff6de17469be8c34789237ca9e')
need(facts['source_fact_checks_passed']is True and facts['check_count']==64,'64 independent source assertions passed')
for p,h in facts['checked_files'].items():raw(p,h)
ledger_path=A/'ledger-v4.json';ledger=doc(ledger_path,'717c0678f90d4fed68a96f90e01dc1f439de283b608761c489968e5f36d9a4b7')
need(ledger['source_phase_review_passed']is True and ledger['blocking_findings']==[],'selected ledger source assertions pass')
for p,h in ledger['checked_files'].items():raw(p,h)
for k in ['actual_current_payload_hashes_or_identities_accepted','actual_request_or_capture_performed','all_later_U_K_R_counted','execution_authorization','final_phase_budget_admitted','full_port_complete','hard_python_heap_or_RSS_bound_proved','initial_stage_root_admission_decision_issued','proof_acceptance','provider_prepare_or_runtime_consumer_called']:
 need(ledger[k]is False,'no unsupported authority or completeness '+k)
a=ledger['provider_accounting'];b=ledger['persistent_external_raw'];phases=ledger['phase_payload_and_reservation_formulas']
need(a['SC_files']==15714 and a['prepared_files']==15715 and a['count_limit']==16384,'SC plus one H slot remains below cap')
need(a['SC_bytes_advisory']==1879111469 and a['H_successful_shape_bytes']==142293,'advisory SC and predicted H preserved')
P=1879111469+142293;I=16777216;W=50331648;D=132759064
need(a['P_SC_plus_H_bytes']==P and a['I_reserved_bytes']==I and a['W_reserved_bytes']==W and a['D_max_failed_whole_bytes']==D,'provider exact four terms')
need(a['sum_bytes']==P+I+W+D==2079121690 and a['remaining_bytes']==2**31-a['sum_bytes']==68361958,'provider sum and cap margin')
need(a['failure_poison_keeps_D_and_reservations_charged']is True,'no failure-charge release assumption')
template_path=E/'persistent-string-promotion-boundary-preparation-source-v9/root-request-template.json'
template=doc(template_path,'3afd315c77c0401671d6c3172b626b63df987f4ddb909f9394009d3f43f19bb4')
need(template['issued_utc']is None and template['runner_root_source_review']['sha256']is None,'source-only inert request template')
# Ephemeral encoding-length model only, never persisted as an operational request.
template['issued_utc']='2000-01-01T00:00:00.123456+00:00';template['runner_root_source_review']['sha256']='0'*64
request_max=len((json.dumps(template,indent=2,sort_keys=True,allow_nan=False)+'\n').encode())
need(request_max==b['main_request_raw_source_max']==1510,'fixed UTC maximum-width request length')
B=21066+3124899+62250+request_max;Cref=1179744;H=142293;result=3243304;inventory=16003938;J=16328537;pinmap=2883764;owner=P+I+W+D
need(b['sum_B_source_max']==B==3209725,'persistent loader/request/binding/MAT raw sum')
need(b['prepared_context_reference_construction_peak']==Cref,'context reference allowance preserved outside provider')
need(b['H_duplicate_history_raw']==H and b['successful_result_raw']==result,'duplicate H and returned result counted')
need(len(phases)==6,'six listed source phase categories')
expected=[B+3*inventory,1879878851+B+3*J,owner+B+Cref+H+3*result,owner+B+Cref+H+result+2*2**20+3*J,owner+B+Cref+H+result+J,owner+B+Cref+H+result+3*pinmap]
need([p['conditional_value']for p in phases]==expected,'independently rederived all six conditional phase sums')
need(phases[1]['chunks_plus_join_only_envelope']==facts['first_pass_source_upper_envelope_bytes_stat_only'],'firstpass chunks/join envelope distinguished from row encoding')
need(phases[1]['single_row_encoding_bound_bytes']==phases[3]['single_row_encoding_bound_bytes']==J,'conservative one-row bound uses full successful journal length')
need(phases[1]['conditional_row_payload_allowance']==3*J,'separate firstpass row serialization allowance')
need('2*1MiB' in phases[3]['formula']and facts['streaming_read_transition_raw_bound_bytes']==2*2**20,'two-block RHS transition charged')
need('not a whole-process peak or heap bound' in ledger['formula_scope'],'scope excludes unproved whole heap/RSS bound')
need('conditional on previously observed decimal widths'in ledger['formula_scope'],'width forecasts remain conditional')
need(len(ledger['additional_success_and_failure_metadata_allocations'])>=3,'other successful and failure metadata serializers explicitly retained')
need('No GC release or zero poison cost is assumed.'in ' '.join(ledger['heap_and_namespace_obligations']),'namespace/poison liveness assumption preserved')
need('SC+H only' in ledger['phase_separation']['prior_ledger_addendum'],'additive separation from prior final-admission ledger')
guard=ledger['resource_enforcement']
need(guard['issuer_before_request_min_effective_headroom_bytes']==11*2**30 and guard['issuer_before_request_min_disk_bytes']==4*2**30,'unchanged issuer resource minima')
need(guard['capture_has_continuous_RSS_or_time_watchdog']is False and 'One synchronous pre-request observation'in guard['observation_scope'],'one-time observation not continuous enforcement')
need(len(ledger['root_remaining_preconditions'])==4,'quiescence resources actualcapture and independent acceptance remain prerequisites')
raw(Path(__file__))
review={'schema':'promotion_v13_initial_capture_phase_independent_review_v1','reviewer':'/root/capture_phase_recovery/phase_peer','source_review_passed':True,'blocking_findings':[],'ledger':{'path':str(ledger_path),'sha256':checked[str(ledger_path)]},'source_facts':{'path':str(O/'source-facts.json'),'sha256':checked[str(O/'source-facts.json')]},'checked_files':dict(sorted(checked.items())),'check_count':len(checks),'checks':checks,'separate_source_fact_checks':64,'all_six_conditional_phase_sums_rederived':True,'fixed_request_maximum_width_rederived_in_memory_only':True,'initial_capture_scope_is_SC_plus_H':True,'later_U_K_R_and_final_gate_obligations_preserved':True,'streaming_two_block_transition_correction_checked':True,'row_serializer_and_context_reference_additions_checked':True,'one_time_resource_guard_scope_preserved':True,'hard_python_heap_or_RSS_bound_proved':False,'initial_capture_admitted_by_this_review':False,'runtime_or_provider_or_consumer_executed':False,'actual_payload_or_stat_observed':False,'modeled_operational_artifact_written':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'review.json'
with p.open('x')as f:json.dump(review,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'review':{'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()},'check_count':len(checks),'checked_files':len(checked),'full_port_complete':False},sort_keys=True))
