"""Independent source/metadata checks; never loads a runtime consumer."""
import ast,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v10-draft';O=Path(__file__).parent
checked={};sizes={};checks=[]
def need(value,label):
 assert value,label
 checks.append(label)
def raw(p,h):
 p=Path(p);need(p.is_relative_to(C),'explicit source metadata domain '+p.name)
 b=p.read_bytes();need(len(b)<=16*2**20,'bounded source metadata '+p.name)
 sha=hashlib.sha256(b).hexdigest();need(sha==h,'exact hash '+p.name)
 checked[str(p)]=sha;sizes[str(p)]=len(b);return b
def doc(p,h):return json.loads(raw(p,h))
need(bool(sys.flags.isolated and sys.dont_write_bytecode),'isolated bytecode-free metadata checker')
capture_path=E/'persistent-string-promotion-boundary-preparation-source-v9/prepare.py'
capture=raw(capture_path,'925277ef910d02dfdeb7f1d8ebb01ad23ad807d52c6aea8c870a91a926e8bbd8').decode()
issuer=raw(E/'persistent-string-promotion-boundary-preparation-root-launch-v10/issue-request.py','90a6a3fcc5ab86762928af4f8944381f5f4782e12da831bf7ac52c78f5a13396').decode()
mat=raw(E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py','5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71').decode()
provider=raw(E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/provider.draft09.py','b55630fa703309092b4cbbbf21e90287d89aca7ac570bfb652ac7fe0e5095ce3').decode()
policy=doc(E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json','de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43')
contract=doc(D/'role-static-contract-v1/contract-v2.json','f337ea7bede08bcaa53c15ec032db92eec0334870c32424a19554b4cac72a83e')
obs=doc(C/'persistent-string-promotion-v13-initial-selection-root-source-observation-v1.json','66f06d30745297cb98a37c43d60b842473e04daa9e435e79f71aebe197c0e2d1')
forecast=doc(E/'persistent-string-promotion-v13-history-preparation-size-source-v1/final-review.json','b321c48077c5b8e64149e2be1d7efb26161c75831123648c02568a0cfd50d20f')
old=doc(E/'persistent-string-promotion-v13-selection-phase-admission-source-v1/phase-ledger.json','ec4be3f3abd8acc21472d05a907417904bfdb506b99226101cca87bc0a2772e7')
need(obs['input_count']==15714 and obs['physical_bytes_stat_only']==1879111469,'reviewed SC advisory count and bytes')
need(forecast['history_prediction_bytes']==142293 and forecast['conditional_preparation_result_bytes_lower']==forecast['conditional_preparation_result_bytes_upper']==3243304,'independently checked source-shape H and result predictions')
need(forecast['provider_prepare_or_actual_consumer_called']is False and obs['payload_hashes_reverified']is False,'source observations grant no payload/runtime acceptance')
need(contract['phase_equations']['captured_preparation']=='S_C disjoint-union H','capture phase separate from U/K/R')
need(contract['phase_equations']['boundary']=='S_B = U disjoint-union K' and contract['phase_equations']['writer']=='S_W = U disjoint-union K disjoint-union R','later phase equations retained')
need('Review complete concrete source and terminal contracts before any operational request.' in contract['later_required_controls']['capture_source'],'capture explicit concrete source prerequisite')
need("complete=={**original,history_ref['path']:history_ref['sha256']}"in capture,'capture exact SC plus H returned map')
need("memory.pins==complete"in capture and "set(memory.buffers)==set(complete)"in capture,'complete returned memory map checked')
need("memory.buffers[p]is raw"in capture,'captured raw bytes reused by identity')
need("phase_mode='prepare-only'"in capture,'capture summary prepare-only')
prepare=next(n for n in ast.parse(mat).body if isinstance(n,ast.FunctionDef)and n.name=='prepare')
prepare_text=ast.get_source_segment(mat,prepare)
need(prepare_text.index('history_ref=memory.add_history(history)')<prepare_text.index("representation_provider=h['new_representation_provider'](inputs)"),'H added before owner/provider creation')
need("begin_phase('materializer.prepare')"in prepare_text and "finish_phase()"in prepare_text,'one exact prepare phase')
need("materializer.validate"not in prepare_text,'prepare does not invoke writer validate phase')
need('MAX_FILES = 16384;MAX_LEAF=256*2**20;MAX_TOTAL=2*2**30'in capture,'unchanged capture physical limits')
need('need(total==EXPECTED_BYTES'in capture and 'len(pins)==EXPECTED_FILES'in capture,'actual capture exact census rechecked')
need('0<=s.st_size<=MAX_LEAF'in capture and 'need(total<=MAX_TOTAL'in capture,'pre-read leaf and aggregate enforcement')
need(policy['physical_limits']=={'max_files':16384,'max_leaf_bytes':268435456,'max_total_bytes':2147483648},'provider physical limits unchanged')
budget=policy['provider_budget'];need(budget['permanent_index_reserve_bytes']==16777216 and budget['operation_work_reserve_bytes']==50331648,'fixed provider reservations')
need(budget['shared_poison_retains_buffer_and_charge']is True,'poison retains charge and data')
P=1879111469+142293;charged=P+16777216+50331648+132759064
need(P==1879253762 and charged==2079121690 and 2**31-charged==68361958,'initial provider arithmetic with derived whole retained')
need(15714+1==15715<16384 and 145236068<268435456,'initial count reserve and largest observed leaf below caps')
need('full later U/K/R source/control closure and exact sizes'in old['required_before_concrete_admission'],'old whole-project ledger remains explicitly preserved')
read_leaf=next(n for n in ast.parse(capture).body if isinstance(n,ast.FunctionDef)and n.name=='read_leaf')
loop=next(n for n in ast.walk(read_leaf)if isinstance(n,ast.While))
assign=loop.body[0]
need(isinstance(assign,ast.Assign)and isinstance(assign.targets[0],ast.Name)and assign.targets[0].id=='block','streamed block assignment retains old local during RHS allocation')
need(isinstance(assign.value,ast.Call)and isinstance(assign.value.func,ast.Attribute)and assign.value.func.attr=='read','new os.read bytes allocated before block assignment')
need('min(1048576,remaining)'in ast.get_source_segment(capture,assign),'each streamed read at most 1MiB')
need('if retain:chunks.append(block)'in capture and "b''.join(chunks)if retain else None"in capture,'first retained pass chunks/join and second nonretained branch')
need('for p in created_logs:files[p.name]=ref(p,digest(p.read_bytes()))'in capture,'full journal read-back at final hashing is additional raw allocation')
need("history_raw=encode(result['history']);result_raw=encode(result)"in capture,'separate generated history and result raw outputs')
need('return (json.dumps(value,sort_keys=True,indent=2,allow_nan=False)'in capture and 'separators=(\',\', \':\')'in capture,'pretty/compact serialization retains text and encoded output transitions')
need("exec(compile(source,str(MATERIALIZER),'exec'"in capture,'materializer namespace and code objects allocated separately')
need('assert min(mem[\'MemAvailable\'],limit-used)>=11*2**30 and disk>=4*2**30'in issuer,'unchanged one-time 11GiB memory and 4GiB disk issue gate')
need("resource={'recorded_utc':"in issuer and "save(O/'resource-observation.json',resource)"in issuer,'issuer preserves actual resource observation')
need('memory.current'not in capture and 'MemAvailable'not in capture,'capture itself does not implement repeated RSS/headroom monitoring')
raw(Path(__file__),hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
review={'schema':'promotion_v13_initial_capture_independent_source_facts_v1','reviewer':'/root/capture_phase_recovery/phase_peer','source_only':True,'source_fact_checks_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'check_count':len(checks),'checks':checks,'initial_physical_bytes_including_H':P,'initial_provider_P_I_W_D_charge':charged,'provider_margin_bytes':2**31-charged,'streaming_read_transition_raw_bound_bytes':2*2**20,'correction_to_prior_one_block_label':'Assignment RHS creates the next os.read bytes before previous local block is replaced. Up to two 1MiB blocks coexist; no code change or cap increase.','first_pass_source_upper_envelope_bytes_stat_only':obs['sorted_first_pass_raw_upper_envelope_bytes_stat_only'],'capture_initial_phase_separate_from_U_K_R':True,'later_final_admission_still_required':True,'provider_scope_not_total_python_heap':'P+I+W+D excludes separately charged capture/loader raw buffers, serializers, parsed graph/namespace/context references and Python runtime overhead. No GC release assumption.','issuer_resource_guard_scope':'One pre-request min(host_available,cgroup_available)>=11GiB and disk>=4GiB. Not a continuous RSS monitor or hard peak guarantee.','candidate_ledger_reviewed':False,'actual_source_payload_or_stat_observed':False,'provider_or_consumer_called':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
out=O/'source-facts.json'
with out.open('x')as f:json.dump(review,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'source_facts':{'path':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest()},'check_count':len(checks),'streaming_transition_bytes':2*2**20,'initial_provider_charge':charged,'full_port_complete':False},sort_keys=True))
