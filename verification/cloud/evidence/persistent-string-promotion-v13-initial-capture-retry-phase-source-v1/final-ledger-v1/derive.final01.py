"""Fixed source-only retry ledger derivation with concrete issuer clearance."""
import ast,copy,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=Path(__file__).parent;PACK=O.parent
FIXED={
 'old_ledger':(E/'persistent-string-promotion-v13-initial-capture-phase-source-v1/ledger-v4.json','717c0678f90d4fed68a96f90e01dc1f439de283b608761c489968e5f36d9a4b7'),
 'width':(PACK/'width-metadata-v1/partial-ledger-v1.json','361efc696b63026af99812154a9e3c204e07a6b2cf03862cfd65e4033e90e4dd'),
 'width_peer':(PACK/'independent-v3/observed-width-review-v1.json','2e2e93efb54b1f0c95952ee1704363bcc3b737d0e77774758d863512a70fb4f5'),
 'forecast':(PACK/'binding-forecast-v1/forecast-v2.json','ec4a0cd39e92b84e9e02cc731f34791b9a67c9e895e0939b86f6fae8993d7465'),
 'forecast_peer':(PACK/'independent-v4/Q-delta-review-v2.json','c409072eb31c34ab9f450198a14886bd263166c12e02efa2c2e63a354c301323'),
 'binding':(E/'persistent-string-promotion-boundary-selection-v11-draft/boundary-bindings.draft.json','77419c40ae666bcf0864a5d138fe36d1bae08aa4ea6b9ba9f1bb8b0e89796011'),
 'role':(E/'persistent-string-promotion-boundary-selection-v11-draft/role-static-contract-v1/contract-v1.json','26835a71806d796e19f684fa26e642ab660fa74d0637ace97c3f94f141801fa2'),
 'old_capture':(E/'persistent-string-promotion-boundary-preparation-source-v9/prepare.py','925277ef910d02dfdeb7f1d8ebb01ad23ad807d52c6aea8c870a91a926e8bbd8'),
 'capture':(E/'persistent-string-promotion-boundary-preparation-source-v10/prepare.py','78f0b3b4eb7cdfa012a45ffc15b0eb14be448e389ceaaf38d9f003f648748214'),
 'capture_root':(C/'persistent-string-promotion-boundary-preparation-root-source-review-v10.json','be96850c3850a5c91b6bf8fa8e3a14902fa175f8cd78e0134679fde1de6ef5df'),
 'old_command':(E/'persistent-string-promotion-boundary-preparation-source-v9/command-template.json','be371b1bd1d8ddefedbb1b445fa3e5edcaaa81e64939674925f93f3ed9ee99bc'),
 'command':(E/'persistent-string-promotion-boundary-preparation-source-v10/command-template.json','a986dbb34a780944f893e7cd458b2d12fd0b92c0875e7015c483ff26f8e76a8a'),
 'request_template':(E/'persistent-string-promotion-boundary-preparation-source-v10/root-request-template.json','c8e96474918e53bf05d991bf971c0e44b2e8a166bb03094cbc30245ef2d89ea1'),
 'old_issuer':(E/'persistent-string-promotion-boundary-preparation-root-launch-v10/issue-request.py','90a6a3fcc5ab86762928af4f8944381f5f4782e12da831bf7ac52c78f5a13396'),
 'issuer':(E/'persistent-string-promotion-boundary-preparation-root-launch-v11/issue-request.py','5cac0fe823ab1345f7a27df315d1d77719a7ab2b76edba64ae4de7a5d92eb93b'),
 'issuer_root':(C/'persistent-string-promotion-v13-capture-issuer-root-source-review-v2.json','20d0a340f66204ccc07921821db78696e672ec73d8cd82e69fa1a46e79bc4a0b'),
 'mat':(E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py','5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71'),
 'mat_root':(C/'persistent-string-promotion-boundary-builder-root-source-review-v8.json','aba1a9306377b4ca93ca66ad98700e3af75688d872bf1d4377a90688fd625188'),
 'provider':(E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/provider.draft09.py','b55630fa703309092b4cbbbf21e90287d89aca7ac570bfb652ac7fe0e5095ce3'),
 'policy':(E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json','de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43')}
assert all(p is not None and h is not None for p,h in FIXED.values()),'HELD: concrete issuer clearance is not bound'
raws={};docs={};checked={};checks=[]
def need(v,label):assert v,label;checks.append(label)
def ref(k):p,h=FIXED[k];return {'path':str(p),'sha256':h}
def encode(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
for k,(p,h)in FIXED.items():
 b=p.read_bytes();need(p.is_relative_to(C)and len(b)<=16*2**20 and hashlib.sha256(b).hexdigest()==h,'bounded fixed source/metadata '+k);raws[k]=b;checked[str(p)]=h
 if p.suffix=='.json':docs[k]=json.loads(b)
old=docs['old_ledger'];width=docs['width'];forecast=docs['forecast'];role=docs['role']
need(width['advisory_actual_metadata_review_passed']is True and docs['width_peer']['metadata_review_passed']is True,'actual advisory width metadata and independent serializer review')
need(forecast['source_forecast_review_passed']is True and docs['forecast_peer']['source_delta_review_passed']is True,'corrected H/Q source forecast and independent review')
need(all(docs[k]['blocking_findings']==[]for k in ['width','width_peer','forecast','forecast_peer']),'source arithmetic reviews have no blockers')
# Normalize only the nine explicit module assignments; the entire remaining AST,
# including imports, dispatch, every function/class and unnamed node must agree.
ta,tb=ast.parse(raws['old_capture']),ast.parse(raws['capture']);allowed={'SELF','ATTEMPT','REQUEST','RUNNER_REVIEW','BINDING','BINDING_SHA','EXPECTED_FILES','EXPECTED_BYTES','COMPACT_METADATA_ARGUMENTS'}
def named(tree):return {t.id:n for n in tree.body if isinstance(n,ast.Assign)for t in n.targets if isinstance(t,ast.Name)}
aa,bb=named(ta),named(tb);changed={k for k in aa.keys()&bb.keys()if ast.dump(aa[k],include_attributes=False)!=ast.dump(bb[k],include_attributes=False)}
need(aa.keys()==bb.keys()and changed==allowed,'exact nine capture module bindings changed')
normalized=copy.deepcopy(tb)
for i,n in enumerate(normalized.body):
 if isinstance(n,ast.Assign):
  names=[t.id for t in n.targets if isinstance(t,ast.Name)]
  if any(k in allowed for k in names):need(len(names)==1,'one changed capture assignment target');normalized.body[i]=copy.deepcopy(aa[names[0]])
need(ast.dump(normalized,include_attributes=False)==ast.dump(ta,include_attributes=False),'all other capture AST and allocation lifetimes unchanged')
transformed=raws['old_issuer'].decode()
issuer_changes=[('persistent-string-promotion-boundary-preparation-source-v9','persistent-string-promotion-boundary-preparation-source-v10'),('persistent-string-promotion-boundary-preparation-root-launch-v10','persistent-string-promotion-boundary-preparation-root-launch-v11'),('persistent-string-promotion-boundary-preparation-root-source-review-v9.json','persistent-string-promotion-boundary-preparation-root-source-review-v10.json'),('persistent-string-promotion-boundary-preparation-root-disposition-v10.json','persistent-string-promotion-boundary-preparation-root-disposition-v11.json'),('persistent-string-promotion-boundary-preparation-v10','persistent-string-promotion-boundary-preparation-v11')]
for a,b in issuer_changes:need(transformed.count(a)==1,'single explicit issuer path substitution');transformed=transformed.replace(a,b)
need(transformed.encode()==raws['issuer'],'all other issuer bytes unchanged from reviewed actual issuer')
issuer=raws['issuer'].decode();capture=raws['capture'].decode()
need("min(mem['MemAvailable'],limit-used)>=11*2**30 and disk>=4*2**30"in issuer and issuer.count("Path('/proc/meminfo').read_text()")==1,'unchanged one-time 11GiB memory and4GiB disk issuer gates')
need('memory.current'not in capture and 'memory_sample'not in capture,'capture has no continuous resource sampler')
need(docs['command']['argv'][4]==docs['old_command']['argv'][4]and "source=bound(p,h);sys.argv=[p,*sys.argv[3:]]"in docs['command']['argv'][4],'unchanged loader retains exact capture source bytes')
for k in ['capture_root','issuer_root','mat_root']:
 d=docs[k];need(d['issuer']=='root'and d['source_review_passed']is True and d['blocking_findings']==[]and d['proof_acceptance']is False and d['full_port_complete']is False,'concrete source clearance '+k)
need(docs['capture_root']['source']==ref('capture')and docs['capture_root']['expected_input_count']==15721 and docs['capture_root']['expected_input_bytes']==1879160269,'capture clearance exact source/census')
need(docs['issuer_root']['source']==ref('issuer')and docs['issuer_root']['capture_root_source_review']==ref('capture_root'),'issuer clearance exact placed source and capture review')
need(docs['issuer_root']['future_dispatch_required_root_source_review_sha256']==ref('capture_root')['sha256'],'issuer future CLI requires concrete capture clearance SHA')
template=docs['request_template'];need(template['issued_utc']is None and template['runner_root_source_review']=={'path':str(FIXED['capture_root'][0]),'sha256':None},'exact two future request NULL slots')
def nulls(v):return (1 if v is None else sum(nulls(x)for x in v.values())if type(v)is dict else sum(nulls(x)for x in v)if type(v)is list else 0)
need(nulls(template)==2 and encode(template)==raws['request_template'],'only two substitutions in canonical request template')
request_max=len(raws['request_template'])+(66-4)+(34-4)
need(request_max==1512 and len(raws['capture'])==21068 and len(raws['binding'])==3126408 and len(raws['mat'])==62250,'concrete request and persistent raw widths')
B=len(raws['capture'])+len(raws['binding'])+len(raws['mat'])+request_max;need(B==3211238,'exact external raw B source bound')
N=width['N'];SC=width['P_SC_advisory_bytes'];Sraw=width['sorted_first_pass_raw_upper_envelope_bytes'];V=width['conditional_inventory_bytes'];J=width['conditional_each_successful_journal_bytes'];M=width['compact_pinmap_bytes'];H=forecast['planned_history_encoding']['bytes'];Q=forecast['conditional_new_Q_bytes'];Benc=forecast['new_canonical_binding_encoded_bytes'];limits=role['limits'];I=limits['provider_index_bytes'];W=limits['provider_work_bytes'];D=limits['provider_failed_whole_bytes'];Cref=limits['prepared_context_construction_peak_bytes'];T=SC+H+I+W+D
need(role['phase_equations']['captured_preparation']=='S_C disjoint-union H'and T==2079170490 and T<=2**31 and N+1<=16384 and H<=256*2**20,'unchanged initial SC plus H provider caps')
need(Cref==1179744 and I==16777216 and W==50331648 and D==132759064,'fixed reservations and cap-based context reference allowance unchanged')
need(Q>=Benc and Q==3244813 and H==142293,'corrected conditional H/Q and binding serialization coverage')
values=[B+3*V,Sraw+B+3*J,T+B+Cref+H+3*max(Q,Benc),T+B+Cref+H+Q+2*2**20+3*J,T+B+Cref+H+Q+J,T+B+Cref+H+Q+3*M]
need(values==[51249740,1932151074,2093438204,2138057915,2103285973,2095604271],'all six recomputed conditional payload/reservation totals')
formulas=copy.deepcopy(old['phase_payload_and_reservation_formulas'])
for row,value in zip(formulas,values):row['conditional_value']=value
formulas[1].update(chunks_plus_join_only_envelope=Sraw,single_row_encoding_bound_bytes=J,conditional_row_payload_allowance=3*J)
formulas[2]['formula']='P+I+W+D + B + Cref + duplicate H + 3*max(result JSON length, MAT encoded binding length)'
formulas[3]['single_row_encoding_bound_bytes']=J
checked[str(Path(__file__))]=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
report={'schema':'promotion_v13_retry_initial_capture_phase_source_ledger_v1','source_author':'/root/capture_phase_recovery','historical_selected_ledger':ref('old_ledger'),'checked_files':dict(sorted(checked.items())),'check_count':len(checks),'checks':checks,'source_phase_review_passed':True,'blocking_findings':[],
 'actual_advisory_width_review':ref('width'),'independent_width_review':ref('width_peer'),'selected_conditional_H_Q_forecast':ref('forecast'),'independent_H_Q_review':ref('forecast_peer'),'concrete_capture_source_review':ref('capture_root'),'concrete_issuer_source_review':ref('issuer_root'),
 'phase_separation':old['phase_separation'],'provider_accounting':{'SC_files':N,'SC_bytes_advisory':SC,'H_source_forecast_bytes':H,'H_source_forecast_sha256':forecast['planned_history_encoding']['sha256'],'conditional_prepared_files':N+1,'conditional_P_SC_plus_H_bytes':SC+H,'I_reserved_bytes':I,'W_reserved_bytes':W,'D_max_failed_whole_bytes':D,'conditional_sum_bytes':T,'unchanged_limit':2**31,'conditional_remaining_bytes':2**31-T,'count_limit':16384,'leaf_limit':256*2**20,'failure_poison_keeps_D_and_reservations_charged':True},
 'persistent_external_raw':{'loader_capture_source':len(raws['capture']),'main_binding_raw':len(raws['binding']),'main_materializer_source':len(raws['mat']),'main_request_raw_source_max':request_max,'sum_B_source_max':B,'prepared_context_reference_construction_peak':Cref,'H_duplicate_history_raw_forecast':H,'successful_result_raw_forecast':Q,'MAT_binding_encoded_bytes':Benc,'capture_root_decode_input':len(raws['capture_root']),'MAT_root_decode_input':len(raws['mat_root']),'root_decode_raw_scope':old['persistent_external_raw']['root_decode_raw_scope']},
 'phase_payload_and_reservation_formulas':formulas,'formula_scope':old['formula_scope'],'row_journal_encoding_addendum':old['row_journal_encoding_addendum'],'stream_transition_addendum':old['stream_transition_addendum'],'heap_and_namespace_obligations':old['heap_and_namespace_obligations'],
 'additional_success_and_failure_metadata_allocations':[f'MAT sequentially serializes binding and result; forecast result {Q} bytes exceeds encoded binding {Benc} bytes, so 3*max(Q,Benc) covers either sequential payload allowance. Cref remains separate.',*old['additional_success_and_failure_metadata_allocations'][1:]],
 'resource_enforcement':old['resource_enforcement'],'root_remaining_preconditions':old['root_remaining_preconditions'],'source_conservation':{'capture_changed_module_bindings':sorted(changed),'all_other_capture_AST_unchanged':True,'issuer_exact_path_substitutions':len(issuer_changes),'all_other_issuer_bytes_unchanged':True,'loader_source_retention_unchanged':True},
 'source_forecast_limits':'H/Q are literal/source-contract forecasts, not actual prepared artifacts. Serializer lengths use actual advisory widths and remain conditional for the future capture. Payload/reservation arithmetic excludes the explicitly retained parsed heap/namespace/metadata/error obligations and proves no whole-process RSS limit.',
 'initial_stage_root_admission_decision_issued':False,'actual_current_payload_hashes_or_identities_accepted':False,'all_later_U_K_R_counted':False,'hard_python_heap_or_RSS_bound_proved':False,'actual_request_or_capture_performed':False,'provider_prepare_or_runtime_consumer_called':False,'new_resource_absence_or_payload_stat_performed':False,'execution_authorization':False,'final_phase_budget_admitted':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'ledger-v1.json';b=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
with p.open('xb')as f:f.write(b)
print(json.dumps({'ledger':{'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)},'checks':len(checks),'B':B,'provider_sum_forecast':T,'provider_margin_forecast':2**31-T,'conditional_stage_totals':values,'initial_stage_admission':False,'full_port_complete':False},sort_keys=True))
