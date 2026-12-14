"""Source-only capture-stage allocation ledger; never load a runtime consumer."""
import ast,datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=E/'persistent-string-promotion-boundary-selection-v10-draft';O=Path(__file__).parent
FIXED={
 'capture':(E/'persistent-string-promotion-boundary-preparation-source-v9/prepare.py','925277ef910d02dfdeb7f1d8ebb01ad23ad807d52c6aea8c870a91a926e8bbd8'),
 'issuer':(E/'persistent-string-promotion-boundary-preparation-root-launch-v10/issue-request.py','90a6a3fcc5ab86762928af4f8944381f5f4782e12da831bf7ac52c78f5a13396'),
 'issuer_root':(C/'persistent-string-promotion-v13-capture-issuer-root-source-review-v1.json','c4d8e53d08e8cee9020235ae26a93174d120255931d9e1000465e4d7fafd7b25'),
 'capture_root':(C/'persistent-string-promotion-boundary-preparation-root-source-review-v9.json','5d7683c660f93f8f42856ea53bc4082c1e47d9e521030b118529e2e750ff9d8b'),
 'mat':(E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py','5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71'),
 'mat_root':(C/'persistent-string-promotion-boundary-builder-root-source-review-v8.json','aba1a9306377b4ca93ca66ad98700e3af75688d872bf1d4377a90688fd625188'),
 'provider':(E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/provider.draft09.py','b55630fa703309092b4cbbbf21e90287d89aca7ac570bfb652ac7fe0e5095ce3'),
 'policy':(E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json','de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43'),
 'summary':(E/'persistent-string-promotion-historical-representation-summary-source-v1/summary_contract.py','016d30d8b3769ffb3e23ef0d97faa4b4f91880ac1a1aa70bbd5a6944fae68277'),
 'binding':(D/'boundary-bindings.draft.json','7c89eb72c6d14d871fa3756b2d83594adf2ba1f0fa33ee58b042acfafe47721f'),
 'role_contract':(D/'role-static-contract-v1/contract-v2.json','f337ea7bede08bcaa53c15ec032db92eec0334870c32424a19554b4cac72a83e'),
 'prior_ledger':(E/'persistent-string-promotion-v13-selection-phase-admission-source-v1/phase-ledger.json','ec4be3f3abd8acc21472d05a907417904bfdb506b99226101cca87bc0a2772e7'),
 'census':(D/'source-resolution-observation-v1/stat-census.json','b9183dfb4e33e6e648e257fb4f9961b568f9a8441ec32c57b1abd32eb8d02a63'),
 'serializer':(E/'persistent-string-promotion-v13-advisory-identity-width-observation-v1/serializer-lengths.json','3b031fd6a178fdd0eb0dbf556d898bab2ebd0f2f0db9b7ba506fa9c16419dc8f'),
 'projection':(E/'persistent-string-promotion-v13-history-preparation-size-source-v1/final-review.json','b321c48077c5b8e64149e2be1d7efb26161c75831123648c02568a0cfd50d20f'),
 'request_template':(E/'persistent-string-promotion-boundary-preparation-source-v9/root-request-template.json','3afd315c77c0401671d6c3172b626b63df987f4ddb909f9394009d3f43f19bb4'),
 'command_template':(E/'persistent-string-promotion-boundary-preparation-source-v9/command-template.json','be371b1bd1d8ddefedbb1b445fa3e5edcaaa81e64939674925f93f3ed9ee99bc'),
 'prior_raw_review':(E/'persistent-string-promotion-v13-selection-phase-admission-source-v1/raw-lifetimes-v1/review.json','7529eedead3b2d9b3aeb1f28fb927d10841314d8af9f00f83e0254e63bd08666'),
}
checked={};raws={};checks=[]
def need(v,label):
 assert v,label
 checks.append(label)
def read(p,h=None):
 p=Path(p);need(p.is_relative_to(C)and p.is_file()and not p.is_symlink(),'ordinary source metadata '+str(p))
 b=p.read_bytes();need(len(b)<=16*2**20,'bounded source metadata '+str(p));s=hashlib.sha256(b).hexdigest();need(h is None or s==h,'source metadata SHA '+str(p));checked[str(p)]=s;return b
def save(name,value):
 p=O/name;b=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
need(sys.flags.isolated and sys.dont_write_bytecode,'isolated bytecode-free analysis')
for k,(p,h)in FIXED.items():raws[k]=read(p,h)
docs={k:json.loads(v)for k,v in raws.items()if FIXED[k][0].suffix=='.json'}
capture=raws['capture'].decode();issuer=raws['issuer'].decode();mat=raws['mat'].decode();provider=raws['provider'].decode()
trees={k:ast.parse(raws[k],filename=str(FIXED[k][0]))for k in ['capture','issuer','mat','provider','summary']}
def segment(key,name):
 n=next(n for n in trees[key].body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name==name)
 return ast.get_source_segment(raws[key].decode(),n)
full=segment('capture','full_prepare');main=segment('capture','main');reader=segment('capture','read_leaf');prepare=segment('mat','prepare')
need("complete=={**original,history_ref['path']:history_ref['sha256']}"in full,'capture exact SC plus H map')
need("result,history_raw,result_raw=full_prepare(materializer_source,binding,buffers)"in main,'capture invokes prepare only after first pass')
need("module['prepare'](binding,buffers)"in full and "materialize"not in full.replace('materializer',''),'capture invokes exact preparation, no materialization')
need(prepare.index('history_ref=memory.add_history(history)')<prepare.index("representation_provider=h['new_representation_provider'](inputs)"),'H inserted before provider construction')
need("begin_phase('materializer.prepare')"in prepare and "materializer.validate"not in prepare,'initial provider phase is prepare only')
contract=docs['role_contract'];need(contract['phase_equations']['captured_preparation']=='S_C disjoint-union H','fixed role equation SC plus H')
need('K and R' in contract['later_required_controls']['capsule_U'],'K R reserved at later U issuance')
need('exact initial S_C declaration/census and final binding'in contract['later_required_controls']['capture_source'],'capture source prerequisite exact SC declaration and binding')
need('full later U/K/R source/control closure and exact sizes'in docs['prior_ledger']['required_before_concrete_admission'],'prior broad admission wording retained')
need("min(mem['MemAvailable'],limit-used)>=11*2**30 and disk>=4*2**30"in issuer,'unchanged synchronous issuer headroom and disk checks')
need(issuer.count("Path('/proc/meminfo').read_text()") == 1,'one issuer admission memory observation')
need('memory.current'not in capture and 'memory_sample'not in capture,'capture has no continuous resource sampler')
need("block=os.read(fd,min(1048576,remaining))"in reader and 'chunks.append(block)'in reader and "b''.join(chunks)if retain else None"in reader,'chunk join and streaming source structure')
need("history_raw=encode(result['history']);result_raw=encode(result)"in full,'history and preparation independently encoded')
need("files[p.name]=ref(p,digest(p.read_bytes()))"in main,'terminal hashes read one complete journal at a time')
need('self.pins=dict(pins);self.buffers=dict(buffers)'in segment('mat','Memory'),'Memory duplicates dictionaries, not immutable payload bytes')
need("self._physical_bytes+self._index+self._work_limit+derived<=2**31"in provider,'unchanged provider sum enforced')
need("source=bound(p,h);sys.argv=[p,*sys.argv[3:]]"in docs['command_template']['argv'][4],'bootstrap source bytes remain bound across exec')
census=docs['census'];binding=docs['binding'];rows=census['rows'];need(set(rows)==set(binding['input_refs']),'stat census and binding domains identical')
need(all(v['declared_sha256']==binding['input_refs'][p]for p,v in rows.items()),'stat census and binding hashes identical')
prefix=0;peak=0
for p,v in sorted(rows.items()):
 n=v['size'];assert type(n)is int and 0<=n<=256*2**20;peak=max(peak,prefix+2*n);prefix+=n
need(prefix==census['physical_bytes']==1879111469 and len(rows)==15714,'exact advisory SC census')
need(peak==census['sorted_first_pass_chunks_plus_join_raw_upper_envelope_bytes']==1879878851,'exact sorted first-pass raw envelope')
projection=docs['projection'];H=projection['history_prediction_bytes'];Q=projection['conditional_preparation_result_bytes_lower']
need(H==142293 and Q==projection['conditional_preparation_result_bytes_upper']==3243304,'reviewed H and successful result source projections')
I=16*2**20;W=48*2**20;Dwhole=132759064;Pbytes=prefix+H;total=Pbytes+I+W+Dwhole
need(total==2079121690 and 2**31-total==68361958,'SC plus H provider arithmetic')
need(15714+1<=16384 and H<=256*2**20 and Pbytes<=2**31,'unchanged physical count and byte caps conditional H')
# Root issuer only fills the two NULLs. UTC isoformat has at most 32 ASCII chars.
template=docs['request_template'];need(template['issued_utc']is None and template['runner_root_source_review']['sha256']is None,'exact two future request NULLs')
request_max=len(raws['request_template'])+(64+2-4)+(32+2-4)
need(request_max==1510,'source-projected maximum canonical issuer request bytes')
Cref=contract['limits']['prepared_context_construction_peak_bytes'];need(Cref==1179744,'reviewed prepared context reference construction peak at count cap')
B=len(raws['capture'])+len(raws['binding'])+len(raws['mat'])+request_max
need(B==3209725,'loader plus persistent main raw buffers including projected request')
serial=docs['serializer'];J=serial['each_compact_jsonl_bytes'];inventory=serial['compact_inventory_bytes'];pinmap=serial['compact_pinmap_bytes']
need(J==16328537 and inventory==16003938 and pinmap==2883764,'observed-width successful metadata shapes')
need(docs['prior_raw_review']['maximum_single_coverage_raw_temporary_bytes']==274802,'summary coverage maximum source projection retained')
read(Path(__file__))
ledger={
 'schema':'promotion_v13_initial_capture_phase_source_ledger_v1','source_author':'/root/capture_phase_recovery','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'checked_files':dict(sorted(checked.items())),'check_count':len(checks),'checks':checks,
 'source_phase_review_passed':True,'blocking_findings':[],
 'phase_separation':{'initial_capture':'S_C disjoint-union generated H; no K/R or final U prerequisite in concrete capture/prepare predicates.','later_boundary_and_writer':'U, K and R remain mandatory later closure/cap/admission obligations; no compiler gate or final admission follows this ledger.','prior_ledger_addendum':'The frozen required_before_concrete_admission list mixed project-wide final admission with initial capture. Its full later U/K/R item remains required for final boundary/writer admission; the literal role contract and concrete initial capture use SC+H only. No frozen file changed.'},
 'provider_accounting':{'SC_bytes_advisory':prefix,'SC_files':len(rows),'H_successful_shape_bytes':H,'prepared_files':len(rows)+1,'P_SC_plus_H_bytes':Pbytes,'I_reserved_bytes':I,'W_reserved_bytes':W,'D_max_failed_whole_bytes':Dwhole,'sum_bytes':total,'unchanged_limit':2**31,'remaining_bytes':2**31-total,'count_limit':16384,'leaf_limit':256*2**20,'failure_poison_keeps_D_and_reservations_charged':True},
 'persistent_external_raw':{'loader_capture_source':len(raws['capture']),'main_binding_raw':len(raws['binding']),'main_materializer_source':len(raws['mat']),'main_request_raw_source_max':request_max,'sum_B_source_max':B,'prepared_context_reference_construction_peak':Cref,'H_duplicate_history_raw':H,'successful_result_raw':Q,'capture_root_decode_input':len(raws['capture_root']),'MAT_root_decode_input':len(raws['mat_root']),'root_decode_raw_scope':'Metadata helper returns bytes for decode; raw reviews have no named persistent main binding. Decoded objects persist and are charged separately. Source/metadata read chunk+join transitions are separate from full SC capture.'},
 'phase_payload_and_reservation_formulas':[
 {'phase':'preflight inventory serialization before physical capture','formula':'B + 3*inventory JSON length; parsed inventory and serializer object overhead separate','conditional_value':B+3*inventory},
 {'phase':'retained physical first pass plus row journal serialization','formula':'max sorted(prefix_i+2*size_i) + B + 3*J (conservative single-row JSON-length bound J is entire successful journal length)','conditional_value':peak+B+3*J,'chunks_plus_join_only_envelope':peak,'single_row_encoding_bound_bytes':J,'conditional_row_payload_allowance':3*J},
 {'phase':'prepare and result serialization','formula':'P+I+W+D + B + Cref + duplicate H + 3*result JSON length','conditional_value':total+B+Cref+H+3*Q},
 {'phase':'streaming second pass plus row journal serialization','formula':'P+I+W+D + B + Cref + duplicate H + result bytes + 2*1MiB read transition + 3*J conservative row payload allowance','conditional_value':total+B+Cref+H+Q+2*2**20+3*J,'single_row_encoding_bound_bytes':J},
 {'phase':'terminal journal hashing','formula':'P+I+W+D + B + Cref + duplicate H + result bytes + one full journal raw','conditional_value':total+B+Cref+H+Q+J},
 {'phase':'terminal compact checked map serialization','formula':'P+I+W+D + B + Cref + duplicate H + result bytes + 3*pinmap JSON length','conditional_value':total+B+Cref+H+Q+3*pinmap}
 ],
 'formula_scope':'Conservative payload/reservation accounting only, not a whole-process peak or heap bound. Three JSON-length units separately allow encoded output plus old/new text or chunks/join payload; Python containers, Unicode headers, allocation rounding and parsed objects remain separate. Inventory and journal lengths are conditional on previously observed decimal widths; a fresh capture must observe its actual sizes.',
 'row_journal_encoding_addendum':'Both passes serialize each observed row while physical retained buffers remain live. A successful single-row length is at most the full successful journal length J under the recorded-width assumption. The stage equations conservatively charge3*J for text/chunks/join/newline/encoded payload, separately from row dictionaries and serializer object overhead. This is deliberately loose and does not bound failure reports or future widths.',
 'stream_transition_addendum':'In read_leaf the previous block can remain live while os.read RHS allocates the next block. Second-pass streaming raw transition is <=2MiB, correcting the old one-block prose additively. Retained first-pass chunks+join envelope already counts its block alias.',
 'additional_success_and_failure_metadata_allocations':['MAT seal_prepared_context hashes separate encode(binding) and encode(result) serializations before capture encodes history/result. Since result bytes3243304 exceed binding3124899, the3*result payload allowance also covers either sequential serialization; Cref1179744 separately charges reviewed prepared-context construction/reference bound.','source-arguments.json encodes bootstrap observation and argv before capture; metadata-capture.json encodes six metadata read observations with repeated ancestor identities after both passes (or on failure); outcome.json and printed outcome serialize counts, timestamps, file descriptors and optional errors/tracebacks. Their parsed values and text/encoded temporaries remain separate external metadata allocations; this ledger assigns no numeric wholeheap/failure-output bound to them.','Failure tracebacks may retain provider frames and poisoned reservations. Arbitrary failure traceback/result lengths are not bounded by successful J/H/result forecasts; root must preserve actual failures without treating source estimates as success.'],
 'heap_and_namespace_obligations':['Preflight inventory contains per-path repeated ancestor dictionaries; its actual width-dependent JSON length is not its Python heap size.','Binding, both root reviews, parsed materializer metadata and JSON decoder strings/dicts remain separately allocated.','Memory and snapshot maps, complete_input_refs, sealed prepared tuple, size maps and source namespaces keep references; immutable physical bytes alias across these maps.','Summary source and policy alias physical buffers, but policy is decoded again and summary validation creates fresh namespaces, sets, witnesses, canonical coverage bytes (maximum274802) and metadata.','Failure tracebacks, permanently poisoned provider owner and namespace cycles may retain objects. No GC release or zero poison cost is assumed.','JSON encode/newline/bytes and whole-journal hashing temporaries are not new physical provider leaves in this initial phase. Later U must count every stored required artifact separately.'],
 'resource_enforcement':{'issuer_before_request_min_effective_headroom_bytes':11*2**30,'issuer_before_request_min_disk_bytes':4*2**30,'definition':'min(host MemAvailable,cgroup memory.max-memory.current), exact existing issuer expression','observation_scope':'One synchronous pre-request observation, not continuous RSS sampling or a hard peak guarantee.','capture_has_continuous_RSS_or_time_watchdog':False,'ordinary_proof_sampled_guards_unchanged':True},
 'root_remaining_preconditions':['Actual quiescence of source writers and serial root dispatch.','Fresh exact issuer resource observation and root request chronology.','Actual runner preflight verifies current leaf sizes, count, total and identities before full retained capture.','Both full hash/identity passes, complete actual tool collection and independent actual acceptance remain necessary; source facts cannot substitute.'],
 'initial_stage_root_admission_decision_issued':False,'actual_current_payload_hashes_or_identities_accepted':False,'all_later_U_K_R_counted':False,'hard_python_heap_or_RSS_bound_proved':False,'actual_request_or_capture_performed':False,'provider_prepare_or_runtime_consumer_called':False,'execution_authorization':False,'final_phase_budget_admitted':False,'proof_acceptance':False,'full_port_complete':False}
result=save('ledger-v4.json',ledger)
print(json.dumps({'ledger':result,'check_count':len(checks),'metadata_files':len(checked),'provider_sum_bytes':total,'provider_margin_bytes':2**31-total,'first_pass_chunks_join_plus_bootstrap_only':peak+B,'first_pass_with_conservative_row_payload':peak+B+3*J,'runtime_admission':False,'full_port_complete':False},sort_keys=True))
