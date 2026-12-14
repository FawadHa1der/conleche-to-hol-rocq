"""Authenticate fixed advisory width metadata; no stat or runtime consumer calls."""
import ast,datetime,hashlib,json
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=Path(__file__).parent;D=E/'persistent-string-promotion-boundary-selection-v11-draft/source-resolution-observation-v1';W=E/'persistent-string-promotion-v13-advisory-identity-width-observation-v2';S=E/'persistent-string-promotion-v13-advisory-identity-width-source-v2'
refs={
 'declaration':(D/'declaration.json','3b38cf56142243822c0c69c8bcf7fc1a60e842eaa32f983c32b208f4d22e8447'),
 'census':(D/'stat-census.json','125afcfd300e09973509d08ecf3c61f88b36c85789912b6f1f18912269e4e60b'),
 'root_observation':(C/'persistent-string-promotion-v13-initial-selection-root-source-observation-v2.json','cd947d91156cddb0285a224c1f3aad158cce0080615550627464a5abd1b606ed'),
 'root_width_source_review':(C/'persistent-string-promotion-v13-advisory-identity-width-root-source-review-v2.json','c4b0849c9e4e364b1aef423a472b9de8467cadc67301d397c7c20545ec2cdde4'),
 'source':(S/'observe.py','a34b7094b4f75c13370aedb8de3657ae963597351a4b504888b8e6c33bdf544d'),
 'provenance':(W/'provenance.json','ba51280bdca8cbba868cdb0088f5f6313a3653df21a996e7036afbd47797e87d'),
 'widths':(W/'identity-widths.json','e6e90bdb2872738793ad1fd0d22190e1f13b57b83f7e2166a8660c01e765f40b'),
 'serializer':(W/'serializer-lengths.json','1de274b3965b6f62c4ce3b246931070af5632fc486242e70fbcb34a02a4fe58f'),
 'actual_tool':(W/'tool-return.json','c611a40310fc84baabf05edd703669cbebe4a7a74e42006030471658d2e76cea'),
 'role_contract':(E/'persistent-string-promotion-boundary-selection-v11-draft/role-static-contract-v1/contract-v1.json','26835a71806d796e19f684fa26e642ab660fa74d0637ace97c3f94f141801fa2')}
checked={};raws={};docs={};checks=[]
def check(v,s):assert v,s;checks.append(s)
def read(p,h):
 p=Path(p);check(p.is_relative_to(C),'fixed source/metadata domain');b=p.read_bytes();check(len(b)<=16*2**20 and hashlib.sha256(b).hexdigest()==h,'bounded exact metadata/source hash');checked[str(p)]=h;return b
def ref(k):p,h=refs[k];return {'path':str(p),'sha256':h}
def encode(v):return (json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
def utc(v):
 d=datetime.datetime.fromisoformat(v);check(d.utcoffset()==datetime.timedelta(0),'UTC timestamp');return d
for k,(p,h)in refs.items():
 raws[k]=read(p,h)
 if p.suffix=='.json':docs[k]=json.loads(raws[k])
source_tree=ast.parse(raws['source']);check(any(isinstance(n,ast.FunctionDef)and n.name=='main'for n in source_tree.body),'source parsed without loading')
root=docs['root_width_source_review'];check(root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[],'root source clearance status')
check({k:root['source'][k]for k in ['path','sha256']}==ref('source')and root['source']['bytes']==len(raws['source']),'root exact source descriptor')
for p,h in root['checked_files'].items():read(p,h)
check(root['checked_files'].get(str(refs['source'][0]))==refs['source'][1],'root source map pins concrete observer')
decl,census,ro,prov,widths,ser,tool=[docs[k]for k in ['declaration','census','root_observation','provenance','widths','serializer','actual_tool']]
for record in [root,decl,census,ro,prov,widths,ser]:check(record['proof_acceptance']is False and record['full_port_complete']is False,'metadata confers no proof acceptance')
check(ro['source_observation_checked']is True and ro['declaration']==ref('declaration')and ro['stat_census']==ref('census'),'root initial observation joins')
for key,expected in [('source',ref('source')),('declaration',ref('declaration')),('prior_size_census',ref('census')),('root_source_observation',ref('root_observation'))]:check(prov[key]==expected,'provenance exact '+key)
check(prov['outputs']=={'identity-widths.json':ref('widths'),'serializer-lengths.json':ref('serializer')},'provenance exact output map')
check(utc(root['recorded_utc'])<=utc(prov['started_utc'])<=utc(prov['finished_utc']),'review before bounded advisory observation')
check(prov['actual_advisory_width_stat_completed']is True and prov['native_payload_contents_opened_or_hashed']is False and prov['widths_not_race_free_identity_protocol']is True,'advisory-only observation scope')
pins=decl['input_refs'];rows=census['rows'];paths=sorted(pins);parents=sorted({str(a)for p in paths for a in PurePosixPath(p).parents})
check(rows.keys()==pins.keys()and all(r['declared_sha256']==pins[p]for p,r in rows.items()),'exact declared census domain/hash joins')
N=len(paths);P=sum(r['size']for r in rows.values());peak=0;prefix=0
for p in paths:peak=max(peak,prefix+2*rows[p]['size']);prefix+=rows[p]['size']
check(N==decl['file_count']==census['file_count']==ro['input_count']==widths['leaf_count']==ser['file_count']==15721,'exact leaf count joins')
check(P==census['physical_bytes']==ro['physical_bytes_stat_only']==widths['physical_bytes_stat_only']==ser['physical_bytes_stat_only']==1879160269,'exact advisory size joins')
check(peak==census['sorted_first_pass_chunks_plus_join_raw_upper_envelope_bytes']==1879927651,'sorted retained payload envelope arithmetic')
check(len(parents)==widths['unique_ancestor_count']==1559 and widths['payload_stat_calls']==N+len(parents)==17280,'exact lexical parent and stated stat counts')
check(widths['sorted_leaf_paths_sha256']==hashlib.sha256(encode(paths)).hexdigest()and widths['sorted_unique_ancestor_paths_sha256']==hashlib.sha256(encode(parents)).hexdigest(),'width vector exact lexical orders')
leaf=['mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'];parent=['mode','dev','ino','nlink']
check(widths['leaf_identity_fields']==leaf and widths['parent_identity_fields']==parent,'exact identity field vectors')
for field,count,size in [('leaf_identity_decimal_widths',N,len(leaf)),('unique_ancestor_identity_decimal_widths',len(parents),len(parent))]:
 a=widths[field];check(type(a)is list and len(a)==count and all(type(v)is list and len(v)==size and all(type(w)is int and w>0 for w in v)for v in a),'finite complete positive width vectors '+field)
check(all(v[leaf.index('size')]==len(str(rows[p]['size']))for p,v in zip(paths,widths['leaf_identity_decimal_widths'])),'observed size widths match census')
check(widths['declaration']==ref('declaration')and widths['prior_size_census']==ref('census'),'width data input joins')
M=len(encode(pins));V=ser['compact_inventory_bytes'];J=ser['each_compact_jsonl_bytes'];five=V+2*J+2*M
check(M==ser['compact_pinmap_bytes']==2885231 and V==16012834 and J==16337395 and five==ser['five_capture_metadata_bytes_for_observed_widths']==54458086,'stated conditional widths and exact map/five-file arithmetic')
expected={'provenance':ref('provenance'),'leaf_count':N,'unique_ancestors':len(parents),'physical_bytes':P,'five_capture_metadata_bytes':five,'remaining_before_H_and_other_U_K_R':13997365,'phase_admitted':False,'full_port_complete':False}
command='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 -I -B '+str(refs['source'][0])+' '+refs['source'][1]
check(tool['tool']=='exec_command'and tool['arguments']=={'cmd':command,'workdir':str(R),'max_output_tokens':1600,'yield_time_ms':10000},'exact actual tool command and arguments')
result=tool['result'];check(result['chunk_id']=='7a74f5'and type(result['exit_code'])is int and result['exit_code']==0 and 'session_id'not in result,'actual immediate terminal exit-zero record')
check(result['output']==json.dumps(expected,sort_keys=True)+'\n','actual stdout exact source/provenance/count projection')
limits=docs['role_contract']['limits'];I=limits['provider_index_bytes'];Wreserve=limits['provider_work_bytes'];Dwhole=limits['provider_failed_whole_bytes'];Cref=limits['prepared_context_construction_peak_bytes'];T0=P+I+Wreserve+Dwhole
check(I==16777216 and Wreserve==50331648 and Dwhole==132759064 and Cref==1179744,'unchanged fixed reservations and cap-based reference allowance')
margin=limits['aggregate_bytes']-T0;check(margin==ser['provider_margin_before_history_and_later_controls']==census['necessary_provider_physical_margin_before_history_and_later_controls']==68455451,'necessary provider margin before unknown H')
check(margin-five==ser['provider_margin_after_only_five_capture_metadata_files_for_observed_widths']==13997365,'partial later-storage arithmetic is not final U fit')
common=T0+Cref
formulas=[{'phase':'preflight inventory serialization','known_bytes':3*V,'remaining_expression':'B'},
 {'phase':'retained first pass plus row serialization','known_bytes':peak+3*J,'remaining_expression':'B'},
 {'phase':'prepare and sequential result/binding serialization','known_bytes':common,'remaining_expression':'B+2*H+3*max(Q,Benc)'},
 {'phase':'streaming second pass plus row serialization','known_bytes':common+2*2**20+3*J,'remaining_expression':'B+2*H+Q'},
 {'phase':'terminal journal hashing','known_bytes':common+J,'remaining_expression':'B+2*H+Q'},
 {'phase':'terminal compact checked-map serialization','known_bytes':common+3*M,'remaining_expression':'B+2*H+Q'}]
report={'schema':'promotion_v13_retry_width_actual_metadata_and_partial_ledger_v1','checked_source_metadata':dict(sorted(checked.items())),'check_count':len(checks),'checks':checks,'advisory_actual_metadata_review_passed':True,'blocking_findings':[],'actual_tool_record':ref('actual_tool'),'advisory_width_provenance':ref('provenance'),'width_vector_ref':ref('widths'),'serializer_ref':ref('serializer'),'N':N,'P_SC_advisory_bytes':P,'sorted_first_pass_raw_upper_envelope_bytes':peak,'compact_pinmap_bytes':M,'conditional_inventory_bytes':V,'conditional_each_successful_journal_bytes':J,'provider_reserved_without_H_bytes':T0,'provider_margin_before_H_bytes':margin,'H_reserved_count':N+1,'conditional_cap_based_Cref_bytes':Cref,'six_partial_stage_payload_formulas':formulas,'unavailable_concrete_numbers':{'H':None,'Q':None,'B':None,'Benc':None,'provider_total_with_H':None},'independent_literal_serializer_reconstruction_required_before_final_ledger':True,'formula_scope':'Conditional payload/reservation accounting using actual advisory widths and unchanged source-shape assumptions; not future capture bytes, whole heap/RSS or failure-output bound. The two H terms count provider physical H and independently encoded H raw. Cref remains conditional on supporting source conservation.','partial_later_storage_scope':'The 13,997,365-byte remainder subtracts only five projected capture metadata files before H and other U/K/R. It does not admit any later phase.','binding_capture_issuer_source_dependent_values_pending':True,'concrete_retry_ledger_ready':False,'new_payload_or_stat_operations_performed':False,'provider_prepare_or_runtime_consumer_called':False,'current_identity_or_absence_accepted':False,'initial_stage_admission':False,'final_phase_budget_admitted':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'partial-ledger-v1.json';b=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
with p.open('xb')as f:f.write(b)
print(json.dumps({'report':{'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)},'checks':len(checks),'known_stage_constants':[r['known_bytes']for r in formulas],'provider_before_H':T0,'provider_margin_before_H':margin,'concrete_retry_ledger_ready':False,'full_port_complete':False},sort_keys=True))
