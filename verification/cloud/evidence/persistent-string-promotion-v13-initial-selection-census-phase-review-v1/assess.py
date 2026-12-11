"""Independent review of exact root advisory census; no selected payload reads."""
import ast,datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v10-draft'
S=E/'persistent-string-promotion-v13-selection-phase-admission-source-v1'
O=Path(__file__).parent;checked={};checks=[]
def need(value,message):
 if not value:raise ValueError(message)
 checks.append(message)
def read(path,h):
 p=Path(path);need(p.is_relative_to(C)and not p.is_symlink(),'finite source metadata path '+p.name)
 raw=p.read_bytes();need(len(raw)<=32*2**20,'bounded source metadata '+p.name)
 actual=hashlib.sha256(raw).hexdigest();need(actual==h,'exact source metadata SHA '+p.name)
 need(str(p)not in checked or checked[str(p)]==h,'consistent source metadata SHA '+p.name)
 checked[str(p)]=h;return raw
def doc(path,h):return json.loads(read(path,h))
def ref(path):return {'path':str(path),'sha256':checked[str(path)]}
def pure(path,h):
 raw=read(path,h);tree=ast.parse(raw)
 need(not any(isinstance(n,ast.If)for n in tree.body),'no operational entrypoint in exact pure source '+path.name)
 ns={'__name__':'_exact_conditional_source_formula','__file__':str(path)}
 exec(compile(raw,str(path),'exec',dont_inherit=True,optimize=0),ns);return ns
def save(path,value):
 with Path(path).open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
need(sys.flags.isolated and sys.dont_write_bytecode,'isolated source metadata review')
obs=D/'source-resolution-observation-v1'
prov=doc(obs/'provenance.json','4fb4b60d352d9c45570126ee4ad9981a0fc520ad3299033880def3c8b7eaa72b')
decl=doc(obs/'declaration.json','9bf8e5511c451c00be6143ba69927498a30493ff12f9e69336b184ccae0295dd')
census=doc(obs/'stat-census.json','b9183dfb4e33e6e648e257fb4f9961b568f9a8441ec32c57b1abd32eb8d02a63')
config=doc(obs/'configuration.resolved.json','db52b0893ae3736140289e46289ffe04c79aad41267f31a039e0a91178c9d35d')
for name in ('configuration.resolved.json','declaration.json','stat-census.json'):
 need(prov['outputs'][name]==ref(obs/name),'exact observation output descriptor '+name)
for document in (prov,decl,census,config):
 need(document['proof_acceptance']is document['full_port_complete']is False,'no proof or full-port authority')
need(prov['single_advisory_lstat_census_performed']is True and prov['selected_nonmetadata_payload_contents_read']is False,'root advisory stat scope without payload reads')
need(prov['concrete_runtime_binding_emitted']is False and prov['complete_phase_budget_admitted']is False,'no runtime binding or phase admission')
role_ref=prov['role_contract'];role=doc(role_ref['path'],role_ref['sha256'])
need(role_ref==config['pending_pre_selection_descriptors']['role_specific_pre_selection_static_contract'],'observation selected role contract join')
need(role_ref['sha256']=='f337ea7bede08bcaa53c15ec032db92eec0334870c32424a19554b4cac72a83e','independently reviewed role contract v2')
need(census['limits']==config['limits']==role['limits'],'identical reviewed resource limits')
pins=decl['input_refs'];rows=census['rows']
need(type(pins)is dict and type(rows)is dict and pins.keys()==rows.keys(),'complete exact selected/census domain')
need(all(type(row)is dict and set(row)=={'declared_sha256','size','lstat_snapshot'}and row['declared_sha256']==pins[path]and type(row['size'])is int and row['size']>=0 for path,row in rows.items()),'all exact primitive path/hash/size rows')
need(all(type(row['lstat_snapshot'])is dict and set(row['lstat_snapshot'])=={'device','inode','mode','size','mtime_ns','ctime_ns'}and row['lstat_snapshot']['size']==row['size']for row in rows.values()),'actual advisory snapshot fields; no uid/gid/nlink/ancestor claims')
sizes={p:row['size']for p,row in rows.items()}
a=pure(S/'phase_arithmetic.py','2916d8b0657b98d83aae366ba41ffa0ff1860b05c9b38f23c6a8d1f40e81ee07')
envelope=a['phase_envelope'](sizes,'capture')
need(envelope['file_count']==decl['file_count']==census['file_count']==15714,'actual exact initial selected count')
need(envelope['physical_bytes']==census['physical_bytes']==1879111469,'actual advisory physical byte sum')
need(envelope['largest_leaf_bytes']==census['largest_leaf_bytes']==145236068,'actual advisory largest leaf')
need(envelope['sorted_first_pass_chunk_join_upper_envelope_bytes']==census['sorted_first_pass_chunks_plus_join_raw_upper_envelope_bytes']==1879878851,'independent sorted first-pass raw envelope arithmetic')
need(envelope['nominal_provider_margin_bytes']==census['necessary_provider_physical_margin_before_history_and_later_controls']==68504251,'independent necessary provider margin arithmetic')
need(envelope['count_bound_satisfied']and envelope['leaf_bound_satisfied']and envelope['physical_aggregate_bound_satisfied']and envelope['nominal_provider_bound_satisfied'],'initial advisory necessary conditions hold before H and later additions')
future_names=('input-inventory.json','first-pass.jsonl','second-pass.jsonl','declared-input-refs.json','checked-input-refs.json')
future_paths=[str(Path(role['paths']['capture']['ATTEMPT'])/name)for name in future_names]
need(all(path not in pins for path in future_paths),'five fresh capture metadata files disjoint from initial selected map')
f=pure(S/'serializer-forecast-source-v1/serializer_lengths.py','04a91a9989338e9c23361f1fcd4aa5017f023fb6e385b14b7f91d84aeac5cbcc')
forecast=f['conditional_lengths'](pins,rows)
for v in forecast['forecasts'].values():
 v['provider_margin_after_only_five_modeled_capture_metadata_files_before_H_other_U_K_R']=envelope['nominal_provider_margin_bytes']-v['inventory_two_journals_two_pinmaps_bytes']
need(all(v['file_count']==15714 for v in forecast['forecasts'].values()),'both conditional serializer models use complete actual initial path set')
mat_path=E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py'
mat_raw=read(mat_path,'5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71')
need(pins[str(mat_path)]==checked[str(mat_path)],'known materializer source physically selected and duplicated by capture bootstrap')
own=Path(__file__);checked[str(own)]=hashlib.sha256(own.read_bytes()).hexdigest()
record={'schema':'promotion_v13_initial_selection_census_independent_phase_review_v1','reviewer':'/root/phase_admission','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'source_advisory_census_review_passed':True,'blocking_findings':[],'check_count':len(checks),'checks':checks,'checked_source_and_metadata':dict(sorted(checked.items())),
 'root_source_observation':ref(obs/'provenance.json'),'selected_declaration':ref(obs/'declaration.json'),'advisory_stat_census':ref(obs/'stat-census.json'),'resolved_configuration':ref(obs/'configuration.resolved.json'),'selected_role_contract':role_ref,
 'initial_capture_phase_envelope':envelope,'conditional_serializer_lengths':forecast,'five_modeled_capture_metadata_paths':future_paths,
 'capture_known_persistent_extra_materializer_raw_bytes':len(mat_raw),
 'pending_raw_variables':['exact root request_raw bytes','exact initial binding_raw bytes','generated history H bytes and duplicate history serialization','preparation result encoded bytes','all later U additions/capsule K/report R','actual complete identity fields and ancestors','actual metadata text/heap allocations and failure persistence'],
 'source_only_current_census_scope':'Root performed advisory lstat; this reviewer read only its authenticated source/metadata records and exact pure code. No current payload content, race-free identity, absence or native proof observation.',
 'conditional_envelope_scope':'Exact encoded lengths for two stated fictional identity-width assumptions.20-digit identities are not actual observations or guaranteed future bounds. No modeled positive capture rows or reports emitted. Boundary-shape model uses SC only, not final SB.',
 'capture_first_pass_raw_envelope_is_measured_rss':False,'current_payload_contents_read':False,'current_identity_or_absence_accepted':False,'generated_history_or_binding_issued':False,'all_later_controls_counted':False,'final_phase_budget_admitted':False,'hard_python_heap_or_RSS_bound_proved':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(O/'review.json',record)
print(json.dumps({'review':str(O/'review.json'),'sha256':hashlib.sha256((O/'review.json').read_bytes()).hexdigest(),'checks':len(checks),'file_count':envelope['file_count'],'physical_bytes':envelope['physical_bytes'],'provider_margin_before_H_and_controls':envelope['nominal_provider_margin_bytes'],'serializer_models':forecast['forecasts'],'final_phase_admitted':False,'full_port_complete':False},sort_keys=True))
