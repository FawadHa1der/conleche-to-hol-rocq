"""Root verify actual source declaration/stat outputs; no operational payload capture."""
import datetime,hashlib,json,shlex,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud'
D=C/'evidence/persistent-string-promotion-boundary-selection-v11-draft'
O=D/'source-resolution-observation-v1';A=D/'selection-resolution-source-v1';checked={}
SOURCE={'path':str(A/'resolve.draft04.py'),'sha256':'780033058be9a5faf693717368a776219128c70451ef03b721004fde85845c0d'}
ROOT_REVIEW={'path':str(C/'persistent-string-promotion-v13-selection-resolution-root-source-review-v2.json'),'sha256':'15374cd93a74a9733e6865b6d41506606f342ce6779c04fa7a42834d45283d1f'}
PEER={'path':str(D/'selection-resolution-independent-v1/review.json'),'sha256':'79b79e93a4f92b7a9e1f65b37d62923bd0e2622b6af98afd2dfbe1c4b6811b59'}
PROVENANCE={'path':str(O/'provenance.json'),'sha256':'9e11559d8dbe671208b5c355428b4606221ed92080a2f458647362773d0047b4'}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and not p.is_symlink()and p.is_file()
 b=p.read_bytes();assert len(b)<=32*2**20
 sha=hashlib.sha256(b).hexdigest();assert h is None or sha==h,(str(p),sha,h)
 assert str(p)not in checked or checked[str(p)]==sha;checked[str(p)]=sha;return b
def raw(ref):assert set(ref)=={'path','sha256'};return read(ref['path'],ref['sha256'])
def doc(ref):return json.loads(raw(ref))
def utc(t):
 d=datetime.datetime.fromisoformat(t);assert d.tzinfo and d.utcoffset()==datetime.timedelta(0);return d
assert sys.flags.isolated and sys.dont_write_bytecode
root=doc(ROOT_REVIEW);peer=doc(PEER);provenance=doc(PROVENANCE)
assert root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[]
assert root['independent_source_review']==PEER and root['source']==SOURCE
assert peer['source_review_passed']is True and peer['blocking_findings']==[]
for r in (root,peer):assert r['checked_files'][SOURCE['path']]==SOURCE['sha256']
assert provenance['driver']==SOURCE
for flag in ('runtime_admission','execution_authorization','proof_acceptance','full_port_complete','physical_identity_or_current_absence_accepted','generated_history_or_binding_timestamp_emitted','concrete_runtime_binding_emitted','complete_phase_budget_admitted','selected_nonmetadata_payload_contents_read'):assert provenance[flag]is False
outputs=provenance['outputs'];assert set(outputs)=={'configuration.resolved.json','declaration.json','stat-census.json'}
for name,ref in outputs.items():assert ref['path']==str(O/name)
config_raw=raw(outputs['configuration.resolved.json']);decl=doc(outputs['declaration.json']);census=doc(outputs['stat-census.json'])
namespace={'__name__':'_root_reviewed_resolution_source','__file__':SOURCE['path']}
exec(compile(raw(SOURCE),SOURCE['path'],'exec',dont_inherit=True,optimize=0),namespace)
reader=namespace['Metadata']();reader.raw(SOURCE)
derived_config,derived=namespace['resolve'](reader,provenance['role_contract'])
assert derived_config==config_raw and namespace['same'](decl,derived)
assert provenance['source_metadata_read_pins']==dict(sorted(reader.pins.items()))
assert provenance['source_metadata_retained_bytes']==reader.total==8780977
for p,h in reader.pins.items():
 assert p not in checked or checked[p]==h;checked[p]=h
config=namespace['strict'](config_raw);pins=decl['input_refs'];rows=census['rows']
assert set(rows)==set(pins)and len(rows)==decl['file_count']==census['file_count']==15721
old_decl_path=C/'evidence/persistent-string-promotion-boundary-selection-v10-draft/source-resolution-observation-v1/declaration.json'
old_decl=json.loads(read(old_decl_path,'9bf8e5511c451c00be6143ba69927498a30493ff12f9e69336b184ccae0295dd'))
assert len(old_decl['input_refs'])==15714 and all(pins.get(p)==h for p,h in old_decl['input_refs'].items())
freeze_path=str(C/'evidence/name-string-preparation-v7-syntax-candidate-v1/freeze.json')
assert pins[freeze_path]=='f8f4e89bf5feb503fe58c9a2230005dd04c4bda571a1d1df9a4f1747bd7f1f3c' and rows[freeze_path]['size']==937
expected_new={freeze_path,str(D/'assembler-source-v1/planner.draft04.py'),str(D/'configuration.pending.json'),str(D/'assembler-independent-v1/review.json'),str(D/'role-static-contract-v1/contract-v1.json'),str(C/'persistent-string-promotion-v13-selection-planner-root-source-review-v2.json'),str(C/'evidence/persistent-string-promotion-v13-root-path-proposal-v2/paths.json')}
assert set(pins)-set(old_decl['input_refs'])==expected_new and sum(rows[p]['size']for p in expected_new)==48800
total=largest=upper=0
for p in sorted(pins):
 row=rows[p];assert set(row)=={'declared_sha256','size','lstat_snapshot'}
 assert row['declared_sha256']==pins[p]
 size=row['size'];assert type(size)is int and size>=0 and row['lstat_snapshot']['size']==size
 upper=max(upper,total+2*size);total+=size;largest=max(largest,size)
assert total==census['physical_bytes']==1879160269
assert largest==census['largest_leaf_bytes']==145236068
assert upper==census['sorted_first_pass_chunks_plus_join_raw_upper_envelope_bytes']==1879927651
assert census['necessary_provider_physical_margin_before_history_and_later_controls']==config['limits']['necessary_provider_physical_max_bytes']-total==68455451
assert census['limits']==config['limits']
for flag in ('count_with_generated_history_reservation_within_limit','observed_leaves_within_limit','observed_aggregate_within_limit','necessary_provider_bound_before_history_and_later_controls'):assert census[flag]is True
for flag in ('exact_selected_payload_hashes_verified','selected_nonmetadata_payload_contents_read','whole_map_identity_or_current_absence_accepted','generated_history_and_later_controls_counted','final_phase_budget_admitted','python_heap_or_rss_bound_proved','runtime_admission','execution_authorization','proof_acceptance','full_port_complete'):assert census[flag]is False
assert utc(root['recorded_utc'])<=utc(census['started_utc'])<=utc(census['finished_utc'])<=utc(provenance['recorded_utc'])<=datetime.datetime.now(datetime.timezone.utc)
collection=json.loads(read(O/'tool-return.json'));result=collection['result'];arguments=collection['arguments']
argv=['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B',SOURCE['path'],SOURCE['sha256'],provenance['role_contract']['path'],provenance['role_contract']['sha256'],str(O)]
assert collection['tool']=='exec_command'and arguments=={'cmd':shlex.join(argv),'workdir':str(R),'max_output_tokens':1600,'yield_time_ms':10000}
assert result['chunk_id']=='141fc8'and result['exit_code']==0 and 'session_id'not in result
printed=json.loads(result['output']);assert printed['provenance_sha256']==PROVENANCE['sha256']and printed['file_count']==len(pins)and printed['physical_bytes']==total
assert printed['source_stat_necessary_limits_passed']is True and printed['runtime_admission']is printed['full_port_complete']is False
read(Path(__file__))
record={'schema':'promotion_v13_initial_selection_root_source_observation_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_observation_checked':True,'blocking_findings':[],'provenance':PROVENANCE,'configuration':outputs['configuration.resolved.json'],'declaration':outputs['declaration.json'],'stat_census':outputs['stat-census.json'],'driver_root_source_review':ROOT_REVIEW,'independent_source_review':PEER,'actual_source_stat_tool_return':{'path':str(O/'tool-return.json'),'sha256':checked[str(O/'tool-return.json')]},'checked_files':dict(sorted(checked.items())),'input_count':len(pins),'physical_bytes_stat_only':total,'largest_leaf_bytes_stat_only':largest,'sorted_first_pass_raw_upper_envelope_bytes_stat_only':upper,'necessary_provider_margin_before_history_and_later_controls':68455451,'exact_source_planner_declaration_rederived':True,'all_selected_payload_identities_verified':False,'generated_history_and_later_controls_counted':False,'payload_hashes_reverified':False,'current_absence_observed':False,'root_history_issued':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
record['old15714_pins_preserved']=True
record['mandatory_freeze_selected']=True
record['new_selected_paths_and_stat_sizes']={p:rows[p]['size']for p in sorted(expected_new)}
p=C/'persistent-string-promotion-v13-initial-selection-root-source-observation-v2.json'
with p.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_source_observation':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'metadata_files_checked':len(checked),'input_count':len(pins),'physical_bytes_stat_only':total,'runtime_admission':False,'full_port_complete':False},sort_keys=True))
