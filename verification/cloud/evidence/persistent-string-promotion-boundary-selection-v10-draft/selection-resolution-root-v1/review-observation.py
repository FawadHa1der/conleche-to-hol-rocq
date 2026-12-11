"""Root verify actual source declaration/stat outputs; no operational payload capture."""
import datetime,hashlib,json,shlex,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud'
D=C/'evidence/persistent-string-promotion-boundary-selection-v10-draft'
O=D/'source-resolution-observation-v1';A=D/'selection-resolution-source-v1';checked={}
SOURCE={'path':str(A/'resolve.draft03.py'),'sha256':'f6db91a2185e5458c7fb137eea9742e3fe833ca7e3727512899aa82e89d08e04'}
ROOT_REVIEW={'path':str(C/'persistent-string-promotion-v13-selection-resolution-root-source-review-v1.json'),'sha256':'c14fdee101bbd6cf2e77311458b288ef67370fa056a12a2cd738586b67899678'}
PEER={'path':str(D/'selection-resolution-independent-v1/review.json'),'sha256':'b7177a614878462c5da8de93ebf8621a5fc8523e1d2ee391fd62d87fe648899a'}
PROVENANCE={'path':str(O/'provenance.json'),'sha256':'4fb4b60d352d9c45570126ee4ad9981a0fc520ad3299033880def3c8b7eaa72b'}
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
assert provenance['source_metadata_retained_bytes']==reader.total==8731700
for p,h in reader.pins.items():
 assert p not in checked or checked[p]==h;checked[p]=h
config=namespace['strict'](config_raw);pins=decl['input_refs'];rows=census['rows']
assert set(rows)==set(pins)and len(rows)==decl['file_count']==census['file_count']==15714
total=largest=upper=0
for p in sorted(pins):
 row=rows[p];assert set(row)=={'declared_sha256','size','lstat_snapshot'}
 assert row['declared_sha256']==pins[p]
 size=row['size'];assert type(size)is int and size>=0 and row['lstat_snapshot']['size']==size
 upper=max(upper,total+2*size);total+=size;largest=max(largest,size)
assert total==census['physical_bytes']==1879111469
assert largest==census['largest_leaf_bytes']==145236068
assert upper==census['sorted_first_pass_chunks_plus_join_raw_upper_envelope_bytes']==1879878851
assert census['necessary_provider_physical_margin_before_history_and_later_controls']==config['limits']['necessary_provider_physical_max_bytes']-total==68504251
assert census['limits']==config['limits']
for flag in ('count_with_generated_history_reservation_within_limit','observed_leaves_within_limit','observed_aggregate_within_limit','necessary_provider_bound_before_history_and_later_controls'):assert census[flag]is True
for flag in ('exact_selected_payload_hashes_verified','selected_nonmetadata_payload_contents_read','whole_map_identity_or_current_absence_accepted','generated_history_and_later_controls_counted','final_phase_budget_admitted','python_heap_or_rss_bound_proved','runtime_admission','execution_authorization','proof_acceptance','full_port_complete'):assert census[flag]is False
assert utc(root['recorded_utc'])<=utc(census['started_utc'])<=utc(census['finished_utc'])<=utc(provenance['recorded_utc'])<=datetime.datetime.now(datetime.timezone.utc)
collection=json.loads(read(O/'tool-return.json'));result=collection['result'];arguments=collection['arguments']
argv=['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B',SOURCE['path'],SOURCE['sha256'],provenance['role_contract']['path'],provenance['role_contract']['sha256'],str(O)]
assert collection['tool']=='exec_command'and arguments=={'cmd':shlex.join(argv),'workdir':str(R),'max_output_tokens':1600,'yield_time_ms':10000}
assert result['chunk_id']=='56e647'and result['exit_code']==0 and 'session_id'not in result
printed=json.loads(result['output']);assert printed['provenance_sha256']==PROVENANCE['sha256']and printed['file_count']==len(pins)and printed['physical_bytes']==total
assert printed['source_stat_necessary_limits_passed']is True and printed['runtime_admission']is printed['full_port_complete']is False
read(Path(__file__))
record={'schema':'promotion_v13_initial_selection_root_source_observation_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_observation_checked':True,'blocking_findings':[],'provenance':PROVENANCE,'configuration':outputs['configuration.resolved.json'],'declaration':outputs['declaration.json'],'stat_census':outputs['stat-census.json'],'driver_root_source_review':ROOT_REVIEW,'independent_source_review':PEER,'actual_source_stat_tool_return':{'path':str(O/'tool-return.json'),'sha256':checked[str(O/'tool-return.json')]},'checked_files':dict(sorted(checked.items())),'input_count':len(pins),'physical_bytes_stat_only':total,'largest_leaf_bytes_stat_only':largest,'sorted_first_pass_raw_upper_envelope_bytes_stat_only':upper,'necessary_provider_margin_before_history_and_later_controls':68504251,'exact_source_planner_declaration_rederived':True,'all_selected_payload_identities_verified':False,'generated_history_and_later_controls_counted':False,'payload_hashes_reverified':False,'current_absence_observed':False,'root_history_issued':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-v13-initial-selection-root-source-observation-v1.json'
with p.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_source_observation':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'metadata_files_checked':len(checked),'input_count':len(pins),'physical_bytes_stat_only':total,'runtime_admission':False,'full_port_complete':False},sort_keys=True))
