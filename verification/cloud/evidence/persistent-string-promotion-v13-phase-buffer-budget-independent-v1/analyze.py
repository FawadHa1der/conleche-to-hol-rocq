"""Source/retained-metadata arithmetic only; no selected payload is accessed."""
import ast,datetime,hashlib,json,pathlib
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';OWN=pathlib.Path(__file__).parent
H=E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1';D=H.parent/'routes'
checked={}
def raw(p):
 p=pathlib.Path(p);assert p.is_relative_to(C)and p.suffix in('.py','.json','.md')and p.stat().st_size<=32*2**20
 b=p.read_bytes();checked[str(p)]=hashlib.sha256(b).hexdigest();return b
def doc(p):return json.loads(raw(p))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def size(v,pretty=True):
 encoder=json.JSONEncoder(sort_keys=True,indent=2 if pretty else None,separators=None if pretty else(',',':'),allow_nan=False)
 return sum(len(x.encode())for x in encoder.iterencode(v))+1
def save(n,v):
 with(OWN/n).open('x')as f:json.dump(v,f,sort_keys=True,indent=2);f.write('\n')
policy=doc(H/'fixed-policy.json');projection=doc(pathlib.Path(policy['physical_base_source']['path']));census=doc(pathlib.Path(projection['base_census']['path']))
assert checked[str(H/'fixed-policy.json')]==hashlib.sha256((H/'fixed-policy.json').read_bytes()).hexdigest()
pins=projection['physical_input_refs'];ids=census['lstat_identities'];sizes={p:ids[p]['size']for p in pins};P=sum(sizes.values());assert len(pins)==15311 and P==1857824235
sources=[H/'API.md',H/'DESIGN.md',H/'provider.draft01.py',H/'stream-verifier/stream_verifier.py',E/'persistent-string-promotion-boundary-preparation-source-v8/prepare.py',E/'persistent-string-promotion-boundary-builder-source-v7/materialize_boundary.py',E/'persistent-string-promotion-final-boundary-review-source-v6/review.py',E/'persistent-string-promotion-final-boundary-review-source-v5/canonical_capture.py',E/'persistent-string-promotion-gate-materialization-source-v5/materialize.py',E/'persistent-string-promotion-gate-materialization-root-launch-v8/review-writer.py',E/'persistent-string-promotion-final-boundary-review-root-launch-v8/confirm-boundary.py',E/'persistent-string-promotion-recovery-gate-source-v12/recovery_operational_v12.py',E/'run-persistent-string-promotion-guard-v12.py',E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py']
segments={}
for p in sources:
 b=raw(p)
 if p.suffix=='.py':
  s=b.decode();segments[str(p)]={n.name:{'first_line':n.lineno,'last_line':n.end_lineno,'source_sha256':hashlib.sha256(ast.get_source_segment(s,n).encode()).hexdigest()}for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
save('source-segments.json',segments)
provider_files=[H/'fixed-policy.json',H/'provider.draft01.py',H/'stream-verifier/stream_verifier.py']
provider_add={str(p):len(raw(p))for p in provider_files if str(p)not in pins}
packet_add={}
for p in sorted(H.rglob('*')):
 if p.is_file()and p.suffix in('.py','.json','.md')and str(p)not in pins:packet_add[str(p)]=len(raw(p))
prefix=0;join_peak=0;join_path=None
for p in sorted(pins):
 peak=prefix+2*sizes[p]
 if peak>join_peak:join_peak,join_path=peak,p
 prefix+=sizes[p]
assert prefix==P

# Exact existing encodings applied to known paths and conditional synthetic
# integer identities. These are lengths only, never new physical observations.
forecasts={}
for variant in('minimum_valid_width','historical_identity_proxy','uint64_width_envelope'):
 inventory={};reads={};canonical={};leafids={};parents={}
 for p,d in sorted(pins.items()):
  c=ids[p]
  if variant=='minimum_valid_width':i={'mode':32768,'uid':0,'gid':0,'dev':0,'ino':0,'nlink':1,'size':c['size'],'mtime_ns':0,'ctime_ns':0};a={'mode':16384,'dev':0,'ino':0,'nlink':1}
  elif variant=='historical_identity_proxy':i={'mode':33188,'uid':1000,'gid':1000,'dev':c['device'],'ino':c['inode'],'nlink':1,'size':c['size'],'mtime_ns':c['mtime_ns'],'ctime_ns':c['ctime_ns']};a={'mode':16877,'dev':27,'ino':9223372036854775807,'nlink':1000}
  else:i={k:18446744073709551615 for k in('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')};a={k:18446744073709551615 for k in('mode','dev','ino','nlink')}
  ancestors={str(a_path):dict(a)for a_path in reversed(pathlib.PurePosixPath(p).parents)};parents.update(ancestors);leafids[p]=i
  inventory[p]={'path':p,'expected_sha256':d,'identity':i,'ancestors':ancestors}
  reads[p]={'path':p,'expected_sha256':d,'bytes_observed':i['size'],'observed_sha256':d,'completed':True,'identity':i,'ancestors':ancestors,'error':None}
  canonical[p]={'path':p,'expected_sha256':d,'bytes_observed':i['size'],'observed_sha256':d,'before_identity':i,'opened_identity':i,'after_fd_identity':i,'after_identity':i,'parents_before':ancestors,'parents_after':ancestors,'completed':True,'error':None,'cleanup_error':None}
 closure={'schema':'persistent_string_promotion_boundary_canonical_identity_closure_v1','leaf_identities':leafids,'parent_identities':parents,'completed':True,'error':None,'leaf_count':len(pins),'parent_count':len(parents)}
 physical={'schema':'persistent_string_promotion_boundary_independent_canonical_capture_v1','file_count':len(pins),'total_bytes':P,'input_refs':pins,'leaf_identities':leafids,'parent_identities':parents,'first_reads':canonical,'second_reads':canonical,'final_identity_closure':closure,'two_complete_independently_opened_reads':True,'second_read_bytes_equal_retained_first_read':True,'physical_canonical_identity_observed':True,'archive_decoded':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
 M=size(pins);I=size(inventory);J=sum(size(row,False)for row in reads.values());F=size(physical)
 forecasts[variant]={'assumed_known_leaf_count':len(pins),'input_refs_bytes':M,'inventory_bytes':I,'each_jsonl_bytes':J,'inventory_two_journals_two_pinmaps_bytes':I+2*J+2*M,'physical_capture_json_bytes':F,'within_existing_exact128MiB_confirmation_cap':F<=128*2**20,'is_actual_future_observation':False}
 del inventory,reads,canonical,leafids,parents,physical,closure

prior_meta={}
for name in('persistent-string-promotion-boundary-preparation-v9','persistent-string-promotion-final-boundary-review-v8','persistent-string-promotion-gate-materialization-v8'):
 for p in sorted((E/name).iterdir()):
  if p.is_file():prior_meta[str(p)]={'stat_bytes':p.stat().st_size,'contents_read':False}
for name in('persistent-string-promotion-boundary-bindings-v7/preparation-result.json','persistent-string-promotion-boundary-bindings-v7/post-disposition-history.json','persistent-string-promotion-boundary-selection-v9-draft/boundary-bindings.draft.json'):
 p=E/name;prior_meta[str(p)]={'stat_bytes':p.stat().st_size,'contents_read':False}
postcapsule=doc(pathlib.Path(policy['fixed_post_replay']['capsule_ref']['path']))
postlargest=sorted([{'name':k,'path':v['path'],'retained_stat_bytes':sizes[v['path']]}for k,v in postcapsule['refs'].items()if v['path']in sizes and v['path'].endswith(('.json','.jsonl'))],key=lambda r:r['retained_stat_bytes'],reverse=True)
B=2**31;I=16*2**20;W=48*2**20;Dwhole=132759064;minimum=forecasts['minimum_valid_width'];provider_min=sum(provider_add.values())
report={'schema':'promotion_v13_phase_buffer_budget_independent_analysis_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'Source and retained metadata arithmetic. No selected physical/native/archive/part payload opened, rehashed, decoded or statted. Existing downstream metadata files were statted only; known selected sizes are prior retained census declarations. No operational entrypoint or process scan. No final selection or admission claim.','physical_projection':ref(pathlib.Path(policy['physical_base_source']['path'])),'prior_census':ref(pathlib.Path(projection['base_census']['path'])),'base_count':len(pins),'base_stat_bytes':P,'unchanged_raw_budget_bytes':B,'unchanged_count_cap':16384,'unchanged_leaf_cap_bytes':256*2**20,'baseline_largest_physical_leaf':max(sizes,key=sizes.get),'baseline_largest_physical_leaf_bytes':max(sizes.values()),'fixed_provider_reserves':policy['provider_budget'],'failed_HOL_derived_whole_bytes':Dwhole,'successful_HOL_whole_is_digest_only_no_join':True,'provider_replay_extra_charge':I+W+Dwhole,'maximum_physical_bytes_for_single_owner_replay':B-I-W-Dwhole,'available_for_all_additions_before_replay':B-I-W-Dwhole-P,'minimum_current_provider_runtime_additions':provider_add,'minimum_current_provider_runtime_bytes':provider_min,'current_representation_source_packet_additions_if_all_selected':packet_add,'current_representation_source_packet_bytes_if_all_selected':sum(packet_add.values()),'current_representation_source_packet_count_if_all_selected':len(packet_add),'exact_sorted_first_pass_baseline_peak_without_bootstrap':join_peak,'exact_sorted_first_pass_peak_leaf':join_path,'conservative_first_pass_bound_without_bootstrap':P+max(sizes.values()),'synthetic_schema_size_forecasts':forecasts,'remaining_replay_allowance_after_known_min_provider_and_min_capture_inventory_twojournals_twomaps':B-I-W-Dwhole-P-provider_min-minimum['inventory_two_journals_two_pinmaps_bytes'],'known_minimum_omits_binding_preparation_history_capsule_report_source_reviews_and_all_other_controls':True,'prior_downstream_metadata_stat_sizes':prior_meta,'post_historical_metadata_largest_declared':postlargest,'unknowns':['Final conflict-free complete physical pin set and all source/root/peer closure sizes','New capture binding, history, preparation result, root command controls, exact ancestor identities and timestamps','New scan and actual tool wrapper/output sizes and source review checked maps','Exact new capsule/report, boundary confirmation outputs and bootstrap duplicate byte lifetime','Additional permanent owner/index/metadata-object costs until prepared-context reuse is implemented','Actual fixed-post JSON parser/object graph/temporary canonical encodings within reserved work;48MiB is not a proven process heap bound','Future path additions and numeric widths for exact report/journal sizes; current arithmetic does not establish physical admissibility'],'source_and_metadata_files':checked,'implemented_remediation_claimed':False,'physical_feasibility_accepted':False,'heap_or_RSS_hard_bound_proved':False,'proof_acceptance':False,'full_port_complete':False}
save('measurements.json',report)
print(json.dumps({k:report[k]for k in('base_count','base_stat_bytes','provider_replay_extra_charge','available_for_all_additions_before_replay','minimum_current_provider_runtime_bytes','current_representation_source_packet_bytes_if_all_selected','exact_sorted_first_pass_baseline_peak_without_bootstrap','remaining_replay_allowance_after_known_min_provider_and_min_capture_inventory_twojournals_twomaps')},sort_keys=True))
print(json.dumps(forecasts,sort_keys=True))
