"""Actual bounded JSON/source inspection, synthetic payload headers only.

Never invokes create_owner/make_provider, any archive parser, fixed post replay,
or a filesystem/native payload reader from the production component.
"""
import ast,hashlib,json
from pathlib import Path
H=Path(__file__).parent;checked={}
def read(path,expected):
 path=Path(path);assert path.stat().st_size<=16*2**20;raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==expected;checked[str(path)]=expected;return raw
source=read(H/'provider.draft09.py','b55630fa703309092b4cbbbf21e90287d89aca7ac570bfb652ac7fe0e5095ce3');ns={'__name__':'_bounded_metadata_sizing'};exec(compile(source,'<reviewed-source-metadata-functions>','exec'),ns)
raw=read(H/'fixed-policy-v4.json','de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43');policy=json.loads(raw)
pins=json.loads(json.dumps(policy['required_physical_base']));buffers={p:i.to_bytes(4,'big')for i,p in enumerate(pins)};payload_ids={id(v)for v in buffers.values()}
vr=policy['G7']['verifier_source'];vsource=read(vr['path'],vr['sha256']);vn={'__name__':'_source_namespace_sizing','__file__':vr['path']};exec(compile(vsource,'<fixed-stream-source-only>','exec'),vn);namespace={k:v for k,v in vn.items()if k!='__builtins__'}
namespace['_retained_local_class_members']=tuple(member for value in tuple(namespace.values())if type(value)is type and value.__module__==vn['__name__']for member in value.__dict__.values())
owned=ns['_object_bytes']((policy,pins,buffers,payload_ids,namespace),64*2**20,payload_ids)
assert owned<=13*2**20
ref=policy['G7']['inventory_before'];iraw=read(ref['path'],ref['sha256']);inventory=json.loads(iraw);isize=ns['_object_bytes'](inventory,48*2**20)
assert isize+8*2**20<=48*2**20
phases={}
for phase in ('materializer.prepare','materializer.validate'):
 maps={}
 for tag,spec in sorted(policy['G7']['map_contexts'].items()):
  represented={p:policy['G7']['selected_logical_obligations'][p]['sha256']for p in spec['selected_paths']}
  maps[tag]={'schema':'promotion_v13_historical_map_coverage_v1','policy_sha256':ns['POLICY_SHA'],'operation_tag':tag,'source_record':spec['source_record'],'logical_map_sha256':spec['logical_map_canonical_sha256'],'represented_pairs_sha256':hashlib.sha256(ns['_canon'](represented)).hexdigest(),'represented_count':len(represented),'complete_represented_coverage':True,'proof_acceptance':False,'full_port_complete':False}
 wholemaps={}
 for tag,spec in sorted(policy['whole_map_contexts'].items()):
  if phase not in spec['required_phases']:continue
  wholemaps[tag]={'schema':'promotion_v13_historical_whole_map_coverage_v1','policy_sha256':ns['POLICY_SHA'],'operation_tag':tag,'source_record':spec['source_record'],'logical_map_sha256':spec['logical_map_canonical_sha256'],'represented_pairs_sha256':hashlib.sha256(ns['_canon'](spec['represented_refs'])).hexdigest(),'represented_count':len(spec['represented_refs']),'complete_represented_coverage':True,'proof_acceptance':False,'full_port_complete':False}
 phases[phase]={'maps':maps,'whole_maps':wholemaps,'whole_refs':{p:v['whole']['sha256']for p,v in sorted(policy['whole_representations'].items())},'post_result_sha256':policy['fixed_post_replay']['expected_result_canonical_sha256'],'completed':True}
summary={'schema':'promotion_v13_historical_representation_summary_v1','policy_sha256':ns['POLICY_SHA'],'g7_archive_verified':True,'phases':phases,'accounting':{'synthetic_schema_sizing_only':True},'current_filesystem_identity':False,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
copied=ns['_metadata'](summary,policy['provider_budget']['max_metadata_result_bytes'])
summarysize=ns['_object_bytes'](copied,48*2**20);assert summarysize<=2*2**20
for node in ast.walk(ast.parse(source)):
 if isinstance(node,ast.Call)and isinstance(node.func,ast.Name):assert node.func.id not in ('open','eval','__import__','input')
 if isinstance(node,(ast.Import,ast.ImportFrom)):
  modules=[a.name.split('.')[0]for a in node.names]if isinstance(node,ast.Import)else[node.module.split('.')[0]]
  assert set(modules)<={'hashlib','json','math','re','sys','pathlib','types'}
report={'schema':'promotion_v13_provider_final_metadata_sizing_v1','checked_files':checked,'source_index_bytes_with_distinct_owned4byte_payload_header_stubs':owned,'physical_projection_file_count':len(pins),'fixed_policy_raw_bytes':len(raw),'inventory_raw_bytes':len(iraw),'parsed_inventory_object_bytes':isize,'inventory_plus8MiB':isize+8*2**20,'two_phase_logical_summary_canonical_bytes':len(ns['_canon'](summary)),'two_phase_logical_summary_object_bytes':summarysize,'prepared_context_reference_overhead_external_bytes':1179744,'final_physical_feasibility_established':False,'source_sizing_is_not_runtime_peak_measurement':True,'actual_archive_part_native_payload_read':False,'actual_provider_factory_archive_or_post_invoked':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
out=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode();target=H/'final-metadata-sizing-v2.json'
with target.open('xb')as f:f.write(out)
print(json.dumps({'path':str(target),'sha256':hashlib.sha256(out).hexdigest(),'index_bytes':owned,'inventory_objects':isize,'summary_objects':summarysize,'full_port_complete':False},sort_keys=True))
