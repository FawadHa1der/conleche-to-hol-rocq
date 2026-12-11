"""Finite retained metadata consistency only; no runtime payload or route call."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent
checked={};checks=[]
def raw(p,h=None):
 p=Path(p);assert p.suffix in ('.py','.json','.txt'),str(p)
 b=p.read_bytes();s=hashlib.sha256(b).hexdigest();assert h is None or h==s,(str(p),s,h);checked[str(p)]=s;return b
def doc(v):return json.loads(raw(v['path'],v['sha256']))
ns={'E':str(E),'CLOUD':str(C)};source=raw(H/'generation5_route.py','6daa0c3014598efd2893cd7b7040c925ce3f36e603a76988b9b5755fb388bde6')
exec(compile(source,'<definitions and constants only>','exec'),ns);a=ns['V11_G5_ANCHORS']
documents={}
for name,value in a.items():
 if name=='archive':continue
 b=raw(value['path'],value['sha256'])
 if value['path'].endswith('.json'):documents[name]=json.loads(b)
checks.append('all16 nonarchive route source/metadata anchors match exact digests')
root,peer,recipe,preflight,receipt=(documents[k]for k in ('root_source','source_peer','recipe','preflight','receipt'))
for record in (root,peer):
 for name in ('launcher','template','recipe','worker'):
  v=a[name];assert record['checked_files'][v['path']]==v['sha256']
checks.append('actual root and peer metadata pin all four required source identities')
expected=dict(preflight['checked_inputs'])
for p,h in recipe['exact_input_sha256'].items():assert expected[p]==h
for name in ('preflight','launch_start'):expected[a[name]['path']]=a[name]['sha256']
group=ns['V11_G5_OUTER']+'/group-absence.json';expected[group]=receipt['inputs'][group]
assert len(preflight['checked_inputs'])==2547 and len(recipe['exact_input_sha256'])==2482 and len(expected)==2550 and expected==receipt['inputs']
checks.append('actual descriptor-only2547plus3 equals2550 and covers2482 recipe inputs')
manifest=documents['manifest'];assert manifest['archive']=={'path':a['archive']['path'],'sha256':a['archive']['sha256'],'bytes':44407803}
assert receipt['outputs']=={str(Path(a['manifest']['path']).parent/'inventory-before.json'):manifest['inventory_before_sha256'],str(Path(a['manifest']['path']).parent/'inventory-after.json'):manifest['inventory_after_sha256'],a['manifest']['path']:a['manifest']['sha256'],a['archive']['path']:a['archive']['sha256']}
checks.append('actual four-output declarations join manifest without archive payload read')
chain=preflight['launcher_observed_ancestry'];actual=documents['root_actual']
assert [r['pid']for r in chain]==[109916,109915,109914,109912,599]
assert actual['new_control_rows']==chain[:-1] and actual['new_worker_leader']==receipt['leader']
checks.append('actual root/receipt/control descriptor joins match exact source literals')
collection=documents['collection'];assert collection['session_id']==64642 and [x['tool_result']['chunk_id']for x in [collection['start'],*collection['collections']]]==['6f4053','6456f6','4282c6']
assert all(set(x)=={'tool','arguments','tool_result'}for x in collection['collections'])
assert documents['timestamp_refusal']['chunk_id']=='c840e4' and documents['timestamp_refusal']['exit_code']==1
assert actual['per_poll_clock_chronology_claimed']is actual['per_poll_local_recorded_utc_available']is False
checks.append('actual raw untimed-wrapper shape and retained original refusal are explicit')
raw(Path(__file__))
result={'schema':'v11_generation5_route_finite_metadata_check_v1','checks':checks,'check_count':len(checks),'checked_files':checked,'archive_descriptor_only':a['archive'],'actual_archive_payload_read':False,'runtime_input_map_dereferenced':False,'generation5_route_executed':False,'scope':'Only listed source and retained metadata bytes were read. Metadata input/output maps are descriptor comparisons, not fresh runtime payload verification. No worker, archive, process scan, compiler or proof ran.','execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'gen5-route-metadata-check.json'
with p.open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'metadata_checks':len(checks),'checked_files':len(checked),'result':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'proof_acceptance':False,'full_port_complete':False}))
