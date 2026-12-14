from pathlib import Path
import ast,hashlib,json
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=E/'persistent-string-promotion-boundary-selection-v10-draft';O=Path(__file__).parent
checked={};need={}
def read(p,h=None):
 b=Path(p).read_bytes();z=hashlib.sha256(b).hexdigest();assert len(b)<=16*2**20 and(h is None or z==h);checked[str(p)]=z;return b
def doc(r):return json.loads(read(r['path'],r['sha256']))
def add(r):
 p,h=r['path'],r['sha256'];assert p not in need or need[p]==h;need[p]=h
def merge(m):
 for p,h in m.items():add({'path':p,'sha256':h})
def constants(raw):
 out={}
 def ev(n):
  if isinstance(n,ast.Constant):return n.value
  if isinstance(n,ast.Name):return out[n.id]
  if isinstance(n,ast.BinOp):
   a,b=ev(n.left),ev(n.right)
   if isinstance(n.op,ast.Add):return a+b
   if isinstance(n.op,ast.Div):return Path(a)/b
  if isinstance(n,ast.Dict):return {ev(k):ev(v)for k,v in zip(n.keys,n.values)}
  if isinstance(n,(ast.List,ast.Tuple)):return [ev(x)for x in n.elts]
  if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id in ['str','Path']and len(n.args)==1:return str(ev(n.args[0]))if n.func.id=='str'else Path(ev(n.args[0]))
  raise ValueError()
 for n in ast.parse(raw).body:
  if isinstance(n,ast.Assign):
   for t in n.targets:
    if isinstance(t,ast.Name):
     try:out[t.id]=ev(n.value)
     except (ValueError,KeyError,TypeError):pass
 return out
b=json.loads(read(D/'boundary-bindings.draft.json','7c89eb72c6d14d871fa3756b2d83594adf2ba1f0fa33ee58b042acfafe47721f'));pins=b['input_refs']
h=constants(read(E/'persistent-string-promotion-recovery-gate-source-v13/recovery_operational_v13.py','e9c7341963134cadde79b32db7d5b793f3361e2fae1c294004fe6cdbad8db588'))
f={k:{'path':v[0],'sha256':v[1]}for k,v in h['FIXED'].items()}
for r in f.values():add(r)
for k in ['post_root','capture_root']:
 j=doc(f[k]);merge(j['checked_files']);add(j['independent_source_review'])
for r in h['V13_REPRESENTATION_SOURCES'].values():add(r)
u=b['auditor_bundle']
for r in u.values():add(r)
cp=doc(u['capture_plan']);cap=doc(u['post_inputs']);disp=doc(u['root_disposition']);refs=cap['refs'];whole=h['V13_HOL_FAILED_WHOLE']
assert cp['input_refs'][whole['path']]==whole['sha256'];merge({p:z for p,z in cp['input_refs'].items()if p!=whole['path']})
for k in ['tool_collection','recovery_certificate','producer_plan','linux_job_receipt','outer_outcome','launch_start','runner_start','auditor_report']:add(refs[k])
add(h['V13_HOL_GUARD_PEER']);add(disp['post_terminal_absence'])
g=constants(read(f['audit_guard']['path'],f['audit_guard']['sha256']));br={'path':str(g['BASE_GATE']),'sha256':g['BASE_GATE_SHA']};add(br);add(doc(br)['fresh_root_absence'])
for job in b['post_disposition_jobs']:
 keys=['collection']if job['role']=='direct_linux_job_diagnostic'else['collection','outcome','launch_start']
 for k in keys:add(job[k])
 for r in job['receipt_refs']:add(r)
 if job.get('preservation')is not None:
  add(job['preservation']);p=doc(job['preservation']);add(p['whole_generation_manifest']);add(p['independent_review'])
add(h['V13_PREFIX_VECTORS'])
for k in ['preservation_manifest','verification_result','parts_manifest']:add(b[k])
assert b['archive_representation']['mode']=='parts'
for r in b['archive_representation']['parts']:add(r)
missing={p:z for p,z in need.items()if p not in pins};conflicts={p:{'required':z,'selected':pins[p]}for p,z in need.items()if p in pins and pins[p]!=z}
read(Path(__file__))
r={'schema':'promotion_v13_remaining_prepare_direct_stage_static_scan_v1','checked_source_metadata':checked,'required_physical_refs':need,'required_count':len(need),'exact_selected_count':sum(pins.get(p)==z for p,z in need.items()),'missing':missing,'conflicts':conflicts,'explicit_logical_exclusion':whole,'coverage':['source_reviews fixed refs and two full checked maps','provider implementation descriptors','bundle top-level direct refs and physical_capture map','history ordinary/diagnostic collection/outcome/launch/receipt refs and failed preservation anchors','bind_audit_outputs top-level metadata and archive_bytes parts'],'unproven_transitive_demands':['legacy predecessors and observed closure internals','guard whole-map and fixed post replay internals','diagnostic/G5/G6/G7 adapters and receipt input replay','preserved_archive_job and portable_decoder_job internals','provider member obligations'],'provider_or_consumer_executed':False,'failed_selection_modified':False,'new_generation_admitted':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'remaining-stage-direct-scan.json';raw=(json.dumps(r,indent=2,sort_keys=True)+'\n').encode()
with p.open('xb')as out:out.write(raw)
print(json.dumps({'report':str(p),'sha256':hashlib.sha256(raw).hexdigest(),'required_count':len(need),'missing':missing,'conflicts':conflicts,'metadata_read_count':len(checked)},sort_keys=True))
