"""Independent bounded source diagnosis; no production module import or runtime entrypoint."""
import ast,copy,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent
REFS={
 'driver':(E/'persistent-string-promotion-final-boundary-review-source-v5/review.py','49685c24f2bb98ba327d30c56f5b355b02f3ee8c14dd1a3527e465f872e27920'),
 'materializer':(E/'persistent-string-promotion-boundary-builder-source-v7/materialize_boundary.py','428479310665bb196248277517a1f689094603b645132fd2056188c3db226f2d'),
 'root_review':(C/'persistent-string-promotion-final-boundary-review-root-source-review-v5.json','bf893f0cba4bb9c543a09aad1a6bd65b81c3b385f11bbb86108f6da974a2aeb6'),
 'capsule':(C/'persistent-string-promotion-final-boundary-review-root-capsule-v7.json','ef9d2e65f79bac7ac216d0d6b2aba9c75e58a03ca9c265fa90455d71dac1ac6e'),
 'issuer':(E/'persistent-string-promotion-final-boundary-review-root-launch-v7/issue-capsule.py','d660c63f7406089f285ed070e5b63781d21bd4f9ff474e3862238bc4b0d35e22'),
 'confirmer':(E/'persistent-string-promotion-final-boundary-review-root-launch-v7/confirm-boundary.py','c9ee106db2d8807a21519c892d885a51051745293d23070825fe95e1e2701ce8')}
checked={};checks=[]
def need(value,label):
 if not value:raise ValueError(label)
 checks.append(label)
def read(p,h):
 s=p.lstat();need(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20 and p.resolve()==p,'bounded canonical source/metadata '+str(p))
 b=p.read_bytes();z=p.lstat();need((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)==(z.st_dev,z.st_ino,z.st_size,z.st_mtime_ns,z.st_ctime_ns)and hashlib.sha256(b).hexdigest()==h,'stable authenticated source/metadata '+str(p));checked[str(p)]=h;return b
def defs(raw):
 t=ast.parse(raw);lines=raw.splitlines(keepends=True);return{n.name:b''.join(lines[n.lineno-1:n.end_lineno])for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
raws={k:read(*v)for k,v in REFS.items()};tree=ast.parse(raws['driver']);tables={}
for node in tree.body:
 if isinstance(node,ast.Assign)and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)and node.targets[0].id in ('SOURCES','BOOTSTRAP_SOURCES','REQUIRED_CONTROL_PINS'):
  tables[node.targets[0].id]=eval(compile(ast.Expression(node.value),'<literal source constants only>','eval'),{'Path':Path,'ROOT':R,'C':C,'E':E})
source_sha=REFS['driver'][1];required={str(REFS['driver'][0]):source_sha,**{str(p):h for p,h in tables['SOURCES'].values()},**tables['BOOTSTRAP_SOURCES']}
root=json.loads(raws['root_review']);cap=json.loads(raws['capsule']);pins=cap['input_refs']
missing={p:h for p,h in required.items()if root['checked_files'].get(p)!=h}
need(missing==tables['BOOTSTRAP_SOURCES'],'exactly all three bootstrap pins absent from issued root map')
need(len(required)==15 and len(root['checked_files'])==195 and len(pins)==13467,'exact issued finite counts')
need(all(pins.get(p)==h for p,h in required.items()),'all15 actual required pins already present in issued capsule')
for p,h in missing.items():read(Path(p),h)
# Load only two driver pure function definitions and the exact MAT require/false
# definitions plus its literal FALSE map. Never import either production module.
driver_nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in ('need','source_clearance')]
need(len(driver_nodes)==2,'exact source_clearance and need extraction')
mat_tree=ast.parse(raws['materializer']);mat_nodes=[n for n in mat_tree.body if isinstance(n,ast.FunctionDef)and n.name in ('require','false')]
false_nodes=[n for n in mat_tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='FALSE']
need(len(mat_nodes)==2 and len(false_nodes)==1,'exact MAT pure false dependencies extraction')
mat_ns={};exec(compile(ast.Module(body=[*false_nodes,*mat_nodes],type_ignores=[]),'<pure MAT false>','exec'),mat_ns)
ns={'SELF':REFS['driver'][0],**tables};exec(compile(ast.Module(body=driver_nodes,type_ignores=[]),'<pure source_clearance>','exec'),ns)
fn=ns['source_clearance'];modules={'builder':{'false':mat_ns['false']}}
def rejection(review,label):
 try:fn(review,source_sha,pins,modules)
 except ValueError as ex:need(str(ex)=='source clearance omits exact implementation',label);return str(ex)
 raise ValueError('unexpected acceptance: '+label)
actual_error=rejection(root,'actual issued root map is refused at exact implementation guard')
proposed=copy.deepcopy(root);proposed['checked_files'].update(missing)
fn(proposed,source_sha,pins,modules);need(len(proposed['checked_files'])==198,'exact three-pin augmentation passes current pure runtime guard')
for p in required:
 removed=copy.deepcopy(proposed);del removed['checked_files'][p];rejection(removed,'each required implementation pin independently mandatory '+p)
need(root['checked_files']!=proposed['checked_files']and len(root['checked_files'])==195,'issued record retained unchanged in memory and on disk')
# Feasibility only: four module assignments. The candidate is never written.
mods={'HERE':E/'persistent-string-promotion-final-boundary-review-source-v6','CAPSULE':C/'persistent-string-promotion-final-boundary-review-root-capsule-v8.json','ROOT_REVIEW':C/'persistent-string-promotion-final-boundary-review-root-source-review-v6.json','OUT':E/'persistent-string-promotion-final-boundary-review-v8'}
raw=raws['driver'];offsets=[0]
for line in raw.splitlines(keepends=True):offsets.append(offsets[-1]+len(line))
edits=[]
for n in tree.body:
 if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in mods:
  key=n.targets[0].id;edits.append((offsets[n.lineno-1]+n.col_offset,offsets[n.end_lineno-1]+n.end_col_offset,(key+'=Path('+repr(str(mods[key]))+')').encode()))
need(len(edits)==4,'exact four successor module bindings')
trial=raw
for start,end,replacement in sorted(edits,reverse=True):trial=trial[:start]+replacement+trial[end:]
need(defs(raw)==defs(trial)and len(defs(raw))==22,'all22 runtime definitions byte-identical for minimal successor')
issuer_ast=ast.parse(raws['issuer']);confirmer_ast=ast.parse(raws['confirmer'])
need(len(defs(raws['issuer']))==6 and len(defs(raws['confirmer']))==5,'existing six issuer/five confirmer helpers')
need(sum(isinstance(n,ast.Constant)and type(n.value)is int and n.value==16384 for n in ast.walk(issuer_ast))==1,'issuer already has authorized16384 finite ceiling')
report={'schema':'persistent_string_promotion_final_boundary_v7_retry_source_analysis_v1','checked_files':checked,'check_count':len(checks),'checks':checks,'required_source_clearance_pins':required,'issued_root_missing_pins':missing,'actual_capsule_required_pin_omissions':{},'actual_issued_root_checked_count':195,'actual_capsule_pin_count':13467,'actual_pure_rejection':actual_error,'exact_three_pin_augmentation_checked_count':198,'exact_three_pin_augmentation_pure_test_passed':True,'all15_required_pin_deletions_rejected':True,'minimal_driver_changed_assignments':{k:str(v)for k,v in mods.items()},'all22_driver_functions_unchanged_in_memory':True,'new_driver_source_emitted':False,'issuer_existing_helpers':6,'confirmer_existing_helpers':5,'conditional_issuer_string_delta_if_writer_out_and_request_advance_to8':16,'conditional_issuer_string_delta_if_writer_out_and_request_stay7':14,'confirmer_string_delta':7,'no_additional_count_change_required':True,'initial_inspection_calls_without_local_raw_copy':['2dee4c','a24624'],'initial_calls_remain_in_tool_transcript_but_not_reconstructed_here':True,'production_module_top_levels_imported':False,'selected_payload_bytes_read':False,'physical_capture_or_preparation_executed':False,'process_scan_executed':False,'actual_capsule_or_request_issued':False,'execution_authorization':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
b=(json.dumps(report,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
with(H/'analysis.json').open('xb')as f:f.write(b)
print(json.dumps({'report':{'path':str(H/'analysis.json'),'sha256':hashlib.sha256(b).hexdigest()},'check_count':len(checks),'checked_files':len(checked),'missing_bootstrap_pins':len(missing),'actual_root_rejection':actual_error,'proposed_map_pure_test_passed':True,'all22_functions_preserved':True,'runtime_source_emitted':False,'selected_payload_bytes_read':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
