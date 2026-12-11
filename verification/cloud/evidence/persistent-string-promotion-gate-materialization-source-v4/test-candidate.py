"""Concrete source conservation; fictional reserve/count boundary only."""
import ast,copy,hashlib,json,re
from pathlib import Path
H=Path(__file__).parent;checked={};checks=[]
def read(p,h=None):
 p=Path(p);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or h==d,str(p);checked[str(p)]=d;return b
def check(k,v):
 if not v:raise AssertionError(k)
 checks.append(k)
def reject(k,f):
 try:f()
 except(ValueError,TypeError,KeyError,AssertionError):checks.append(k)
 else:raise AssertionError('accepted '+k)
g={'__name__':'concrete_source_fixture','__file__':str(H/'build-source.py')};exec(compile(read(H/'build-source.py','15ae10fb92e520829170e22378ba2988754c66bff82cb39c6272ca69ea5333c4'),'<generator definitions>','exec'),g)
config=json.loads(read(H/'source-parameters.resolved.json','b0a399cece2aec1a263afe1f74d574883c37dd4eee7f34b153606f73860ddc17'));pending=json.loads(read(H/'source-parameters.template.json','4b43e87cc7362fe2d21cd3eaa6253d3491d00462b2542feea5fa9c94cce126f4'))
expected=copy.deepcopy(pending);expected['writer_parameters']['MATERIALIZER_SHA']='428479310665bb196248277517a1f689094603b645132fd2056188c3db226f2d';expected['writer_parameters']['MATERIALIZER_REVIEW_SHA']='054d13424e98471c11ba4c73a3cd4b3f4d17ace1e062a6703d33b63bd781daf0';expected['guard_command_template']['sha256']='c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42';check('only three actual source hashes resolved',config==expected)
record=json.loads(read(H/'source-generation.json','02a139638ac32aa93be2777f6aec1758f6783166515dcf0ea99fc5b1558b30c9'))
for p,h in record['checked_source_files'].items():read(p,h)
old=read(g['BASE']/'materialize.py',g['BASE_SHA']).decode();source=read(H/'materialize.py','0084dae03b1b637a6c36526914ae8d05772c0ea76acb207ff4ff1e21e517e546').decode();check('exact real-parameter source regeneration',source==g['render_source'](old,config['writer_parameters']))
before,after=g['definitions'](old),g['definitions'](source)
for name in before:check('definition '+name,after[name]==(before[name].replace('finite8192 input map','finite16384 input map')if name=='preflight'else before[name]))
check('fifteen assignments and label-only preflight',record['changed_assignments']==sorted(g['PARAMETER_NAMES'])and len(record['changed_assignments'])==15 and record['changed_functions']==['preflight'])
templates=[json.loads(read(g['BASE']/name,h))for name,h in g['BASE_TEMPLATES'].items()];guard=read(H/'guard-command-template.json',config['guard_command_template']['sha256']);made,source_ref=g['render_templates'](source,*templates,guard,config['guard_command_template']['sha256'])
for name,value in made.items():check('exact template '+name,json.loads(read(H/name))==value)
check('generation binds exact selected source',record['source']==source_ref)
g['validate_acceptance_contract'](source,json.loads(read(g['CONTRACT'],g['CONTRACT_SHA'])));checks.append('contractV9 exact24-field acceptance')
check('pending driver context has no approval or prerequisite',record['future_driver_source_context']==pending['future_driver_source_context']and record['future_driver_source_clearance_claimed']is False)
check('all future actual anchor hashes null',all(v['sha256']is None for v in config['future_actual_anchors'].values()))
for k in('future_runtime_hashes_embedded','actual_prepare_materialize_capture_scan_gate_job_performed','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):check('false '+k,record[k]is False)
w={'Path':Path,'json':json,'hashlib':hashlib,'re':re};exec(compile(ast.Module(body=[n for n in ast.parse(source).body if isinstance(n,(ast.Assign,ast.FunctionDef,ast.ClassDef))],type_ignores=[]),'<concrete source pure fixtures>','exec'),w)
check('actual16384 count and unchanged byte caps',(w['MAX_FILES'],w['MAX_LEAF'],w['MAX_TOTAL'])==(16384,256*2**20,2*2**30))
check('actual MAT7 and root hashes',w['MATERIALIZER_SHA']==config['writer_parameters']['MATERIALIZER_SHA']and w['MATERIALIZER_REVIEW_SHA']==config['writer_parameters']['MATERIALIZER_REVIEW_SHA'])
pins={str(w['ROOT']/('fictional/leaf'+str(i))):'a'*64 for i in range(16382)};cap={k:None for k in w['CAPSULE_FIELDS'].split()};cap.update(schema='persistent_string_promotion_final_boundary_review_capsule_v1',issuer='root',input_refs=pins,all_relevant_controls_listed=True,no_intervening_command_jobs=True,actual_review_authorized=True,proof_acceptance=False,full_port_complete=False)
for k in('source','root_source_review','original_binding','original_preparation','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence'):cap[k]={'path':next(iter(pins)),'sha256':'a'*64}
cp={'path':str(w['CAPSULE']),'sha256':'b'*64};rp={'path':str(w['REPORT']),'sha256':'b'*64};report={k:None for k in w['BOUNDARY_FIELDS'].split()};report.update(checked_files={**pins,cp['path']:cp['sha256']},compiler_launch_authorized=False,actual_boundary_review_passed=True,blocking_findings=[],final_root_absence=cap['final_absence'],proof_acceptance=False,full_port_complete=False)
full=w['derive_final_map'](cap,cp,report,rp,[]);check('16382 capsule leaves plus2 reserved equals16384',len(full)==16384)
bad=copy.deepcopy(cap);bad['input_refs'][str(w['ROOT']/'fictional/extra')]='a'*64;reject('16383 capsule leaves refused',lambda:w['derive_final_map'](bad,cp,report,rp,[]))
seen=[]
def inspector(p,h):seen.append(str(p));return {'identity':{'size':1}}
w['inspect_leaf']=inspector;inventory,total=w['preflight'](full);check('16384 final leaves accepted with fictional inspector',len(inventory)==len(seen)==total==16384)
count=len(seen);reject('16385 final leaves refused',lambda:w['preflight']({**full,str(w['ROOT']/'fictional/extra'):'a'*64}));check('overcount rejected before inspector',len(seen)==count)
read(__file__);result={'schema':'promotion_gate_writer_v4_concrete_source_checks_v1','check_count':len(checks),'checks':checks,'checked_source_files':checked,'scope':'Exact concrete source/template regeneration, all32 definition checks and fictional count/reserve boundaries. No main, physical reader, MAT prepare/materialize, runtime request, capture, scan, guard, gate or proof execution.','execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'candidate-test-results.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'checks':len(checks),'result_sha256':hashlib.sha256((H/'candidate-test-results.json').read_bytes()).hexdigest(),'full_port_complete':False},sort_keys=True))
