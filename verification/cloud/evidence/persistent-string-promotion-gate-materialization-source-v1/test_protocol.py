"""Fictional protocol predicates; no actual payload, preparation or gate."""
import ast,copy,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence';H=E/'persistent-string-promotion-gate-materialization-source-v1'
builder=ast.parse((H/'build_source.py').read_bytes());header=ast.literal_eval(next(n.value for n in builder.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='header'for t in n.targets)))
base=(E/'persistent-string-promotion-boundary-preparation-source-v2/prepare.py').read_bytes();assert hashlib.sha256(base).hexdigest()=='abe2a23f09e92eaec8ee745ecf2c07c2040fde81b517ea5c5b389df86595149e'
names=ast.literal_eval(next(n.value.func.value for n in builder.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='HELPERS'for t in n.targets)))
defs=[n for n in ast.parse(base).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in names.split()]
ns={'__name__':'_fictional_protocol'};exec(header,ns);exec(compile(ast.Module(body=defs,type_ignores=[]),'<exact capture definitions>','exec'),ns)
addition=(H/'writer_additions.py').read_bytes();exec(compile(addition,'<writer source additions>','exec'),ns)
ns.update(MATERIALIZER=E/'fictional_materializer.py',MATERIALIZER_SHA='a'*64)
checks=[]
def check(name,accept,fn):
 try:fn()
 except (ValueError,KeyError,TypeError,AttributeError)as error:
  if accept:raise
  checks.append({'name':name,'accepted':False,'error':str(error)})
 else:
  assert accept,name+' unexpectedly passed';checks.append({'name':name,'accepted':True})
def d(p,h='1'):return {'path':str(p),'sha256':h*64}
anchor_keys='source root_source_review original_binding original_preparation preparation_collection preparation_outcome scan_activation scan_collection scan_outcome scan_raw final_absence'.split()
def fixture():
 capsule={k:None for k in ns['CAPSULE_FIELDS'].split()};capsule.update(schema='persistent_string_promotion_final_boundary_review_capsule_v1',issuer='root',recorded_utc='2026-01-01T00:00:00+00:00',all_relevant_controls_listed=True,no_intervening_command_jobs=True,actual_review_authorized=True,proof_acceptance=False,full_port_complete=False)
 for k in anchor_keys:capsule[k]=d(R/'fictional'/k)
 required=[d(ns['SELF'],'2')];capsule['input_refs']={v['path']:v['sha256']for v in [capsule[k]for k in anchor_keys]+required}
 cr=d(ns['CAPSULE'],'3');rr=d(ns['REPORT'],'4');report={k:None for k in ns['BOUNDARY_FIELDS'].split()};report.update(checked_files={**capsule['input_refs'],cr['path']:cr['sha256']},final_root_absence=capsule['final_absence'],actual_boundary_review_passed=True,blocking_findings=[],compiler_launch_authorized=False,proof_acceptance=False,full_port_complete=False)
 return capsule,cr,report,rr,required
def positive():
 args=fixture();original=copy.deepcopy(args);pins=ns['derive_final_map'](*args);assert args==original and pins=={**args[2]['checked_files'],args[3]['path']:args[3]['sha256']}
check('exact map adds only capsule and report without mutation',True,positive)
mutations=[('capsule extra field',lambda a:a[0].update(extra=False)),('capsule wrong issuer',lambda a:a[0].update(issuer='peer')),('root incomplete assertion',lambda a:a[0].update(all_relevant_controls_listed=False)),('noncanonical alias',lambda a:a[0]['input_refs'].update({'/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3':'f'*64})),('missing anchor',lambda a:a[0]['input_refs'].pop(a[0]['scan_raw']['path'])),('missing writer',lambda a:a[0]['input_refs'].pop(a[4][0]['path'])),('capsule cycle',lambda a:a[0]['input_refs'].update({a[1]['path']:a[1]['sha256']})),('report cycle',lambda a:a[0]['input_refs'].update({a[3]['path']:a[3]['sha256']})),('peer omitted capsule',lambda a:a[2]['checked_files'].pop(a[1]['path'])),('peer extra pin',lambda a:a[2]['checked_files'].update({str(R/'fictional/extra'):'9'*64})),('peer wrong hash',lambda a:a[2]['checked_files'].update({a[1]['path']:'9'*64})),('peer rejected',lambda a:a[2].update(actual_boundary_review_passed=False)),('peer blocker',lambda a:a[2].update(blocking_findings=['fictional'])),('peer compiler authority',lambda a:a[2].update(compiler_launch_authorized=True)),('peer different absence',lambda a:a[2].update(final_root_absence=d(R/'fictional/other')))]
for name,mutation in mutations:
 def run(mutation=mutation):a=fixture();mutation(a);ns['derive_final_map'](*a)
 check(name,False,run)
request={k:None for k in ns['REQUEST_FIELDS'].split()};request.update(schema='persistent_string_promotion_gate_materialization_root_request_v1',issuer='root',issued_utc='2026-01-01T00:00:00+00:00',source=d(ns['SELF'],'a'),one_shot=True,serial_slot_assigned=True,no_intervening_command_jobs=True,late_gate_utc_after_capture_authorized=True,proof_acceptance=False,full_port_complete=False)
for key,constant in [('root_source_review','ROOT_REVIEW'),('capsule','CAPSULE'),('independent_boundary_review','REPORT'),('preparation_root_acceptance','PREPARATION_ACCEPTANCE'),('boundary_root_acceptance','BOUNDARY_ACCEPTANCE')]:request[key]=d(ns[constant])
check('closed15 request pins fixed source and protocol paths',True,lambda:ns['validate_request'](request,'a'*64))
for key in ('one_shot','serial_slot_assigned','no_intervening_command_jobs','late_gate_utc_after_capture_authorized'):
 def run(key=key):v=copy.deepcopy(request);v[key]=False;ns['validate_request'](v,'a'*64)
 check('request missing authority '+key,False,run)
for key in ('root_source_review','capsule','independent_boundary_review','preparation_root_acceptance','boundary_root_acceptance'):
 def run(key=key):v=copy.deepcopy(request);v[key]=d(R/'fictional/wrong');ns['validate_request'](v,'a'*64)
 check('request incorrect fixed path '+key,False,run)
check('chronology accepts old but correctly ordered provenance',True,lambda:ns['request_chronology'](request,[{'recorded_utc':'2025-01-01T00:00:00+00:00'}],'2026-12-01T00:00:00+00:00'))
check('chronology refuses future issuance',False,lambda:ns['request_chronology'](request,[{'recorded_utc':'2025-01-01T00:00:00+00:00'}],'2025-12-01T00:00:00+00:00'))
check('chronology refuses pre-clearance issuance',False,lambda:ns['request_chronology'](request,[{'recorded_utc':'2026-02-01T00:00:00+00:00'}],'2026-12-01T00:00:00+00:00'))
history={'leaders':[200000,46300],'fictional':True};raw=ns['encode'](history);hr={'path':str(ns['HISTORY']),'sha256':ns['digest'](raw)};pins={hr['path']:hr['sha256']};buffers={hr['path']:raw}
original={k:False for k in ns['PREPARATION_FIELDS'].split()};original.update(schema='persistent_string_promotion_v8_boundary_preparation_v1',history=history,history_ref=hr,complete_input_refs={},leaders=[200000,46300],required_absent_pids=[3300,2200],latest_history_utc='2026-01-01T00:00:00+00:00',post_disposition_sessions=[72360,87689],archive_representation={'fictional':True});result=copy.deepcopy(original);result['complete_input_refs']=pins
check('expanded result preserves unsorted vectors and exact history bytes',True,lambda:ns['compare_prepared'](result,original,pins,buffers))
for key in ns['PREPARATION_FIELDS'].split():
 if key=='complete_input_refs':continue
 def run(key=key):changed=copy.deepcopy(result);changed[key]=None;ns['compare_prepared'](changed,original,pins,buffers)
 check('every original field retained '+key,False,run)
check('expanded result exact complete map',False,lambda:ns['compare_prepared'](result,original,{**pins,str(R/'fictional/extra'):'a'*64},buffers))
check('history byte equality includes encoding',False,lambda:ns['compare_prepared'](result,original,pins,{hr['path']:raw+b' '}))
for name,field,value in [('integer instead of false','gate_issued',0),('integer instead of nested boolean','archive_representation',{'fictional':1}),('float instead of session integer','post_disposition_sessions',[72360.0,87689]),('float instead of leader integer','leaders',[200000.0,46300])]:
 def run(field=field,value=value):changed=copy.deepcopy(result);changed[field]=value;ns['compare_prepared'](changed,original,pins,buffers)
 check('exact JSON type '+name,False,run)
check('unreviewed materializer rejected before execution',False,lambda:ns['load_materializer'](b'raise RuntimeError("must not run")'))
result={'schema':'persistent_string_promotion_gate_writer_protocol_fictional_checks_v1','checks':checks,'check_count':len(checks),'all_passed':True,'scope':'pure protocol predicates only; no full production prepare or materialize acceptance','actual_capture_scan_or_gate_invoked':False,'proof_acceptance':False,'full_port_complete':False}
print(json.dumps(result,sort_keys=True,indent=2))
