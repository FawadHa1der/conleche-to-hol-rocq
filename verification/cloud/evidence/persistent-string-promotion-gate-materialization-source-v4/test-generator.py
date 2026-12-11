"""Owned in-memory source fixtures; no actual writer/reader/prepare/scan runs."""
import ast,copy,hashlib,json
from pathlib import Path
H=Path(__file__).parent;checked={};checks=[]
def read(p,h=None):
 p=Path(p);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or h==d;checked[str(p)]=d;return b
def check(label,v):
 if not v:raise AssertionError(label)
 checks.append(label)
def reject(label,f):
 try:f()
 except(ValueError,TypeError,KeyError):checks.append(label)
 else:raise AssertionError('accepted '+label)
p=H/'build-source.py';g={'__name__':'owned_source_fixture','__file__':str(p)};exec(compile(read(p),str(p),'exec'),g)
config=json.loads(read(H/'source-parameters.template.json'));pending=config['writer_parameters']
check('three mandatory source hashes explicitly unresolved',pending['MATERIALIZER_SHA']is None and pending['MATERIALIZER_REVIEW_SHA']is None and config['guard_command_template']['sha256']is None)
check('future actual hashes remain null',all(v['sha256']is None for v in config['future_actual_anchors'].values()))
check('driver review is pending context without generation dependency',config['future_driver_source_context']['clearance_claimed']is False and config['future_driver_source_context']['required_before_writer_source_generation']is False)
reject('pending parameter validator refuses',lambda:g['validate_parameters'](pending));reject('pending real build refuses before source output',lambda:g['build'](H/'source-parameters.template.json'))
baseline=read(g['BASE']/'materialize.py',g['BASE_SHA']).decode();fixture={**pending,'MATERIALIZER_SHA':'a'*64,'MATERIALIZER_REVIEW_SHA':'b'*64};source=g['render_source'](baseline,fixture)
old,new=g['definitions'](baseline),g['definitions'](source)
check('same32 functions/classes',set(old)==set(new)and len(new)==32)
check('31 unchanged function/class byte strings',all(new[k]==v for k,v in old.items()if k!='preflight'))
check('preflight differs only approved label',new['preflight']==old['preflight'].replace('finite8192 input map','finite16384 input map'))
for key in g['PATH_PARAMETERS']:
 bad=dict(fixture);bad[key]='/workspace/wrong';reject('wrong successor path '+key,lambda bad=bad:g['validate_parameters'](bad))
for value in(None,True,16384.0,'16384',8192,16385):
 bad=dict(fixture,MAX_FILES=value);reject('wrong count cap '+repr(value),lambda bad=bad:g['validate_parameters'](bad))
for key in('MATERIALIZER_SHA','MATERIALIZER_REVIEW_SHA'):
 for value in(None,True,'0'*63,'z'*64):
  bad=dict(fixture);bad[key]=value;reject('bad '+key+' '+repr(value),lambda bad=bad:g['validate_parameters'](bad))
reject('extra source parameter',lambda:g['validate_parameters']({**fixture,'EXTRA':None}));reject('changed baseline',lambda:g['render_source'](baseline+'\n',fixture))
contract=json.loads(read(g['CONTRACT'],g['CONTRACT_SHA']));g['validate_acceptance_contract'](baseline,contract);checks.append('real contractV9 exact unchanged24-field schema')
for key,value in[('future_record_path','/workspace/wrong'),('future_record_schema','wrong'),('actual_record_issued',True)]:
 bad=copy.deepcopy(contract);bad[key]=value;reject('contract rejects '+key,lambda bad=bad:g['validate_acceptance_contract'](baseline,bad))
templates=[json.loads(read(g['BASE']/name,h))for name,h in g['BASE_TEMPLATES'].items()];command,request,terminal=templates
old_guard=json.loads(read(g['E']/'persistent-string-promotion-recovery-gate-source-v11/guard-command-template.json','9ba19598bf58b01a1821e2e7848db6d96f6cdd03a782589e48074c811920ed1b'))
guard=copy.deepcopy(old_guard);guard['argv'][5]=str(g['E']/'run-persistent-string-promotion-guard-v12.py');guard['argv'][6]='c'*64;guard['argv'][7]=str(g['E']/'persistent-string-promotion-boundary-bindings-v7/root-one-shot-gate.json');guard_raw=json.dumps(guard,sort_keys=True).encode();guard_sha=hashlib.sha256(guard_raw).hexdigest()
made,source_ref=g['render_templates'](source,*templates,guard_raw,guard_sha)
check('writer loader unchanged and double SHA handoff preserved',made['command-template.json']['argv'][:5]==command['argv'][:5]and made['command-template.json']['argv'][6:8]==[source_ref['sha256']]*2)
check('only root request hash null',[i for i,v in enumerate(made['command-template.json']['argv'])if v is None]==[8])
check('request source only delta',{k:v for k,v in made['root-request-template.json'].items()if k!='source'}=={k:v for k,v in request.items()if k!='source'})
check('terminal only fresh paths changed',{k:v for k,v in made['terminal-collection-contract.json'].items()if k not in('collection_path','outcome_path')}=={k:v for k,v in terminal.items()if k not in('collection_path','outcome_path')})
reject('changed guard bytes',lambda:g['render_templates'](source,*templates,guard_raw+b'\n',guard_sha))
# Define the fictional source module, never invoke main or any physical method.
w={'__name__':'owned_pure_writer_fixture','__file__':fixture['SELF']};exec(compile(source,'<fictional writer source>','exec'),w)
check('only count cap changed',(w['MAX_FILES'],w['MAX_LEAF'],w['MAX_TOTAL'])==(16384,256*2**20,2*2**30))
check('full ancestor/identity keys unchanged',w['IDENTITY_KEYS']==('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'))
request=copy.deepcopy(made['root-request-template.json']);request['issued_utc']='2026-12-11T00:00:00+00:00'
for k in('one_shot','serial_slot_assigned','no_intervening_command_jobs','late_gate_utc_after_capture_authorized'):request[k]=True
for key,name in[('root_source_review','ROOT_REVIEW'),('capsule','CAPSULE'),('independent_boundary_review','REPORT'),('preparation_root_acceptance','PREPARATION_ACCEPTANCE'),('boundary_root_acceptance','BOUNDARY_ACCEPTANCE')]:request[key]={'path':str(w[name]),'sha256':'d'*64}
w['validate_request'](request,source_ref['sha256']);checks.append('new request paths accepted in memory')
for key in('root_source_review','capsule','independent_boundary_review','preparation_root_acceptance','boundary_root_acceptance'):
 bad=copy.deepcopy(request);bad[key]['path']='/workspace/wrong';reject('wrong runtime request path '+key,lambda bad=bad:w['validate_request'](bad,source_ref['sha256']))
pins={str(w['ROOT']/('fictional/leaf'+str(i))):'e'*64 for i in range(16382)}
capsule={k:None for k in w['CAPSULE_FIELDS'].split()};capsule.update(schema='persistent_string_promotion_final_boundary_review_capsule_v1',issuer='root',input_refs=pins,proof_acceptance=False,full_port_complete=False,all_relevant_controls_listed=True,no_intervening_command_jobs=True,actual_review_authorized=True)
for key in('source','root_source_review','original_binding','original_preparation','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence'):capsule[key]={'path':next(iter(pins)),'sha256':'e'*64}
cp={'path':str(w['CAPSULE']),'sha256':'f'*64};rp={'path':str(w['REPORT']),'sha256':'f'*64};report={k:None for k in w['BOUNDARY_FIELDS'].split()};report.update(compiler_launch_authorized=False,actual_boundary_review_passed=True,blocking_findings=[],proof_acceptance=False,full_port_complete=False,checked_files={**pins,cp['path']:cp['sha256']},final_root_absence=capsule['final_absence'])
full=w['derive_final_map'](capsule,cp,report,rp,[]);check('exact16382 capsule leaves reserve2 slots; final16384',len(full)==16384 and full[cp['path']]==cp['sha256']and full[rp['path']]==rp['sha256'])
bad=copy.deepcopy(capsule);bad['input_refs'][str(w['ROOT']/'fictional/overflow')]='e'*64;reject('16383 capsule leaves refused',lambda:w['derive_final_map'](bad,cp,report,rp,[]))
calls=[]
def fictional_inspection(p,h):calls.append(str(p));return {'identity':{'size':1}}
w['inspect_leaf']=fictional_inspection
inventory,total=w['preflight'](full);check('pure16384 boundary with fictional leaf inspector',len(inventory)==len(calls)==16384 and total==16384)
before=len(calls);reject('16385 final leaves refused before inspector',lambda:w['preflight']({**full,str(w['ROOT']/'fictional/overflow'):'e'*64}));check('overflow does not inspect a leaf',len(calls)==before)
reject('empty map refused',lambda:w['preflight']({}));reject('non-map refused',lambda:w['preflight']([]))
check('final source still absent',not(H/'materialize.py').exists());check('no finalized source templates emitted',all(not(H/name).exists()for name in('command-template.json','root-request-template.json','terminal-collection-contract.json','guard-command-template.json','source-generation.json')))
read(Path(__file__));result={'schema':'promotion_gate_writer_v4_generator_source_checks_v1','checks':checks,'check_count':len(checks),'checked_source_files':checked,'scope':'Owned in-memory source transformation, exact conservation and typed parameter/path/template/map-count checks. Artificial SHA labels are used only in memory; the real parameter file retains null source hashes. Physical inspection is replaced explicitly by a one-byte fictional leaf recorder. No target main, physical reader, materializer, capture, scan, gate, guard or proof job was invoked.','actual_writer_source_generated':False,'actual_prepare_materialize_capture_scan_gate_job_performed':False,'future_driver_source_clearance_claimed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'generator-test-results.json').open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'check_count':len(checks),'report_sha256':hashlib.sha256((H/'generator-test-results.json').read_bytes()).hexdigest(),'actual_writer_source_generated':False,'full_port_complete':False},sort_keys=True))
