"""Source and fictional fixtures only; never invoke production main or census."""
import copy,hashlib,json,os,stat,tempfile
from pathlib import Path
HERE=Path(__file__).parent
SOURCE=HERE/'resolve.draft03.py'
RAW=SOURCE.read_bytes()
assert hashlib.sha256(RAW).hexdigest()=='f6db91a2185e5458c7fb137eea9742e3fe833ca7e3727512899aa82e89d08e04'
ns={'__name__':'_source_fixture','__file__':str(SOURCE)}
exec(compile(RAW,str(SOURCE),'exec'),ns)
checks=[]
def yes(value,label):
 assert value,label;checks.append(label)
def no(call,label):
 try:call()
 except (ValueError,FileNotFoundError,OSError,TypeError,KeyError):checks.append(label)
 else:raise AssertionError('accepted '+label)
def ref(p,raw):return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
for raw in [b'{"a":1,"a":2}',b'{"n":NaN}',b'{"n":Infinity}',b'{"n":-Infinity}',b'{"n":1e999}',b'{"n":-1e999}']:
 no(lambda raw=raw:ns['strict'](raw),'strict JSON '+raw.decode())
yes(ns['strict'](b'{"n":1.5}')=={'n':1.5},'finite JSON accepted')
for p in ['relative','/a/../b','/a//b','/a/./b','/a'+chr(0)+'b','/a'+chr(92)+'b']:
 no(lambda p=p:ns['descriptor']({'path':p,'sha256':'0'*64}),'bad path '+repr(p))
for h in ['f'*63,'g'*64,'F'*64,None,True]:
 no(lambda h=h:ns['descriptor']({'path':'/a','sha256':h}),'bad digest '+repr(h))
yes(not ns['same'](True,1),'bool/int distinct')
yes(not ns['same']({'n':[1]},{'n':[True]}),'nested bool/int distinct')
yes(ns['same']({'n':[1]},{'n':[1]}),'typed deep equality')

reader=ns['Metadata']();template=reader.doc(ns['TEMPLATE'])
proposal=reader.doc(template['known_source_anchors']['root_paths_proposal'])
real_role_ref={'path':str(ns['D']/'role-static-contract-v1/contract-v2.json'),'sha256':'f337ea7bede08bcaa53c15ec032db92eec0334870c32424a19554b4cac72a83e'}
role=reader.doc(real_role_ref);ns['validate_role'](role,template,proposal);checks.append('actual fixed source-only role contract semantics accepted')
for key in ['issuer','schema']:
 bad=copy.deepcopy(role);bad[key]='fictional-invalid'
 no(lambda bad=bad:ns['validate_role'](bad,template,proposal),'wrong '+key)
for key in sorted(ns['TRUE_ROLE_FIELDS']):
 bad=copy.deepcopy(role);bad[key]=1
 no(lambda bad=bad:ns['validate_role'](bad,template,proposal),'typed true field '+key)
for key in sorted(ns['FALSE']):
 bad=copy.deepcopy(role);bad[key]=0
 no(lambda bad=bad:ns['validate_role'](bad,template,proposal),'typed false field '+key)
bad=copy.deepcopy(role);bad['limits']['capture_history_reserved_slots']=True
no(lambda:ns['validate_role'](bad,template,proposal),'typed limit bool substitution')
bad=copy.deepcopy(role);bad['paths']['capture']['BINDING']+='.changed'
no(lambda:ns['validate_role'](bad,template,proposal),'changed concrete role path')
bad=copy.deepcopy(role);bad['phase_equations']['writer']='changed'
no(lambda:ns['validate_role'](bad,template,proposal),'changed stage equation')
bad=copy.deepcopy(role);bad['unknown']=None
no(lambda:ns['validate_role'](bad,template,proposal),'unknown role field')
bad=copy.deepcopy(role);del bad['excluded_until_later']
no(lambda:ns['validate_role'](bad,template,proposal),'missing role field')
bad=copy.deepcopy(role);bad['recorded_utc']='2000-01-01T00:00:00'
no(lambda:ns['validate_role'](bad,template,proposal),'naive timestamp rejected')

# Real fixed source metadata, explicitly fictional pending role authority in
# memory; the produced declaration is never written or statted.
fictional=copy.deepcopy(role);fictional['recorded_utc']='2000-01-01T00:00:00+00:00'
fictional_path=HERE/'FICTIONAL_ROLE_NOT_WRITTEN.json'
fictional['source_references']['core_metadata_transformer_root_for_later_stage']={'path':str(HERE/'FICTIONAL_NESTED_CONTROL_MUST_NOT_BE_OPENED.json'),'sha256':'a'*64}
fictional_raw=ns['encode'](fictional);fictional_ref=ref(fictional_path,fictional_raw)
class FixtureReader:
 def __init__(self):
  self.real=ns['Metadata']();self.buffers=self.real.buffers;self.calls=[]
 def raw(self,value):
  self.calls.append(value['path'])
  if value['path']==str(fictional_path):
   assert value==fictional_ref;self.buffers[value['path']]=fictional_raw;return fictional_raw
  return self.real.raw(value)
 def doc(self,value):return ns['strict'](self.raw(value))
fixture=FixtureReader();config_raw,decl=ns['resolve'](fixture,fictional_ref)
config=ns['strict'](config_raw)
yes(config['pending_pre_selection_descriptors']['role_specific_pre_selection_static_contract']==fictional_ref,'exact explicit fictional role slot')
yes(all(config['pending_pre_selection_descriptors'][k]==v for k,v in ns['FIXED'].items()),'five actual fixed source descriptors unchanged')
yes(decl['input_refs'][str(fictional_path)]==fictional_ref['sha256'],'fictional contract itself retained')
yes(str(HERE/'FICTIONAL_NESTED_CONTROL_MUST_NOT_BE_OPENED.json')not in fixture.calls,'nested source reference never read')
yes(str(HERE/'FICTIONAL_NESTED_CONTROL_MUST_NOT_BE_OPENED.json')not in decl['input_refs'],'nested source reference never merged')
yes(str(SOURCE)not in decl['input_refs'],'resolution driver does not select itself')
yes(decl['physical_bytes']is None and decl['generated_history']is None,'pure planner has no census or history')
yes(all(decl[k]is False for k in ['execution_authorization','proof_acceptance','full_port_complete','concrete_runtime_binding_emitted','complete_phase_budget_admitted']),'fictional declaration grants no authority')
yes(all(v is None for v in config['later_stage_required_descriptors'].values()),'later actual controls stay unresolved')
yes(not fictional_path.exists(),'fictional role source not written')

with tempfile.TemporaryDirectory(prefix='explicit-source-fixtures-',dir=HERE)as temporary:
 t=Path(temporary);p=t/'metadata.json';raw=b'{"fictional":true}\n';p.write_bytes(raw)
 m=ns['Metadata']();r=ref(p,raw);yes(m.raw(r)==raw,'bounded authenticated metadata read')
 yes(m.raw(r)is m.buffers[str(p)],'same retained cached bytes')
 no(lambda:m.raw({'path':str(p),'sha256':'b'*64}),'conflicting cached descriptor')
 m=ns['Metadata']();no(lambda:m.raw({'path':str(p),'sha256':'b'*64}),'incorrect metadata digest')
 m=ns['Metadata']();m.total=ns['MAX_METADATA'];no(lambda:m.raw(r),'aggregate metadata cap')
 sparse=t/'oversize';sparse.touch()
 with sparse.open('r+b')as f:f.truncate(ns['MAX_LEAF']+1)
 no(lambda:ns['Metadata']().raw({'path':str(sparse),'sha256':'0'*64}),'oversized source metadata refused before read')
 link=t/'leaf-link';link.symlink_to(p)
 no(lambda:ns['Metadata']().raw(ref(link,raw)),'symlink metadata leaf refused')
 linkdir=t/'directory-link';linkdir.symlink_to(t,target_is_directory=True)
 no(lambda:ns['Metadata']().raw(ref(linkdir/'metadata.json',raw)),'symlink metadata parent refused')
 out=t/'exclusive';ns['write_new'](out,b'first')
 no(lambda:ns['write_new'](out,b'second'),'exclusive output collision')
 yes(out.read_bytes()==b'first','existing output bytes unchanged')
 no(lambda:ns['write_new'](link,b'changed'),'symlink output refused')

# Advisory census tests use only deliberately fictional lstat results; replacing
# Path.lstat and parents means no production physical leaf is observed.
class S:
 def __init__(self,size,mode=stat.S_IFREG|0o644):
  self.st_size=size;self.st_mode=mode;self.st_dev=1;self.st_ino=size+1;self.st_mtime_ns=1;self.st_ctime_ns=1
old_lstat=Path.lstat;old_parents=ns['parents']
try:
 ns['parents']=lambda path:None
 sizes={'/FICTIONAL/a':4,'/FICTIONAL/b':9,'/FICTIONAL/c':3}
 Path.lstat=lambda self:S(sizes[str(self)])
 limits=copy.deepcopy(template['limits']);pins={p:'0'*64 for p in sizes}
 result=ns['census'](pins,limits)
 yes(result['physical_bytes']==16 and result['largest_leaf_bytes']==9,'census exact fictional sum and max')
 yes(result['sorted_first_pass_chunks_plus_join_raw_upper_envelope_bytes']==22,'first-pass raw chunks/join peak includes prefix')
 yes(list(result['rows'])==sorted(pins),'census rows preserve sorted complete declared domain')
 yes(all(result['rows'][p]['declared_sha256']==h for p,h in pins.items()),'census binds each declared hash without verifying it')
 yes(result['generated_history_and_later_controls_counted']is False and result['final_phase_budget_admitted']is False,'census remains advisory')
 exact=copy.deepcopy(limits);exact.update(files=4,capture_history_reserved_slots=1,leaf_bytes=9,aggregate_bytes=16,necessary_provider_physical_max_bytes=16)
 r=ns['census'](pins,exact)
 yes(all(r[k]for k in ['count_with_generated_history_reservation_within_limit','observed_leaves_within_limit','observed_aggregate_within_limit','necessary_provider_bound_before_history_and_later_controls']),'exact budget boundaries accepted as necessary only')
 for field,resultkey in [('files','count_with_generated_history_reservation_within_limit'),('leaf_bytes','observed_leaves_within_limit'),('aggregate_bytes','observed_aggregate_within_limit'),('necessary_provider_physical_max_bytes','necessary_provider_bound_before_history_and_later_controls')]:
  smaller=copy.deepcopy(exact);smaller[field]-=1
  yes(ns['census'](pins,smaller)[resultkey]is False,'excess '+field+' retained as diagnostic failure')
 Path.lstat=lambda self:S(5,stat.S_IFLNK|0o777)
 no(lambda:ns['census'](pins,limits),'physical census rejects symlink leaf')
finally:Path.lstat=old_lstat;ns['parents']=old_parents

fresh=str(ns['D']/'source-resolution-observation-fictional-not-created')
yes(ns['output_path'](fresh,{})==Path(fresh),'dedicated fresh source output path accepted')
no(lambda:ns['output_path'](fresh,{fresh+'/declaration.json':'0'*64}),'selected subtree overlap refused')
for output in [str(ns['D']/'boundary-bindings.draft.json'),str(ns['D']/'source-resolution-observation-a'/'nested'),'/tmp/source-resolution-observation-a',str(HERE)]:
 no(lambda output=output:ns['output_path'](output,{}),'non-designated output path '+output)
yes(not Path(fresh).exists(),'output validation did not create directory')
report={'schema':'promotion_v13_selection_resolution_author_source_tests_v1','source':ref(SOURCE,RAW),'check_count':len(checks),'checks':checks,'fictional_planner_selected_count_not_actual_census':decl['file_count'],'actual_production_declaration_or_census_performed':False,'actual_main_called':False,'runtime_binding_emitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with (HERE/'source-checks-v3.json').open('x')as f:json.dump(report,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'check_count':len(checks),'source_sha256':digest if False else hashlib.sha256(RAW).hexdigest(),'actual_production_declaration_or_census_performed':False,'full_port_complete':False},sort_keys=True))
