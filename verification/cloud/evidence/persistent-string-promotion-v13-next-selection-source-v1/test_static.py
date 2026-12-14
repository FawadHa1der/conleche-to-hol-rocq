"""Source and fictional-helper tests; generated buffers never written to targets."""
import ast,copy,hashlib,json
from pathlib import Path
O=Path(__file__).parent.resolve();source=O/'static.draft01.py';raw=source.read_bytes();ns={'__name__':'_held_static_tests'};exec(compile(raw,str(source),'exec'),ns)
metadata={v['path']:Path(v['path']).read_bytes()for v in ns['FIXED'].values()};checks=[]
def check(label,v):
 if not v:raise AssertionError(label)
 checks.append(label)
def rejects(label,f):
 try:f()
 except Exception:checks.append(label);return
 raise AssertionError('accepted '+label)
files,report=ns['build_static'](metadata);again,report2=ns['build_static'](metadata)
check('deterministic held bytes and reports',files==again and report==report2)
check('exact three output paths',set(files)=={ns['TARGETS'][k]for k in ['proposal','template','planner']})
proposal=json.loads(files[ns['TARGETS']['proposal']]);template=json.loads(files[ns['TARGETS']['template']]);oldproposal=json.loads(metadata[ns['FIXED']['proposal']['path']]);oldtemplate=json.loads(metadata[ns['FIXED']['template']['path']]);plan=json.loads(metadata[ns['FIXED']['plan']['path']])
check('no new observation claimed',proposal['lexical_absence_observed_now_not_reservation_or_runtime_scan']is False and proposal['existing_path_collisions']is None and proposal['source_only']is True)
check('all boundary writer paths unchanged',proposal['paths']['boundary']==oldproposal['paths']['boundary']and proposal['paths']['writer']==oldproposal['paths']['writer'])
check('destinationv10 unchanged',proposal['paths']['capture']['DEST']==oldproposal['paths']['capture']['DEST'])
check('exact five capture path changes',{k for k in proposal['paths']['capture']if proposal['paths']['capture'][k]!=oldproposal['paths']['capture'][k]}==set(plan['proposed_capture_path_changes']))
for k,row in plan['proposed_capture_path_changes'].items():check('new capture path '+k,proposal['paths']['capture'][k]==row['proposed'])
check('closed configuration format unchanged',set(template)==set(oldtemplate)and template['schema']==oldtemplate['schema'])
check('all limits/history/phase fields unchanged',all(template[k]==oldtemplate[k]for k in oldtemplate if k not in ['known_source_anchors','explicit_source_map_closures']))
check('six inert reviewslots',len(template['pending_pre_selection_descriptors'])==6 and all(x is None for x in template['pending_pre_selection_descriptors'].values()))
check('alloldknownanchors except activeproposal unchanged',all(template['known_source_anchors'][k]==v for k,v in oldtemplate['known_source_anchors'].items()if k!='root_paths_proposal'))
for k,v in plan['retain_old_selected_authority_aliases'].items():check('old authority alias '+k,template['known_source_anchors'][k]==v)
check('exact old shallow rows retained',template['explicit_source_map_closures'][:len(oldtemplate['explicit_source_map_closures'])]==oldtemplate['explicit_source_map_closures'])
check('exact74/78 predecessor maps appended',template['explicit_source_map_closures'][len(oldtemplate['explicit_source_map_closures']):]==plan['retain_old_planner_shallow_maps'])
check('freeze exact mandatory knownanchor',template['known_source_anchors']['syntax_candidate_freeze']==ns['FIXED']['freeze'])
check('newproposal exact descriptor',template['known_source_anchors']['root_paths_proposal']==ns['ref'](ns['TARGETS']['proposal'],files[ns['TARGETS']['proposal']]))
planner=files[ns['TARGETS']['planner']];oldplanner=metadata[ns['FIXED']['planner']['path']];oldtree=ast.parse(oldplanner);newtree=ast.parse(planner)
for tree in [oldtree,newtree]:
 for node in tree.body:
  if isinstance(node,ast.Assign)and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)and node.targets[0].id=='TEMPLATE':node.value=ast.Constant(value='REVIEWED_TEMPLATE_SLOT')
check('planner allother AST identical',ast.dump(oldtree,include_attributes=False)==ast.dump(newtree,include_attributes=False))
for oldnode in ast.parse(oldplanner).body:
 if isinstance(oldnode,ast.FunctionDef):
  newnode=next(n for n in ast.parse(planner).body if isinstance(n,ast.FunctionDef)and n.name==oldnode.name)
  check('planner function byteconservation '+oldnode.name,ast.get_source_segment(oldplanner.decode(),oldnode)==ast.get_source_segment(planner.decode(),newnode))
for v in ns['FIXED'].values():
 bad=dict(metadata);bad[v['path']]+=b' ';rejects('corrupted fixed input '+v['path'],lambda bad=bad:ns['build_static'](bad))if v['path']in report['checked_source_metadata']else check('unused fixed descriptor not spuriously read '+v['path'],v['path']not in report['checked_source_metadata'])
for p in report['checked_source_metadata']:
 bad=dict(metadata);del bad[p];rejects('missing required metadata '+p,lambda bad=bad:ns['build_static'](bad))
for bad in [None,[],{'a':bytearray(b'x')},{'a':b'x'*(32*2**20+1)}]:rejects('bad bounded metadata '+str(type(bad)),lambda bad=bad:ns['build_static'](bad))
for value in [b'{"x":1,"x":2}',b'{"x":NaN}',b'{"x":Infinity}',b'{"x":1e999}']:rejects('strict JSON '+value.decode(),lambda value=value:ns['strict'](value))
for p in ['/tmp/foreign.json',ns['C']+'/../secret.json',ns['C']+'/.env',ns['C']+'//bad.json',ns['C']+'/a\\b']:
 rejects('bad descriptor '+p,lambda p=p:ns['descriptor']({'path':p,'sha256':'0'*64}))
for value in [None,{'path':ns['C']+'/ok.json','sha256':'F'*64},{'path':ns['C']+'/ok.json','sha256':'0'*64,'extra':False}]:rejects('bad descriptor shape/hash '+repr(value),lambda value=value:ns['descriptor'](value))
for k in ['execution_authorization','proof_acceptance','full_port_complete']:check('no authority '+k,report[k]is False)
check('all six positive reviews unresolved',report['all_six_review_slots_pending']is True)
for node in ast.walk(ast.parse(raw)):
 if isinstance(node,ast.Call):
  name=node.func.attr if isinstance(node.func,ast.Attribute)else node.func.id if isinstance(node.func,ast.Name)else ''
  check('no filesystem/runtimecall '+str(node.lineno)+':'+name,name not in ['open','read_bytes','read_text','write_bytes','write_text','lstat','stat','mkdir','iterdir','now','utcnow','exec','eval','prepare','materialize','create_owner','make_provider','main'])
check('no generated bytes in input dictionary',all(p not in metadata for p in files))
result={'schema':'promotion_v13_retry_static_source_tests_v1','source':{'path':str(source),'sha256':hashlib.sha256(raw).hexdigest()},'check_count':len(checks),'checks':checks,'source_tests_passed':True,'held_output_descriptors':{p:{'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}for p,b in files.items()},'output_buffers_written_to_target_paths':False,'source_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'static-test-results.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'checks':len(checks),'source_sha256':result['source']['sha256'],'held_output_descriptors':result['held_output_descriptors'],'full_port_complete':False},sort_keys=True))
