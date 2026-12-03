"""Read-only preflight for recovery after an approved container restart.
Does not signal a process, execute a proof, or modify sealed artifacts.
"""
from pathlib import Path
import hashlib,json,subprocess,datetime
R=Path('/work/port'); B=Path('/tmp/conleche-field-debug'); L=R/'verification/logs'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
artifacts={};units={};order=[];stages=[]
def record(p,expected=None):
 p=Path(p);h=sha(p)
 if expected is not None:assert h==expected,(str(p),h,expected)
 artifacts[str(p)]={'sha256':h,'bytes':p.stat().st_size};return h
def receipt(n):
 p=L/('hol-'+n+'-checkpoint.json');record(p);d=json.loads(p.read_text())
 for key in ['target_log','server_source']:
  if key in d and key+'_sha256' in d:
   q=Path(d[key]);record(q if q.is_absolute() else R/q,d[key+'_sha256'])
 return d
def add(n,source,obj,expected_source,expected_obj,origin,interface=None):
 source=Path(source);obj=Path(obj)
 record(source,expected_source);record(obj,expected_obj);record(R/'hol-light'/(n.lower()+'.ml'),expected_source)
 cmi=B/(n.lower()+'.cmi');record(cmi,interface)
 if n in units:
  assert units[n]['object_sha256']==expected_obj,n;return
 units[n]={'source':str(source),'source_sha256':expected_source,'object':str(obj),'object_sha256':expected_obj,'interface':str(cmi),'interface_sha256':sha(cmi),'origin':origin};order.append(n)
commonfile=Path('/tmp/hol-resume-common-frozen.json');record(commonfile);common=json.loads(commonfile.read_text());record(B/'kernel',common['kernel_sha256'])
receipt('common-resume')
for n,v in common['restoration_files'].items():add(n,v['source'],v['object'],v['source_sha256'],v['object_sha256'],'common cold restoration')
stages.append({'name':'common','count':len(order),'seconds':929.49})
f=Path('/tmp/hol-forward-continue-preflight.json');record(f);d=json.loads(f.read_text());assert sha(commonfile)==d['common_frozen_sha256'];start=len(order)
receipt('forward-resume-bootstrap')
for n in d['extension_units']:
 h=d['extension_objects'][n];add(n,B/(n.lower()+'.ml'),B/(n.lower()+'.cmo'),h['.ml'],h['.cmo'],'forward-resume',h.get('.cmi'))
for q in d['proof_receipts'].values():record(R/q['checkpoint'],q['sha256'])
stages.append({'name':'forward-resume','count':len(order)-start,'seconds':181.44})
selection=receipt('forward-selection-bootstrap');d=receipt('inductive-class-selection');assert sha(R/selection['cohort_checkpoint'])==selection['cohort_checkpoint_sha256'];start=len(order)
for n in d['target_order']:
 h=d['target_objects'][n];add(n,B/(n.lower()+'.ml'),B/(n.lower()+'.cmo'),h['.ml'],h['.cmo'],'selection',h.get('.cmi'))
stages.append({'name':'selection','count':len(order)-start,'seconds':67.03})
for name in ['coverage','classification','installed','expansion','forest']:
 d=receipt('forward-'+name+'-bootstrap');start=len(order)
 for n in d['target_order']:
  h=d.get('target_objects',{}).get(n,d['dependency_receipts'][n].get('objects',{}))
  add(n,B/(n.lower()+'.ml'),B/(n.lower()+'.cmo'),h['.ml'],h['.cmo'],name,h.get('.cmi'))
 for q in d['dependency_receipts'].values():record(R/q['checkpoint'],q.get('checkpoint_sha256',q.get('sha256')))
 stages.append({'name':name,'count':len(order)-start,'seconds':d['seconds']})
linked=set(common['linked_units']);loaded=set(linked)
for n in order:
 info=subprocess.check_output(['ocamlobjinfo',units[n]['object']],text=True)
 deps=info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split()
 assert set(deps)<=loaded,('dependency_order',n,sorted(set(deps)-loaded))
 loaded.add(n)
forest=receipt('forward-forest-bootstrap')
missing=set(forest['baseline_units'])-loaded
assert all(n.endswith('_server') or n=='Resume_load_common' for n in missing),sorted(missing)
for p in [B/'forward_forest_server.ml',B/'forward_forest_server.cmo',B/'forward_forest_server.cmi']:
 record(p,forest['server_objects'][p.suffix])
for p in Path('/tmp').glob('hol-*'):
 if p.is_file() and (p.suffix in ['.py','.json','.txt']):record(p)
record(B/'kernel');record(Path('/usr/bin/ocamlrun'))
# The source to be compiled as a fresh loader has no theorem implementation.
loader='let () = List.iter (fun path -> Printf.printf "[FOREST COLD LOAD] %s\\n%!" path; Dynlink.loadfile path; Printf.printf "[FOREST COLD DONE] %s\\n%!" path) [\n'+''.join(' '+json.dumps(units[n]['object'])+';\n' for n in order)+'];;\nlet ()=Dynlink.loadfile '+json.dumps(str(B/'forward_forest_server.cmo'))+';;\n'
p=L/'hol-forward-forest-cold-recovery-loader.ml';assert not p.exists();p.write_text(loader);record(p)
manifest={'status':'read_only_inventory_passed_recovery_not_executed','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'live_parent_preserved':42205,'kernel':str(B/'kernel'),'kernel_sha256':sha(B/'kernel'),'linked_units':sorted(linked),'load_order':order,'units':units,'excluded_old_server_units':sorted(missing),'final_server':str(B/'forward_forest_server.cmo'),'stages':stages,'observed_total_seconds':sum(s['seconds']for s in stages),'estimate_minutes':[35,45],'required_snapshot_roots':['/tmp/conleche-field-debug','/tmp/conleche-resume-common-clean','/tmp/hol-*','/usr/share/hol-light','/usr/lib/aarch64-linux-gnu/ocaml/5.4.1'],'durable_repository':'/work/port','artifacts':artifacts,'limitation':common['limitation'],'mandatory_final_replay':'Fresh original-source integrated proof replay remains required; cold recovery only restores the retained intermediate state.'}
p=L/'hol-forward-forest-cold-recovery-inventory.json';assert not p.exists();p.write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'status':manifest['status'],'proof_units':len(order),'linked_units':len(linked),'excluded_server_units':sorted(missing),'seconds':manifest['observed_total_seconds'],'artifacts':len(artifacts),'manifest':str(p),'sha256':sha(p)}))
