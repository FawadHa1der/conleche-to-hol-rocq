"""Fixed V5 selection review: source/JSON metadata only, no preparation or payload reads."""
import ast,datetime,hashlib,json,math,re,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
A=E/'persistent-string-promotion-boundary-selection-v5';H=Path(__file__).parent
CANON=str(R/'rocq/AguaLArenaPoolCopy0Loop.v');BEFORE=str(E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v')
OLD='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f';NEW='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
checked={};checks=[];docs={};read_bytes=0;allowed_receipts=set()
def need(v,m):
 if not v:raise ValueError(m)
def yes(m,v):need(v,m);checks.append(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def identity(s):return tuple(getattr(s,'st_'+k)for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'))
def strict(b):
 def pairs(rows):
  d={}
  for k,v in rows:need(k not in d,'duplicate JSON key');d[k]=v
  return d
 def reject(v):raise ValueError('nonfinite JSON')
 def floating(v):f=float(v);need(math.isfinite(f),'finite JSON');return f
 return json.loads(b,object_pairs_hook=pairs,parse_constant=reject,parse_float=floating)
def raw(p,h):
 global read_bytes
 p=Path(p);need((p.is_relative_to(C)and p.suffix in ('.json','.py'))or str(p)in allowed_receipts,'metadata or reviewer source only')
 s=p.lstat();need(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve(strict=True)==p and 0<=s.st_size<=64*2**20,'bounded canonical metadata')
 b=p.read_bytes();need(identity(p.lstat())==identity(s)and sha(b)==h,'metadata hash/identity');checked[str(p)]=h;read_bytes+=len(b);return b
def doc(p,h):
 b=raw(p,h);o=strict(b);docs[str(p)]=o;return o
def byref(v):return doc(v['path'],v['sha256'])
def flags(o):need(o['proof_acceptance']is False and o['full_port_complete']is False,'false acceptance flags')
def utc(v):
 d=datetime.datetime.fromisoformat(v);need(d.utcoffset()==datetime.timedelta(0),'UTC');return d
def key(v):return json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False)
def ref(p,h):return {'path':str(p),'sha256':h}
def save(name,o):
 p=H/name;b=(json.dumps(o,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return ref(p,sha(b))
binding_ref=ref(A/'boundary-bindings.draft.json','6d61028a536f0d37b55debaeea0c9010c6ee31fc03ab6e63940eca89ee80db58')
b=byref(binding_ref);old=doc(E/'persistent-string-promotion-boundary-selection-v4/boundary-bindings.draft.json','f77f22a5a8704e08cb94147db6ff266827e0956edeef939d654d55c0e98dd284')
summary=doc(A/'selection-summary-v2.json','fa84cb2a22f67d0a49fcb5b2c434895b0f84108d2334494de76f0f0ae9695308')
freeze=doc(A/'selection-freeze-v3.json','a960c5de066f2e8309b1f4d080b687b0316e76ab9b867004fe49a89fee9816d5')
history=doc(A/'history-selection-v2.json','a5dcbf8fc7d425fdc517a9d797fe1a5263a0ddc581cae078379841e77a3afec4')
old_history=doc(A/'history-selection.json','0bad1dcb4b6252a54688ba1bd6d2e1ef072e559c277a61c0cb7cf0b5750dce91')
correction=doc(A/'history-order-correction.json','3a1440e4154e55f568a1a981264d8a61f087cdb73ca077fe50c53db10d51db84')
census=doc(A/'leaf-size-metadata-final.json','81d99b4ae335384d5f84a7f23513c6b44530efd7bf64db1468bc16a75f1917b7')
closure=doc(A/'finite-metadata-closure.json','fdf2e482eac963e071df97dfb9cf45715947a134c375138ba5df4b0991341000')
reads=doc(A/'verified-metadata-reads.json','1377b243886b0f6464aa1801c02e1c6a0981f9e5ab14fff0202dabd020547fb6')
expected=doc(H/'expected-history.json','92eda529805794a362eec5cff34d6aa9d0919cb636030b04733a4d6377291d5a')
pins=b['input_refs'];jobs=b['post_disposition_jobs']
for j in jobs[2:]:allowed_receipts.update(v['path']for v in j['receipt_refs'])
yes('exact17 binding fields and unchanged protocol',set(b)==set(old)and len(b)==17 and b['schema']=='persistent_string_promotion_v8_boundary_bindings_v1'and b['issuer']=='root')
flags(b)
yes('only timestamp input map job vector and controls change',all(b[k]==old[k]for k in b if k not in ('recorded_utc','input_refs','post_disposition_jobs','all_known_control_pids')))
yes('all2988 old keys retained; sole canonical hash substitution',set(old['input_refs'])<=set(pins)and [p for p,h in old['input_refs'].items()if pins[p]!=h]==[CANON]and old['input_refs'][CANON]==OLD and pins[CANON]==NEW and pins[BEFORE]==OLD)
yes('complete4282 finite map matches declared closure',len(pins)==4282 and pins==closure['pins']and set(closure['origins'])==set(pins)and all(closure['origins'][p]for p in pins))
for p,h in pins.items():need(p.startswith('/')and str(Path(p))==p and all(x not in ('','.','..')for x in p[1:].split('/'))and re.fullmatch('[0-9a-f]{64}',h),'canonical input descriptor')
yes('all finite descriptors canonical and SHA256 syntax',True)
yes('old two history jobs byte-structurally conserved',jobs[:2]==old['post_disposition_jobs']and len(jobs)==5)
yes('exact new job sessions and roles retain actual null',[(j['session_id'],j['role'],j['exit_code'],j['actual_command_count'])for j in jobs[2:]]==[(35992,'ordinary_proof_or_audit',1,113),(None,'whole_failed_generation_preservation',1,1),(46479,'whole_failed_generation_preservation',0,1)])
def mapped(p,h):return BEFORE if(p,h)==(CANON,OLD)else p
map_checks=[]
def coverage(m,label):
 need(type(m)is dict and bool(m),'finite declared map '+label)
 for p,h in m.items():need(pins.get(mapped(p,h))==h,'selected closure missing/conflicting '+label+': '+p)
 map_checks.append({'label':label,'entries':len(m)})
for p,v in reads['files'].items():
 need(pins.get(p)==v['sha256'],'metadata read omitted from pins');data=raw(p,v['sha256']);need(len(data)==v['bytes'],'recorded metadata byte size')
 if Path(p).suffix=='.json':docs[p]=strict(data)
yes('all147 declared source and metadata reads independently rehashed',len(reads['files'])==147)
sourcepath=E/'persistent-string-promotion-boundary-builder-source-v5/materialize_boundary.py';source=raw(sourcepath,'43efb916bc0ecc66a704a8bf9ad2314df7a9eb0a8577308126f287f6c0e87037');tree=ast.parse(source)
sources=ast.literal_eval(next(n.value for n in tree.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='SOURCES'for t in n.targets)))
for name,(p,h)in sources.items():need(pins.get(p)==h,'fixed V5 source descriptor '+name)
yes('all24 frozen V5 source interface descriptors selected',len(sources)==24)
plan=byref(ref(*sources['plan']));coverage(plan['source_inputs'],'V10 source inputs')
roots=[sources['source_root'],sources['source_peer'],(str(C/'persistent-string-promotion-boundary-builder-root-source-review-v5.json'),'da66045b9ed8f9f6bfdba74a6b1875a5cac07ae8e55d6a8ac99caf88105aed72'),(str(C/'persistent-string-promotion-generation4-preservation-root-source-review-v1.json'),'d4b7c20165e6aacd349117b74aeb6b19c55865164c3dc8548e72d5c314682393'),(str(C/'persistent-string-promotion-generation4-preservation-root-source-review-v2.json'),'67d4c84b6e8ae3c197cf4621c175e8f3801aad53b257e1ba706e227d5de856f3')]
for p,h in roots:
 root=doc(p,h);flags(root);need(root['source_review_passed']is True and root.get('blocking_findings',[])==[],'source clearance')
 coverage(root['checked_files'],Path(p).name);need(utc(root['recorded_utc'])<=utc(b['recorded_utc']),'binding source chronology')
 for name in ('independent_source_review','independent_review'):
  if type(root.get(name))is dict:
   peer=byref(root[name]);flags(peer);coverage(peer['checked_files'],Path(root[name]['path']).name)
yes('complete required source-root and independent checked maps present',True)
recipe=byref(plan['current_recipe']);delta=byref(recipe['source_delta']);current_pins=byref(delta['new_pins']);old_pins=byref(delta['old_pins'])
yes('694 source module pin maps differ only in repaired Loop',len(current_pins)==len(old_pins)==694 and set(current_pins)==set(old_pins)and [m for m in current_pins if current_pins[m]!=old_pins[m]]==['AguaLArenaPoolCopy0Loop']and current_pins['AguaLArenaPoolCopy0Loop']==NEW and old_pins['AguaLArenaPoolCopy0Loop']==OLD)
current_plan=byref(delta['new_plan']);old_plan=byref(delta['old_plan'])
need(set(current_plan['modules'])==set(current_pins)and current_plan['order']==old_plan['order'],'exact current module plan')
for module,h in current_pins.items():
 row=current_plan['modules'][module];old_row=old_plan['modules'][module]
 need(set(row)=={'path','sha256','imports'}and row['sha256']==h and pins.get(str(R/row['path']))==h,'current declared module path and digest coverage')
 need(row['path']==old_row['path']and row['imports']==old_row['imports'],'all module paths and imports conserved')
need(sum(len(row['imports'])for row in current_plan['modules'].values())==6675,'exact6675 import edges')
yes('all694 current canonical source module descriptors selected',True)
yes('full limits remain8192 256MiB 2GiB',census['file_cap']==8192 and census['leaf_cap']==256*2**20 and census['total_cap']==2*2**30)
yes('stat census exact finite domain and binding descriptor',set(census['leaves'])==set(pins)and census['binding']==summary['binding']and census['binding']['path']==binding_ref['path']and census['binding']['sha256']==binding_ref['sha256'])
for p,s in census['leaves'].items():
 need(set(s)==set('mode uid gid dev ino nlink size mtime_ns ctime_ns'.split())and all(type(v)is int for v in s.values()),'stat row exact stable identity fields')
 need(stat.S_ISREG(s['mode'])and s['nlink']==1 and 0<=s['size']<=256*2**20,'stat recorded canonical leaf cap')
total=sum(s['size']for s in census['leaves'].values());maximum=max(s['size']for s in census['leaves'].values())
yes('all stat totals and limits independently recomputed from retained census',total==1432216344==census['total_stat_bytes']==summary['total_stat_bytes']and len(pins)<=8192 and total<=2*2**30)
yes('stat census explicitly grants no current byte verification',census['payload_contents_read']is False and census['current_payload_hashes_verified']is False)
accepted=doc(E/'persistent-string-promotion-boundary-bindings-v9/preparation-result.json','d3e4a7386f7720d3cf6364558a5a5d69b215256290472f9dbcf0b4d362db849d')
leaders=list(accepted['leaders']);seen=set();new_refs=[];controls=set(old['all_known_control_pids']);last=None;indexed={}
for j in jobs[2:]:
 need(set(j)==set('session_id role collection outcome launch_start collection_schema outcome_schema exit_code receipt_refs actual_command_count all_command_receipts_listed control_pids preservation'.split()),'job exact14 fields')
 c=byref(j['collection']);o=byref(j['outcome']);s=byref(j['launch_start']);flags(c);flags(o);flags(s)
 need(c['schema']==j['collection_schema']and o['schema']==j['outcome_schema']and c['session_id']==j['session_id']and type(c['session_id'])is type(j['session_id']),'actual collection identity')
 need(utc(o['started_utc'])<=utc(o['finished_utc'])<=utc(c['recorded_utc']),'actual job chronology')
 if last is not None:need(last<=utc(o['started_utc']),'serial new job order')
 last=utc(c['recorded_utc']);controls.update(j['control_pids']);need(j['all_command_receipts_listed']is True and j['actual_command_count']==len(j['receipt_refs']),'complete receipt count')
 rows=[]
 for r in j['receipt_refs']:
  need(r['path']not in seen,'unique receipt');seen.add(r['path']);new_refs.append(r);row=byref(r);flags(row)
  need(type(row['exit_code'])is int and row['exit_code']in (0,1)and row['schema']==1 and row['scope']=='command execution evidence only','receipt primitive status')
  need((row['exit_code']==0)==(row['status']=='command_passed_not_proof_accepted'),'receipt status/exit')
  need(row['runner_sha256']=='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6','unchanged runner')
  need(utc(o['started_utc'])<=utc(row['started_utc'])<=utc(row['finished_utc'])<=utc(o['finished_utc']),'command chronology')
  leader=row['leader'];need(set(leader)==set('pid pgrp ppid rss_bytes start_ticks state'.split())and all(type(leader[k])is int and leader[k]>0 for k in ('pid','pgrp','ppid','start_ticks'))and leader['pid']==leader['pgrp']and leader['ppid']in j['control_pids'],'full leader and parent control')
  leaders.append(leader);rows.append(row)
 if j['session_id']==35992:need(sum(r['exit_code']!=0 for r in rows)==1,'original113 receipts112success1failure')
 else:
  coverage(rows[0]['inputs'],'actual preservation receipt inputs '+str(j['session_id']))
  if j['exit_code']==0:coverage(rows[0]['outputs'],'successful preservation outputs')
 indexed[key(j['collection'])]={'job':j,'outcome':o,'collection':c}
yes('all115 new receipts match independent expected descriptor set',len(new_refs)==115 and {key(v)for v in new_refs}=={key(v)for v in expected['expected_new_receipts']})
yes('351 full leader identities match independent pre-candidate census',len(leaders)==351 and len({r['pid']for r in leaders})==351 and {key(v)for v in leaders}=={key(v)for v in expected['expected_leaders']})
yes('corrected history exactly follows binding receipt order',history['leaders']==leaders and history['jobs']==jobs and history['leader_count']==351)
yes('old history six differing positions preserved and only vector changes',sum(x!=y for x,y in zip(old_history['leaders'],leaders))==6 and all(history[k]==old_history[k]for k in history if k!='leaders'))
yes('33 exact historical controls preserve old20 plus observed13',sorted(controls)==b['all_known_control_pids']==history['control_pids']==expected['expected_all_known_control_pids']and len(controls)==33 and 599 not in controls)
helper_path,helper_sha=sources['helper'];helper=raw(helper_path,helper_sha);ns={'__name__':'_independent_metadata_collection_only'};exec(compile(helper,helper_path,'exec',dont_inherit=True,optimize=0),ns)
post=raw(*sources['post'])
for i,j in enumerate(jobs[3:]):
 template_path,template_sha=ns['V10_TEMPLATE_SPECS'][i];template=doc(template_path,template_sha);argv=list(template['argv'])
 if argv[8]is None:argv[8]=pins[argv[7]]
 need(pins.get(argv[5])==argv[6]and pins.get(argv[7])==argv[8],'reviewed actual dispatch source descriptors')
 item=indexed[key(j['collection'])];ns['v10_collection_validator'](post,j['collection_schema'],j['exit_code'])(item['collection'],argv,item['outcome'])
yes('both actual preservation full11 collections pass frozen exact template specialization',True)
yes('failed archive remains genuine synchronous null without fabricated session',jobs[3]['session_id']is None and indexed[key(jobs[3]['collection'])]['collection']['collections']==[]and indexed[key(jobs[3]['collection'])]['collection']['tool_result']['chunk_id']=='3c7b87')
for j in jobs[2:4]:
 record=byref(j['preservation']);peer=byref(record['independent_review']);flags(record);flags(peer)
 need(len(record)==13 and len(peer)==13 and record['failed_session']==j['session_id']and type(record['failed_session'])is type(j['session_id'])and record['failed_collection']==peer['failed_collection']==j['collection'],'exact13 failed job identity')
 need(record['whole_generation_manifest']==peer['whole_generation_manifest']and record['preserved_by_sessions']==[46479]and peer['preservation_collections']==[jobs[4]['collection']],'exact successful preservation linkage')
 need(peer['blocking_findings']==[]and all(v['whole_generation_preserved']is True and v['originals_unchanged']is True and v['usable_as_origin']is False for v in (record,peer)),'historical preservation scope')
 need(utc(indexed[key(jobs[4]['collection'])]['collection']['recorded_utc'])<=utc(peer['recorded_utc'])<=utc(record['recorded_utc'])<=utc(b['recorded_utc']),'review and binding chronology')
 coverage(peer['checked_files'],'exact13 preservation peer map '+str(j['session_id']))
yes('both exact13 preservation chains complete and chronological',True)
for generation in ('v1','v2'):
 p=E/('persistent-string-promotion-generation4-preservation-source-'+generation+'/launch-recipe.json');r=docs[str(p)];coverage(r['exact_input_sha256'],'archive recipe '+generation)
 p=E/('persistent-string-promotion-generation4-preservation-actual-'+generation+'/preflight.json');coverage(docs[str(p)]['checked_inputs'],'archive preflight '+generation)
coverage(docs[str(C/'persistent-string-promotion-v4-failure-root-metadata-disposition-v1.json')]['checked_files'],'original producer metadata root map')
yes('all new source control preservation and preflight required maps covered',True)
generated_history={'schema':'persistent_string_promotion_post_disposition_history_v7','issuer':'root','recorded_utc':b['recorded_utc'],'root_disposition':b['auditor_bundle']['root_disposition'],'all_jobs_since_disposition_listed':True,'all_command_receipts_listed':True,'jobs':jobs,'all_known_control_pids':b['all_known_control_pids'],'proof_acceptance':False,'full_port_complete':False}
history_bytes=(json.dumps(generated_history,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
yes('derived future history also fits unchanged memory caps',len(pins)+1<=8192 and len(history_bytes)<=256*2**20 and total+len(history_bytes)<=2*2**30)
for name in ('post-disposition-history.json','preparation-result.json','root-one-shot-gate.json'):need(str(E/'persistent-string-promotion-boundary-bindings-v5'/name)not in pins,'exclusive future outputs absent from inputs')
yes('new bindings-v5 outputs remain unissued and outside finite input map',str(A/'boundary-bindings.draft.json')not in pins)
result={'schema':'persistent_string_promotion_v5_selection_independent_metadata_checks_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'binding':binding_ref,'metadata_review_passed':True,'blocking_findings':[],'check_count':len(checks),'checks':checks,'checked_files':checked,'checked_files_scope':'Only independently hashed finite JSON metadata and Python source. Selected archive, proof-source, compiled artifacts, binaries and logs are declaration labels, never opened by this review.','input_count':len(pins),'total_stat_bytes':total,'maximum_recorded_leaf_bytes':maximum,'expected_generated_history_bytes':len(history_bytes),'new_receipt_count':len(new_refs),'leader_count':len(leaders),'control_count':len(controls),'required_declared_maps':map_checks,'metadata_bytes_read':read_bytes,'stat_census_independently_recomputed_from_retained_rows':True,'current_selected_payload_bytes_or_physical_identity_verified':False,'actual_prepare_called':False,'full_gate_or_admission_called':False,'current_process_resource_lock_or_job_action':False,'no_current_absence_claim':True,'proof_acceptance':False,'full_port_complete':False}
result_ref=save('review-details.json',result)
print(json.dumps({'all_passed':True,'result':result_ref,'checks':len(checks),'metadata_files':len(checked),'input_count':len(pins),'total_stat_bytes':total,'leaders':len(leaders),'controls':len(controls)},sort_keys=True))
