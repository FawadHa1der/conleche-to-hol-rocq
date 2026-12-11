"""Fixed retry selection review: retained metadata/source only, no payload capture or preparation."""
import ast,copy,datetime,hashlib,json,math,re,shlex,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent
A=E/'persistent-string-promotion-boundary-selection-v6';O=E/'persistent-string-promotion-boundary-preparation-root-launch-v5';D=E/'persistent-string-promotion-boundary-preparation-v5'
checked={};checks=[];documents={}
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
 return json.loads(b,object_pairs_hook=pairs,parse_constant=reject)
def raw(p,h):
 p=Path(p);need(p.is_relative_to(C)and p.suffix in ('.json','.jsonl','.py','.md','.txt'),'finite source/retained metadata only')
 s=p.lstat();need(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve(strict=True)==p and 0<=s.st_size<=64*2**20,'bounded metadata identity')
 b=p.read_bytes();need(identity(p.lstat())==identity(s)and sha(b)==h,'metadata hash/identity');checked[str(p)]=h;return b
def doc(p,h):o=strict(raw(p,h));documents[str(p)]=o;return o
def byref(r):return doc(r['path'],r['sha256'])
def utc(v):
 d=datetime.datetime.fromisoformat(v);need(d.utcoffset()==datetime.timedelta(0),'UTC');return d
def flags(o):need(o['proof_acceptance']is False and o['full_port_complete']is False,'no proof/full acceptance')
def ref(p,h):return {'path':str(p),'sha256':h}
def save(name,o):
 p=H/name;b=(json.dumps(o,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return ref(p,sha(b))

binding_ref=ref(A/'boundary-bindings.draft.json','6dda92aceb32de000ba451828f85c5744c78afa5d6139f29a8d7d01ac59617ad')
b=byref(binding_ref);old_ref=ref(E/'persistent-string-promotion-boundary-selection-v5/boundary-bindings.draft.json','6d61028a536f0d37b55debaeea0c9010c6ee31fc03ab6e63940eca89ee80db58');old=byref(old_ref)
summary=doc(A/'selection-summary.json','5bf90d0d762581c00a9bca57bf18aa3d9dd43b7d7978498dce86bd11be4846a4')
freeze=doc(A/'selection-freeze.json','9a5f413f8b18d2a367dc132b242cb24940eb27c987f720391f5a67e56844ef92')
closure=byref(summary['finite_closure']);census=byref(summary['stat_census']);history=byref(summary['history_selection']);reads=byref(summary['metadata_reads'])
prior_history=doc(E/'persistent-string-promotion-boundary-selection-v5/history-selection-v2.json','a5dcbf8fc7d425fdc517a9d797fe1a5263a0ddc581cae078379841e77a3afec4')
prior_review=doc(C/'persistent-string-promotion-boundary-selection-independent-review-v5.json','dd94a034a23d373027df4e4d8ad577d9be0931cbd5e5fcbb9c3607ac807c4a42')
expected=doc(H/'required-failure-controls.json','1e4f28f945d6c3d8fbbe912f19698de0120d8650a1ac6f907290b91d3e569a2c')
pins=b['input_refs'];oldpins=old['input_refs'];added={p:h for p,h in pins.items()if p not in oldpins}
yes('exact17 binding protocol and only timestamp/input map change',len(b)==17 and set(b)==set(old)and all(b[k]==old[k]for k in b if k not in ('recorded_utc','input_refs')))
flags(b)
yes('all4282 prior input pins conserved with zero substitution',len(oldpins)==4282 and all(pins.get(p)==h for p,h in oldpins.items()))
yes('4406 inputs and124 additions match explicit closed pin map',len(pins)==4406 and len(added)==124 and pins==closure['pins']and set(closure['origins'])==set(pins)and all(closure['origins'][p]for p in pins)and closure['historical_redirect_origins']==[])
for p,h in pins.items():need(p.startswith('/')and str(Path(p))==p and all(x not in ('','.','..')for x in p[1:].split('/'))and re.fullmatch('[0-9a-f]{64}',h),'canonical finite descriptor')
yes('all descriptors canonical absolute with complete hashes',True)
for p,h in expected['required_pins'].items():need(pins.get(p)==h,'independent required failure closure '+p)
yes('all265 independently derived minimum controls and105 minimum additions selected',len(expected['required_pins'])==265 and len(expected['minimum_new_pins'])==105)
for p,r in reads['files'].items():
 need(pins.get(p)==r['sha256'],'metadata read omitted from binding');data=raw(p,r['sha256']);need(len(data)==r['bytes'],'metadata byte count')
 if p.endswith('.json'):documents[p]=strict(data)
yes('all94 author metadata/source read pins independently authenticated',len(reads['files'])==94)
def selected(p,h):
 if p.startswith('verification/cloud/'):
  p=str(R/p);need(p in oldpins or p in expected['required_pins'],'relative source fixture must duplicate already declared absolute pin')
 need(pins.get(p)==h,'explicit new metadata closure '+p)
expanded=0
for p,v in tuple(documents.items()):
 if p in oldpins or p not in added or not isinstance(v,dict):continue
 for label in ('checked_files','files','pins'):
  mapping=v.get(label)
  if not isinstance(mapping,dict):continue
  for q,r in mapping.items():
   if isinstance(q,str)and q.startswith('/')and isinstance(r,str)and re.fullmatch('[0-9a-f]{64}',r):selected(q,r);expanded+=1
   elif isinstance(r,dict)and isinstance(r.get('path'),str)and isinstance(r.get('sha256'),str)and re.fullmatch('[0-9a-f]{64}',r['sha256']):selected(r['path'],r['sha256']);expanded+=1
 for r in v.values():
  if isinstance(r,dict)and isinstance(r.get('path'),str)and isinstance(r.get('sha256'),str)and re.fullmatch('[0-9a-f]{64}',r['sha256']):selected(r['path'],r['sha256']);expanded+=1
yes('all declared new checked maps direct descriptors and source freeze links closed',expanded>0)
canon=str(R/'rocq/AguaLArenaPoolCopy0Loop.v');before=str(E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v')
yes('current repaired source and separate retained before source unchanged',pins[canon]=='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'and pins[before]=='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f')
yes('all five jobs and exact chronological351/33 history unchanged',b['post_disposition_jobs']==old['post_disposition_jobs']==history['jobs']and all(history[k]==prior_history[k]for k in history if k!='binding')and history['leader_count']==351 and history['control_count']==33 and prior_review['metadata_review_passed']is True)
yes('failed capture43674 is control evidence and not an invented ordinary job',all(j['session_id']!=43674 for j in b['post_disposition_jobs'])and summary['failed_capture_added_as_ordinary_job']is False)
failure_path=C/'persistent-string-promotion-boundary-preparation-failure-root-disposition-v2.json';failure=doc(failure_path,'33aa5807ab3a1ad92c9fb84f636f38efd9d4a0a17410ea7d48e860da4f63413f')
collection=byref(failure['collection']);outcome=byref(failure['outcome']);request=byref(failure['root_request'])
flags(failure);flags(request);flags(outcome)
yes('root failure retains no completed preparation destination or authority',failure['ordinary_proof_or_audit_command_job_created']is False and failure['prepared_output_directory_created']is False and failure['actual_full_preparation_accepted']is False and failure['gate_issued']is False and failure['compiler_launch_authorized']is False)
template=doc(E/'persistent-string-promotion-boundary-preparation-template-correction-v4/command-template.json','0702dfb50ce9f1c8e29007f3a154d016de68f63b2efd65055926e9bded1c31f3');argv=list(template['argv']);need(argv[-1]is None,'unissued template request hash');argv[-1]=failure['root_request']['sha256']
post=raw(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py','35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3')
names=set('require canon same strict_json integer utc no_acceptance validate_collection'.split());nodes=[copy.deepcopy(n)for n in ast.parse(post).body if isinstance(n,ast.FunctionDef)and n.name in names];need(len(nodes)==8,'exact pure validator definitions')
schema_shape=ast.dump(ast.parse("collection['schema'] == 'hol_remaining100_completed_audit_actual_tool_terminal_collection_v1'",mode='eval').body,include_attributes=False)
exit_shape=ast.dump(ast.parse("result['exit_code'] == 0",mode='eval').body,include_attributes=False);counts={'schema':0,'exit':0}
class Adapt(ast.NodeTransformer):
 def visit_Compare(self,node):
  shape=ast.dump(node,include_attributes=False)
  if shape==schema_shape:counts['schema']+=1;return ast.copy_location(ast.parse("collection['schema'] == 'persistent_string_promotion_boundary_preparation_actual_tool_terminal_collection_v1'",mode='eval').body,node)
  if shape==exit_shape:counts['exit']+=1;return ast.copy_location(ast.parse("result['exit_code'] == 1",mode='eval').body,node)
  return self.generic_visit(node)
module=ast.fix_missing_locations(Adapt().visit(ast.Module(body=nodes,type_ignores=[])));need(counts=={'schema':1,'exit':1},'only two exact failure specializations')
ns={'ROOT':str(R),'json':json,'math':math,'datetime':datetime,'shlex':shlex,'re':re};exec(compile(module,'<frozen full11 schema/actual-exit specialization>','exec',dont_inherit=True,optimize=0),ns)
ns['validate_collection'](collection,argv,outcome)
yes('actual full11 unmodified start all polls exact stdout and exit1 verified',collection['session_id']==43674 and collection['tool_result']['chunk_id']=='9132fb'and len(collection['collections'])==1)
yes('raw start poll and command request exactly match full11 collection',collection['start']==doc(O/'start.json',pins[str(O/'start.json')])and collection['collections'][0]==doc(O/'poll-001.json',pins[str(O/'poll-001.json')])and collection['start']['arguments']==doc(O/'command-request.json',pins[str(O/'command-request.json')])['arguments'])
yes('failed runtime request used unchanged materializer and prior binding',request['binding']==old_ref and request['materializer']['sha256']=='43efb916bc0ecc66a704a8bf9ad2314df7a9eb0a8577308126f287f6c0e87037'and outcome['root_request']==failure['root_request']and outcome['source_arguments']==[argv[5],argv[7],argv[8]])
for value in outcome['files'].values():raw(value['path'],value['sha256'])
declared=doc(D/'declared-input-refs.json',pins[str(D/'declared-input-refs.json')]);completed=doc(D/'checked-input-refs.json',pins[str(D/'checked-input-refs.json')]);inventory=doc(D/'input-inventory.json',pins[str(D/'input-inventory.json')])
rows=[strict(line)for line in raw(D/'first-pass.jsonl',pins[str(D/'first-pass.jsonl')]).splitlines()]
yes('all seven failed-attempt metadata files retained and original4282 declared map exact',set(value['path']for value in outcome['files'].values())|{failure['outcome']['path']}=={str(D/n)for n in ('checked-input-refs.json','declared-input-refs.json','first-pass.jsonl','input-inventory.json','metadata-capture.json','outcome.json','source-arguments.json')}and declared==oldpins and len(inventory)==4282)
yes('complete partial first-pass2337files635171883bytes retained',len(completed)==2337 and len(rows)==2338 and rows[-1]==outcome['failure_observation']and [r['path']for r in rows[:-1]]==sorted(declared)[:2337]and sum(r['bytes_observed']for r in rows)==635171883)
for row in rows[:-1]:
 p=row['path'];need(row['completed']is True and row['error']is None and row['observed_sha256']==row['expected_sha256']==declared[p]==completed[p],'completed retained journal hash join')
 need(row['identity']==inventory[p]['identity']and row['ancestors']==inventory[p]['ancestors']and row['bytes_observed']==inventory[p]['identity']['size'],'completed retained inventory identity join')
failed=rows[-1];need(failed['path']==str(E/'audit-name-promotion-control-f7-literals-v1.py')and failed['expected_sha256']==declared[failed['path']]and failed['bytes_observed']==0 and failed['completed']is False and failed['identity']is None and failed['ancestors']is None,'strict pre-open refusal metadata')
yes('failed leaf remained unread by the rejected first-pass operation',failed['observed_sha256']==sha(b''))
yes('no second pass final identities production preparation or outputs claimed',outcome['second_full_read_count']==outcome['final_identity_check_count']==0 and all(outcome[k]is False for k in ('full_production_prepare_returned','fixed_outputs_complete','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete')))
yes('root post-terminal ancestor observation is not relabeled failure-time identity',failure['failure_time_current_identity_was_not_recorded']is True and failure['post_terminal_comparison_is_not_a_failure_time_snapshot']is True and failure['post_terminal_ancestor_differences']=={str(E):{'nlink':[706,708]}})
yes('binding chronology follows prior binding and preserved root failure',utc(old['recorded_utc'])<utc(failure['recorded_utc'])<utc(b['recorded_utc'])and utc(outcome['finished_utc'])<=utc(collection['recorded_utc'])<=utc(failure['recorded_utc']))
for p,h in expected['source_metadata_checked_files'].items():
 if p.endswith('.json'):
  value=doc(p,h)
  if 'recorded_utc'in value:need(utc(value['recorded_utc'])<=utc(b['recorded_utc']),'binding predates retained control')
yes('binding follows all independently pinned root and peer control timestamps',True)
yes('full unchanged8192 256MiB 2GiB limits retained',census['file_cap']==8192 and census['leaf_cap']==256*2**20 and census['total_cap']==2*2**30 and set(census['leaves'])==set(pins))
for p,row in census['leaves'].items():need(set(row)==set('mode uid gid dev ino nlink size mtime_ns ctime_ns'.split())and all(type(v)is int for v in row.values())and stat.S_ISREG(row['mode'])and row['nlink']==1 and 0<=row['size']<=256*2**20,'recorded canonical stat leaf identity')
total=sum(row['size']for row in census['leaves'].values());maximum=max(row['size']for row in census['leaves'].values())
yes('4406 leaf sizes independently sum to1447178310 within unchanged caps',len(pins)==4406 and total==1447178310==census['total_stat_bytes']==summary['total_stat_bytes']and total<=2*2**30)
yes('stat census remains explicitly declaration-only for payload hashes',census['current_payload_hashes_verified']is False and census['selected_payload_contents_read']is False)
yes('binding references consistent throughout summary census history and freeze',all(v['binding']['path']==binding_ref['path']and v['binding']['sha256']==binding_ref['sha256']for v in (summary,census,history,freeze)))
for name in ('post-disposition-history.json','preparation-result.json','root-one-shot-gate.json'):need(str(E/'persistent-string-promotion-boundary-bindings-v5'/name)not in pins,'future exclusive output in finite inputs')
yes('fixed unused bindings-v5 outputs remain outside retry selection',str(A/'boundary-bindings.draft.json')not in pins)
result={'schema':'persistent_string_promotion_v6_selection_independent_metadata_checks_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'binding':binding_ref,'metadata_review_passed':True,'blocking_findings':[],'checks':checks,'check_count':len(checks),'checked_files':checked,'checked_files_scope':'Independently hashed retained metadata and control/source records only; selected proof-source, archive, compiler, log and build payload bytes were not opened. Prior physical identities and journal digests are retained observations, not current peer rechecks.','input_count':len(pins),'added_input_count':len(added),'total_stat_bytes':total,'maximum_recorded_leaf_bytes':maximum,'expanded_declared_control_descriptors':expanded,'ordinary_job_count':5,'historical_leaders':351,'historical_controls':33,'failed_capture_added_as_ordinary_job':False,'actual_prepare_executed':False,'selected_payload_bytes_or_current_physical_identities_reverified':False,'current_process_resource_lock_or_job_action':False,'proof_acceptance':False,'full_port_complete':False}
result_ref=save('review-details.json',result)
print(json.dumps({'all_passed':True,'result':result_ref,'checks':len(checks),'metadata_files':len(checked),'input_count':len(pins),'total_stat_bytes':total},sort_keys=True))
