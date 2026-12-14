"""Independent finite source checkpoint check; no repository code is executed."""
import hashlib,json,stat
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');V=R/'verification';C=V/'cloud';E=C/'evidence'
O=E/'persistent-string-promotion-v14-source-checkpoint-inventory-v1';D=O/'independent-v1'
H=E/'persistent-string-promotion-v14-combined-peer-held-v1'
I=E/'persistent-string-promotion-v14-combined-source-issuance-independent-v1'
P=E/'persistent-string-promotion-v13-g7-coherent-route-phase-analysis-v2/compact-root-addendum-v1'
M=E/'persistent-string-promotion-v13-g7-mat9-retarget-source-v1'
LIMIT=16*1024*1024;MAX_TOTAL=128*1024*1024
EXCLUDED=(E/'persistent-string-promotion-v13-g7-mat9-resolved-source-v1',E/'persistent-string-promotion-boundary-selection-v12-draft')
checks=[];cache={};claims={};groups={}
def ck(condition,label):
 if not condition:raise AssertionError(label)
 checks.append(label)
def strict_pairs(pairs):
 d={}
 for k,v in pairs:
  if k in d:raise ValueError('duplicate key')
  d[k]=v
 return d
def parse(b):return json.loads(b,object_pairs_hook=strict_pairs,parse_constant=lambda s:(_ for _ in ()).throw(ValueError(s)))
def path(value,base=R):
 ck(type(value)is str and bool(value),'string path')
 q=PurePosixPath(value);ck(str(q)==value and '..'not in q.parts,'canonical lexical path')
 p=Path(value)if q.is_absolute()else base/value
 ck(p.is_relative_to(V) and p!=V/'RESULTS.json','verification source scope')
 ck(not any(p==x or p.is_relative_to(x)for x in EXCLUDED),'active work excluded by lexical path')
 ck(p.suffix in {'.json','.py','.txt','.md'},'ordinary source/metadata type')
 return p
def descriptor(b):return {'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def read(p):
 p=path(str(p))
 if p in cache:return cache[p]
 for q in [p,*p.parents]:ck(not stat.S_ISLNK(q.lstat().st_mode),'no symlink ancestor')
 s=p.lstat();ck(stat.S_ISREG(s.st_mode) and s.st_nlink==1 and 0<=s.st_size<=LIMIT,'bounded regular source')
 with p.open('rb')as f:
  opened=f.fileno()
  import os
  fs=os.fstat(opened);b=f.read(LIMIT+1);fe=os.fstat(opened)
 t=p.lstat()
 ident=lambda z:(z.st_dev,z.st_ino,z.st_size,z.st_mtime_ns,z.st_ctime_ns)
 ck(ident(s)==ident(fs)==ident(fe)==ident(t) and len(b)==s.st_size,'stable bounded read')
 b.decode('utf-8');ck(b'\0'not in b,'UTF8 text without NUL')
 cache[p]=b;ck(sum(len(x)for x in cache.values())<=MAX_TOTAL,'aggregate finite byte bound')
 return b
def claim(p,pin):
 p=path(str(p));pin={'sha256':pin}if type(pin)is str else pin
 ck(type(pin)is dict and type(pin.get('sha256'))is str and len(pin['sha256'])==64 and set(pin['sha256'])<=set('0123456789abcdef'),'SHA256 descriptor')
 normalized={k:pin[k]for k in ['sha256','bytes']if k in pin}
 if 'bytes'in normalized:ck(type(normalized['bytes'])is int and 0<=normalized['bytes']<=LIMIT,'typed source size')
 if p in claims:
  ck(all(k not in claims[p] or claims[p][k]==v for k,v in normalized.items()),'cross declaration consistency')
  claims[p].update(normalized)
 else:claims[p]=normalized
def ref(d):
 ck(type(d)is dict and {'path','sha256'}<=set(d)<={'path','sha256','bytes'},'closed fixed descriptor')
 claim(d['path'],d)
def check_pin(p):
 observed=descriptor(read(p));ck(all(observed[k]==v for k,v in claims[p].items()),'declared byte pin matches')
 return observed
def fixed_doc(p,h):
 claim(p,h);check_pin(p);return parse(read(p))
rows=[
 ('held',H,'manifest.json','9b7b5e9bc4fc41fd665187d6bea4f468797d516cc4f43d5daf0c189512e9ce03','b092f213c4aa89747612f0063c1d3084d89e6f80189f8164c0908b941e541f02','dc3da6990e29d9f004e134a86aa2c1207c2a7149ea2c805b57f0ee94bbe6dfda',30),
 ('issuance',I,'manifest.json','2de10c6d7a0cbdec889d8138729d6c53fadb85220248ebcb34bad3abf1aab7ac','36e46b3f3bc504214160bb37d66d34952d0ffecf15adfce423d4faf5c8a57957','6c35dc5ae9c247e151da75534bd569fedfb35a43a5def691f0421017a9bb0422',31),
 ('phase',P,'manifest.json','682ab647001f132fe00b0bc2bd6cde3d7c53e4bdd8f9db65c498858eb81ddff7','6b986fb87d8fc7fc659126471ec4d385049ac054c82499ccbf507824f3191f29','b5b0e5e79e2da789571d4a0cbd25e09e8d6cfb423ac2f4eb57375bc9feed9290',17),
 ('MAT_parent',M,'source-manifest.json','36697b6d635adc63de58dffe1b8de85fe635a9430def0a4b8380b8ef4f607f52','fbaf546df7a31e75b015034ea77b43c73b8f310d943eafd81a1a06232ee51e0f',None,13),
 ('MAT_peer',M/'independent-v1','source-manifest.json','ea5d21db4e0cfd2682b92a83b4504dfbff01542d18bd2b269335df790455904f','0702988ab62ac0b8a99cf2444b600a43100788cd72ddbbcb0146b1697f9a7089',None,17)]
support_fields=['own_analysis_files','independent_finite_packet','independent_contract_packet','authenticated_source_metadata','checked_source_metadata_reconfirmed','checked_files','offline_audit_checked_files']
def map_claims(m,base=R):
 ck(type(m)is dict and len(m)<=128,'explicit finite map cap before following')
 for k,v in m.items():
  p=path(k,base)
  if type(v)is dict and 'path'in v:ck(path(v['path'])==p,'map key/path join')
  claim(p,v)
seals={}
for name,base,mn,mh,fh,ah,count in rows:
 mp=base/mn;fp=base/'freeze.json';m=fixed_doc(mp,mh);f=fixed_doc(fp,fh)
 links=[f[k]for k in ('manifest','source_manifest')if k in f]
 ck(len(links)==1 and links[0]['path']==str(mp)and links[0]['sha256']==mh,'freeze links selected manifest')
 for value in f.values():
  if type(value)is dict and {'path','sha256'}<=set(value)<={'path','sha256','bytes'}:ref(value)
 if ah:
  ap=base/'commit-allowlist.txt';claim(ap,ah);check_pin(ap);lines=read(ap).decode().splitlines()
  ck(all(x and not x.startswith('/')for x in lines),'nonempty relative allowlist')
  selected=[path(x)for x in lines]
  expected=[path(x)for x in m['own_added_file_allowlist']]if 'own_added_file_allowlist'in m else[path(x,base)for x in m['own_packet_allowlist']]
  ck(set(selected)==set(expected),'TXT/manifest own list equality')
 elif name=='MAT_parent':
  selected=[path(x)for x in f['own_packet_allowlist']]
  ck(set(selected)=={path(x)for x in m['own_packet_allowlist']}|{mp,fp,base/'seal-tool-return.json'},'parent source own10 plus three seal files')
 else:
  ck(len(m['own_finite_files'])==14 and f['frozen_own_file_count_including_manifest_and_freeze']==16,'peer14 plus manifest/freeze')
  ck(f['trailing_tool_return']=='seal-tool-return.json (outside self-hashing closure)','trailing return explicitly outside frozen closure')
  selected=[path(x,base)for x in m['own_finite_files']]+[mp,fp,base/'seal-tool-return.json']
 ck(len(selected)==len(set(selected))==count and all(x.is_relative_to(base)for x in selected),'exact confined packet selection')
 groups[name]=selected;seals[name]={'manifest':{'path':str(mp),**descriptor(read(mp))},'freeze':{'path':str(fp),**descriptor(read(fp))},'count':count}
 for key in support_fields:
  if key in m:map_claims(m[key])
 if 'artifacts'in m:map_claims(m['artifacts'],base)
 if 'offline_source_review_provenance'in m:
  ck(len(m['offline_source_review_provenance'])==16,'held exact sixteen descriptors')
  for d in m['offline_source_review_provenance'].values():ref(d)
RC=E/'persistent-string-promotion-v14-combined-source-root-v1';RM=E/'persistent-string-promotion-v13-g7-mat9-root-v1'
groups['root_combined']=[RC/x for x in ['issue.py','generation.json','issuance-tool-return.json','resource-advisory.json']]
groups['root_MAT']=[RM/x for x in ['review.py','source-review-tool-return.json','place.py','pure-derivation.json','generation.json','placement-tool-return.json']]
groups['canonical']=[C/'persistent-string-promotion-recovery-independent-source-review-v14.json',C/'persistent-string-promotion-recovery-root-source-review-v14.json']
api=C/'persistent-string-promotion-v13-g7-mat9-builder-root-source-review-v1.json';mat=E/'persistent-string-promotion-boundary-builder-source-v9/materialize_boundary.py'
groups['root_API']=[api];groups['MAT_source']=[mat]
groups['status']=[V/'STATUS.md',V/'CLOUD_HANDOFF.json',C/'CONTINUE.md',C/'PROGRESS.md']
for p,h in [(RC/'generation.json','a88af8205d026fecd69ca5acd4a5d1afbe5cc6e844c29070bdd180628f6af2a8'),(RC/'issuance-tool-return.json','ddb1848555ecee2449e212e1c5002cd0f523cc66dec9fe7d00e704dd77ff4a3d'),(groups['canonical'][0],'84dd7a0aa52e34116c5b3ada20ca52965c02149d2119d04c96521a8dd1086010'),(groups['canonical'][1],'016f45ba49d0d52f9a37f38be1aec2abfd306eefe80a3af11d7546b9be7a1540'),(api,'f35b6f357c354d1db358cfe2796e7711cdaba5e727e0a3697cc9cfeb1bdd90a5'),(mat,'3f5ca42afef8c951f974ffbde208ed73bb4eb373c67ea71aadbacfd4854dce2c')]:claim(p,h)
api_doc=parse(read(api))
for key in ['checked_files','offline_audit_checked_files']:
 if key in api_doc:map_claims(api_doc[key])
all_selected=[p for ps in groups.values()for p in ps];selected=set(all_selected)
ck(len(all_selected)==len(selected)==126,'126 disjoint selected files independently derived')
support=set(claims)-selected;ck(len(support)==28 and len(support)<=128,'finite separate shallow support union before following')
for p in sorted(selected|set(claims)):
 read(p)
 if p in claims:check_pin(p)
selected_map={str(p.relative_to(R)):descriptor(read(p))for p in sorted(selected)}
support_map={str(p.relative_to(R)):descriptor(read(p))for p in sorted(support)}
ck(sum(x['bytes']for x in selected_map.values())==2731193,'selected exact byte count')
ck(sum(x['bytes']for x in support_map.values())==7827928,'support exact byte count')
parent=fixed_doc(O/'inventory.json','98321edb8d62c380f0ff0cbd1bd33a9e754cdc650246e4605e3c174ccf6c743c')
projection=lambda m:{k:{n:v[n]for n in ['sha256','bytes']}for k,v in m.items()}
ck(projection(parent['selected_files'])==selected_map,'parent exact selected path/hash/size map equality')
ck(projection(parent['shallow_seal_support_metadata'])==support_map,'parent exact shallow support map equality')
ck(read(O/'checkpoint-content-allowlist.txt').decode().splitlines()==sorted(selected_map),'parent exact content allowlist equality')
ck(parent['checkpoint_inventory_passed']is True and parent['blocking_findings']==[],'parent inventory success shape')
for flag in ['execution_authorization','runtime_admission','proof_acceptance','full_port_complete','git_commands_executed','git_head_independently_queried','recursive_checked_map_expansion','provider_consumer_proof_or_archive_execution','new_runtime_or_physical_capture_observation']:
 ck(parent[flag]is False,'parent no unsupported authority '+flag)
flags=[]
def visit(x):
 if type(x)is dict:
  for k,v in x.items():
   if k=='full_port_complete':flags.append(v);ck(v is False,'handoff explicit full_port_complete false')
   visit(v)
 elif type(x)is list:
  for v in x:visit(v)
visit(parse(read(V/'CLOUD_HANDOFF.json')));ck(len(flags)==61,'61 explicit handoff full_port flags')
comparison=fixed_doc(O/'root-comparison.json','025a66d8dda18993fdc11980c5b78d969a5ddac03af2a2cced0975ff27e1afcb')
ck(comparison['exact_path_sha256_byte_map_equal']is True and comparison['root_extra_five_control_files_reviewed']is False,'root comparison narrow recorded scope')
report={
 'schema':'promotion_v14_source_checkpoint_independent_review_v1','source_review_passed':True,'checkpoint_map_review_passed':True,'blocking_findings':[],
 'scope':'Independent allowlist derivation, finite source/metadata hashing and frozen seal joins; no Git, runtime, proof or current capture authority.',
 'selected_file_count':126,'selected_file_bytes':2731193,'selected_files':selected_map,
 'shallow_support_file_count':28,'shallow_support_file_bytes':7827928,'shallow_support_files':support_map,
 'group_counts':{k:len(v)for k,v in groups.items()},'authenticated_seals':seals,
 'parent_inventory':{'path':str(O/'inventory.json'),**descriptor(read(O/'inventory.json'))},
 'parent_content_allowlist':{'path':str(O/'checkpoint-content-allowlist.txt'),**descriptor(read(O/'checkpoint-content-allowlist.txt'))},
 'parent_root_comparison':{'path':str(O/'root-comparison.json'),**descriptor(read(O/'root-comparison.json'))},
 'excluded_prefixes':[str(p)for p in EXCLUDED],'excluded_RESULTS':str(V/'RESULTS.json'),
 'status_scope':'The four authorized snapshots are hashed; all 61 full_port_complete fields in CLOUD_HANDOFF are false. No status edit or proof validation.',
 'limitations':['No recursive expansion of 900-source or physical capture maps.','No directory traversal, repository status/HEAD query, root extra five controls or active MAT9/D12 read.','Finite byte observations do not establish current physical payload identity or proof completion.','Parent root comparison is authenticated metadata; independent equality to the parent126 inventory is checked here.'],
 'check_count':len(checks),'semantic_rejection_count':0,'git_commands_executed':False,'repository_code_executed':False,'provider_consumer_or_proof_execution':False,'new_physical_capture':False,
 'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(report,sort_keys=True,indent=2)+'\n').encode()
with (D/'review.json').open('xb')as f:f.write(b)
print(json.dumps({'review':{'path':str(D/'review.json'),**descriptor(b)},'check_count':len(checks),'selected_count':126,'selected_bytes':2731193,'shallow_support_count':28,'shallow_support_bytes':7827928,'full_port_complete':False},sort_keys=True))
