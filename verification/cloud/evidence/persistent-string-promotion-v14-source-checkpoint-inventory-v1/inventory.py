"""Finite source checkpoint inventory; no Git, consumers or recursive map expansion."""
import hashlib,json,re,stat
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq')
V=R/'verification';C=V/'cloud';E=C/'evidence'
O=E/'persistent-string-promotion-v14-source-checkpoint-inventory-v1'
H=E/'persistent-string-promotion-v14-combined-peer-held-v1'
I=E/'persistent-string-promotion-v14-combined-source-issuance-independent-v1'
P=E/'persistent-string-promotion-v13-g7-coherent-route-phase-analysis-v2/compact-root-addendum-v1'
M=E/'persistent-string-promotion-v13-g7-mat9-retarget-source-v1'
RC=E/'persistent-string-promotion-v14-combined-source-root-v1'
RM=E/'persistent-string-promotion-v13-g7-mat9-root-v1'
EXCLUDED=[E/'persistent-string-promotion-v13-g7-mat9-resolved-source-v1',E/'persistent-string-promotion-boundary-selection-v12-draft']
LIMIT=16*1024*1024
observed={};claims={};checks=[]

def need(ok,label):
 if not ok:raise AssertionError(label)
 checks.append(label)
def sha(b):return hashlib.sha256(b).hexdigest()
def encode(d):return(json.dumps(d,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def pairs(rows):
 d={}
 for k,v in rows:
  if k in d:raise ValueError('duplicate JSON key')
  d[k]=v
 return d
def parse(b):return json.loads(b,object_pairs_hook=pairs,parse_constant=lambda x:(_ for _ in ()).throw(ValueError(x)))
def normalize(value,base=R):
 need(type(value)is str and value and str(PurePosixPath(value))==value and '..'not in PurePosixPath(value).parts,'canonical selected path syntax')
 p=Path(value)if value.startswith('/')else base/value
 need(p.is_absolute()and p.is_relative_to(V),'finite verification source path '+str(p))
 need(not any(p==x or p.is_relative_to(x)for x in EXCLUDED),'excluded active work not selected '+str(p))
 need(p!=V/'RESULTS.json','unchanged RESULTS excluded from staging/support')
 return p
def inspect(p):
 p=normalize(str(p));need(p.suffix in {'.json','.py','.md','.txt'},'ordinary source/metadata extension '+str(p))
 for q in [p,*p.parents]:need(not stat.S_ISLNK(q.lstat().st_mode),'no source symlink '+str(q))
 s=p.lstat();need(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=LIMIT,'bounded ordinary source/metadata '+str(p))
 return s
def raw(p,expected=None):
 p=normalize(str(p));s=inspect(p)
 with p.open('rb')as f:b=f.read(LIMIT+1)
 need(len(b)==s.st_size<=LIMIT,'bounded source read '+str(p));b.decode('utf-8');need(b'\0'not in b,'text source/metadata '+str(p))
 d={'sha256':sha(b),'bytes':len(b)}
 if expected is not None:
  need(d['sha256']==expected['sha256'],'exact declared source pin '+str(p))
  if 'bytes'in expected:need(d['bytes']==expected['bytes'],'exact declared source bytes '+str(p))
 need(str(p)not in observed or observed[str(p)]==d,'same bytes across finite reads '+str(p));observed[str(p)]=d
 return b
def doc(p,expected=None):return parse(raw(p,expected))
def claim(p,d,origin):
 p=normalize(str(p));need(type(d)is dict and type(d.get('sha256'))is str and re.fullmatch('[0-9a-f]{64}',d['sha256'])is not None,'typed declared digest '+str(p))
 if 'bytes'in d:need(type(d['bytes'])is int and 0<=d['bytes']<=LIMIT,'typed declared source length '+str(p))
 normalized={k:d[k]for k in ['sha256','bytes']if k in d}
 if str(p)in claims:
  old=claims[str(p)]['pin'];need(old['sha256']==normalized['sha256']and('bytes'not in old or 'bytes'not in normalized or old['bytes']==normalized['bytes']),'consistent repeated declaration '+str(p))
  old.update(normalized);claims[str(p)]['origins'].append(origin)
 else:claims[str(p)]={'pin':normalized,'origins':[origin]}
def ref(d,origin):
 need(type(d)is dict and {'path','sha256'}<=set(d)<= {'path','sha256','bytes'},'closed fixed source descriptor '+origin)
 claim(d['path'],d,origin)
def pinmap(d,origin,base=R):
 need(type(d)is dict and len(d)<=128,'finite explicit pin map, no900 following '+origin)
 for p,v in d.items():
  if type(v)is str:claim(normalize(p,base),{'sha256':v},origin)
  else:
   need(type(v)is dict,'typed finite pin entry '+origin)
   q=v.get('path',str(normalize(p,base)))
   if 'path'in v:need(normalize(v['path'])==normalize(p,base),'descriptor/key path join '+origin)
   claim(q,v,origin)
def descriptor_map(d,origin):
 need(type(d)is dict and len(d)<=32,'finite named source descriptors '+origin)
 for k,v in d.items():ref(v,origin+':'+k)
def link_freeze(freeze,manifest_path,manifest_sha):
 candidates=[freeze[k]for k in ['manifest','source_manifest']if k in freeze]
 need(len(candidates)==1,'one frozen manifest link '+str(manifest_path))
 d=candidates[0];need(d['path']==str(manifest_path)and d['sha256']==manifest_sha,'exact freeze/manifest join '+str(manifest_path))
 for k,v in freeze.items():
  if type(v)is dict and {'path','sha256'}<=set(v)<= {'path','sha256','bytes'}:ref(v,'freeze:'+str(manifest_path)+':'+k)

PACKETS=[
 {'name':'held_combined_peer','root':H,'manifest':'manifest.json','manifest_sha':'9b7b5e9bc4fc41fd665187d6bea4f468797d516cc4f43d5daf0c189512e9ce03','freeze_sha':'b092f213c4aa89747612f0063c1d3084d89e6f80189f8164c0908b941e541f02','mode':'txt','allow_sha':'dc3da6990e29d9f004e134a86aa2c1207c2a7149ea2c805b57f0ee94bbe6dfda','count':30},
 {'name':'actual_issuance_peer','root':I,'manifest':'manifest.json','manifest_sha':'2de10c6d7a0cbdec889d8138729d6c53fadb85220248ebcb34bad3abf1aab7ac','freeze_sha':'36e46b3f3bc504214160bb37d66d34952d0ffecf15adfce423d4faf5c8a57957','mode':'txt','allow_sha':'6c35dc5ae9c247e151da75534bd569fedfb35a43a5def691f0421017a9bb0422','count':31},
 {'name':'compact_root_addendum','root':P,'manifest':'manifest.json','manifest_sha':'682ab647001f132fe00b0bc2bd6cde3d7c53e4bdd8f9db65c498858eb81ddff7','freeze_sha':'6b986fb87d8fc7fc659126471ec4d385049ac054c82499ccbf507824f3191f29','mode':'txt','allow_sha':'b5b0e5e79e2da789571d4a0cbd25e09e8d6cfb423ac2f4eb57375bc9feed9290','count':17},
 {'name':'MAT9_frozen_staged_source','root':M,'manifest':'source-manifest.json','manifest_sha':'36697b6d635adc63de58dffe1b8de85fe635a9430def0a4b8380b8ef4f607f52','freeze_sha':'fbaf546df7a31e75b015034ea77b43c73b8f310d943eafd81a1a06232ee51e0f','mode':'freeze_absolute','count':13},
 {'name':'MAT9_frozen_staged_peer','root':M/'independent-v1','manifest':'source-manifest.json','manifest_sha':'ea5d21db4e0cfd2682b92a83b4504dfbff01542d18bd2b269335df790455904f','freeze_sha':'0702988ab62ac0b8a99cf2444b600a43100788cd72ddbbcb0146b1697f9a7089','mode':'peer_relative_plus_seal','count':17},
]
groups={};packet_seals={}
for row in PACKETS:
 base=row['root'];mp=base/row['manifest'];fp=base/'freeze.json'
 claim(mp,{'sha256':row['manifest_sha']},'fixed packet manifest');claim(fp,{'sha256':row['freeze_sha']},'fixed packet freeze')
 manifest=doc(mp,{'sha256':row['manifest_sha']});freeze=doc(fp,{'sha256':row['freeze_sha']});link_freeze(freeze,mp,row['manifest_sha'])
 if row['mode']=='txt':
  ap=base/'commit-allowlist.txt';claim(ap,{'sha256':row['allow_sha']},'fixed packet own allowlist');lines=raw(ap,{'sha256':row['allow_sha']}).decode().splitlines()
  need(all(x and not x.startswith('/')for x in lines),'repo-relative selected text allowlist')
  paths=[normalize(x)for x in lines]
  if 'own_added_file_allowlist'in manifest:need(lines==manifest['own_added_file_allowlist'],'manifest exact text allowlist')
  else:need(set(paths)=={normalize(x,base)for x in manifest['own_packet_allowlist']},'packet-relative manifest own list join')
 elif row['mode']=='freeze_absolute':
  paths=[normalize(x)for x in freeze['own_packet_allowlist']]
  need(set(paths)=={normalize(x)for x in manifest['own_packet_allowlist']}|{mp,fp,base/'seal-tool-return.json'},'MAT parent frozen13 exact extension')
 else:
  own=manifest['own_finite_files'];need(len(own)==14 and freeze['frozen_own_file_count_including_manifest_and_freeze']==16,'MAT peer finite14 plus2 frozen seal files')
  need(freeze['trailing_tool_return']=='seal-tool-return.json (outside self-hashing closure)','MAT peer explicit trailing return')
  paths=[normalize(x,base)for x in own]+[mp,fp,base/'seal-tool-return.json']
 need(len(paths)==len(set(paths))==row['count'],'exact selected packet count '+row['name'])
 need(all(x.is_relative_to(base)for x in paths),'own packet path confinement '+row['name']);groups[row['name']]=paths
 packet_seals[row['name']]={'manifest':{'path':str(mp),'sha256':row['manifest_sha']},'freeze':{'path':str(fp),'sha256':row['freeze_sha']},'count':len(paths),'allowlist_derivation':row['mode']}
 # Only these explicit shallow maps are authenticated. Never chase maps inside their leaves.
 for key in ['own_analysis_files','independent_finite_packet','independent_contract_packet','authenticated_source_metadata','checked_source_metadata_reconfirmed','checked_files','offline_audit_checked_files']:
  if key in manifest:pinmap(manifest[key],row['name']+':'+key)
 if 'artifacts'in manifest:pinmap(manifest['artifacts'],row['name']+':artifacts',base)
 if 'offline_source_review_provenance'in manifest:descriptor_map(manifest['offline_source_review_provenance'],row['name']+':offline_provenance')

groups['root_combined_issuance']=[RC/n for n in ['issue.py','generation.json','issuance-tool-return.json','resource-advisory.json']]
groups['root_MAT9_placement']=[RM/n for n in ['review.py','source-review-tool-return.json','place.py','pure-derivation.json','generation.json','placement-tool-return.json']]
groups['canonical_combined_reviews']=[C/'persistent-string-promotion-recovery-independent-source-review-v14.json',C/'persistent-string-promotion-recovery-root-source-review-v14.json']
api=C/'persistent-string-promotion-v13-g7-mat9-builder-root-source-review-v1.json';mat=E/'persistent-string-promotion-boundary-builder-source-v9/materialize_boundary.py'
groups['root_MAT9_builder_API']=[api];groups['actual_MAT9_source']=[mat]
groups['status_documents']=[V/'STATUS.md',V/'CLOUD_HANDOFF.json',C/'CONTINUE.md',C/'PROGRESS.md']
for p,h in [
 (RC/'generation.json','a88af8205d026fecd69ca5acd4a5d1afbe5cc6e844c29070bdd180628f6af2a8'),
 (RC/'issuance-tool-return.json','ddb1848555ecee2449e212e1c5002cd0f523cc66dec9fe7d00e704dd77ff4a3d'),
 (groups['canonical_combined_reviews'][0],'84dd7a0aa52e34116c5b3ada20ca52965c02149d2119d04c96521a8dd1086010'),
 (groups['canonical_combined_reviews'][1],'016f45ba49d0d52f9a37f38be1aec2abfd306eefe80a3af11d7546b9be7a1540'),
 (api,'f35b6f357c354d1db358cfe2796e7711cdaba5e727e0a3697cc9cfeb1bdd90a5'),
 (mat,'3f5ca42afef8c951f974ffbde208ed73bb4eb373c67ea71aadbacfd4854dce2c')]:claim(p,{'sha256':h},'root supplied actual canonical/source metadata pin')
api_doc=doc(api,claims[str(api)]['pin'])
for key in ['checked_files','offline_audit_checked_files']:
 if key in api_doc:pinmap(api_doc[key],'root MAT9 API:'+key)
selected={};overlaps=[]
for name,paths in groups.items():
 for p in paths:
  p=normalize(str(p))
  if str(p)in selected:overlaps.append({'path':str(p),'groups':[selected[str(p)],name]})
  else:selected[str(p)]=name
need(len(selected)==126 and not overlaps,'exact126 disjoint requested checkpoint paths')
all_paths=sorted(set(selected)|set(claims))
missing=[];sizes={}
for p in all_paths:
 try:sizes[p]=inspect(p).st_size
 except FileNotFoundError:missing.append(p)
need(sum(sizes.values())<=128*1024*1024,'finite selected plus shallow-support byte budget')
need(not missing,'no missing selected or fixed source metadata')
for p in all_paths:raw(p,claims[p]['pin']if p in claims else None)
root_extras={}
for name,base in [('root_combined_issuance',RC),('root_MAT9_placement',RM)]:
 actual={p.name for p in base.iterdir()};expected={p.name for p in groups[name]}
 root_extras[name]={'missing_names':sorted(expected-actual),'unselected_names':sorted(actual-expected)}
 need(actual==expected,'exact stable named root directory '+name)
group_rows={name:{'count':len(paths),'bytes':sum(observed[str(p)]['bytes']for p in paths),'paths':[str(p.relative_to(R))for p in sorted(paths)]}for name,paths in groups.items()}
content={str(Path(p).relative_to(R)):{**observed[p],'group':selected[p],'externally_declared_pin':p in claims}for p in sorted(selected)}
support={str(Path(p).relative_to(R)):{**observed[p],'claim_origins':claims[p]['origins']}for p in sorted(claims)if p not in selected}
handoff=parse(raw(V/'CLOUD_HANDOFF.json'))
flags=[]
def full_flags(x,path='$'):
 if type(x)is dict:
  for k,v in x.items():
   if k=='full_port_complete':flags.append({'json_path':path+'.'+k,'value':v});need(v is False,'handoff full port remains false')
   full_flags(v,path+'.'+k)
 elif type(x)is list:
  for n,v in enumerate(x):full_flags(v,path+'['+str(n)+']')
full_flags(handoff)
need(bool(flags),'handoff contains explicit full-port false status')
inventory={
 'schema':'promotion_v14_finite_source_checkpoint_inventory_v1',
 'checkpoint_inventory_passed':True,'blocking_findings':[],
 'reported_git_head':'c971ec66','git_head_independently_queried':False,'git_commands_executed':False,
 'selected_file_count':len(content),'selected_file_bytes':sum(v['bytes']for v in content.values()),
 'selected_files':content,'groups':group_rows,'authenticated_packet_seals':packet_seals,
 'shallow_seal_support_metadata':support,'support_file_count_not_selected':len(support),
 'support_file_bytes_not_selected':sum(v['bytes']for v in support.values()),
 'declared_pin_count':len(claims),'selected_files_without_prior_declared_digest':[p for p,v in content.items()if not v['externally_declared_pin']],
 'missing_selected_or_support_files':missing,'overlapping_selected_paths':overlaps,
 'named_root_directory_comparison':root_extras,
 'extraneous_scan_scope':'Only exact supplied packet allowlists and the two named root directories; no repository-wide or active-directory traversal.',
 'excluded_work':['Active MAT9 resolved/concrete packet and all descendants','Active D12 work','verification/RESULTS.json','Proof payloads, archives, binaries and the900-source map'],
 'excluded_known_prefixes':[str(p)for p in EXCLUDED],
 'status_document_scope':'Root-held stable snapshots of STATUS.md,CLOUD_HANDOFF.json,cloud/CONTINUE.md,cloud/PROGRESS.md; no status edits.',
 'handoff_full_port_flags':flags,'check_count':len(checks),
 'source_or_metadata_only':True,'recursive_checked_map_expansion':False,
 'provider_consumer_proof_or_archive_execution':False,'new_runtime_or_physical_capture_observation':False,
 'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
data=encode(inventory)
with (O/'inventory.json').open('xb')as f:f.write(data)
with (O/'checkpoint-content-allowlist.txt').open('x')as f:f.write('\n'.join(sorted(content))+'\n')
print(json.dumps({'inventory_sha256':sha(data),'selected_file_count':len(content),'selected_file_bytes':inventory['selected_file_bytes'],'support_file_count_not_selected':len(support),'support_file_bytes_not_selected':inventory['support_file_bytes_not_selected'],'missing':len(missing),'root_extraneous':0,'checks':len(checks),'git_commands_executed':False,'full_port_complete':False},sort_keys=True))
