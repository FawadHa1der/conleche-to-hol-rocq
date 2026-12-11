"""Actual finite JSON joins with owned fictional payload bindings; no runtime replay."""
import ast,copy,hashlib,json,re,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=Path(__file__).parent
checks=[];checked={};cache={}
def ck(v,m):
 assert v,m
 checks.append(m)
def require(v,m):
 if not v:raise ValueError(m)
def same(a,b):return json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False)
def refuse(f,m):
 try:f()
 except (ValueError,KeyError,TypeError):checks.append(m)
 else:raise AssertionError(m)
def raw(p,sha):
 p=Path(p);s=p.lstat();assert p.is_relative_to(C)and p.resolve(strict=True)==p and stat.S_ISREG(s.st_mode)and s.st_size<=16*2**20;b=p.read_bytes();assert len(b)==s.st_size and hashlib.sha256(b).hexdigest()==sha;checked[str(p)]=sha;return b
def metadata(path,digest):
 key=(str(path),digest)
 if key not in cache:
  assert Path(path).suffix=='.json';cache[key]=json.loads(raw(path,digest))
 return copy.deepcopy(cache[key])
source=raw(D/'source_migration_v13.draft.py','b62997ab33ec7ed605cad3a560cb333ec1b6e4e6e6c0c6688e4acdcbfd46f3ed').decode();tree=ast.parse(source)
names={'v10_ref','v10_doc','v10_rejected_fixture','V13PreparationHistoricalSourceView','_v13_preparation_provenance','v13_require_activation','v13_static_provenance','v13_preparation_provenance'}
nodes=[]
for n in tree.body:
 if isinstance(n,ast.Assign):
  for call in ast.walk(n.value):
   if isinstance(call,ast.Call):assert isinstance(call.func,ast.Name)and call.func.id in ('Path','str')
  nodes.append(n)
 elif isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in names:nodes.append(n)
ns={'ROOT':R,'CLOUD':C,'E':str(E),'Path':Path,'json':json,'hashlib':hashlib,'re':re,'require':require,'same_json':same}
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<selected new static migration predicates>','exec'),ns)
class Snapshot:
 def __init__(self):self.calls=[]
 def json(self,p,d=None):self.calls.append(('json',str(p),d));return metadata(p,d)
 def file(self,p,d=None):ns['v10_ref']({'path':str(p),'sha256':d});self.calls.append(('file',str(p),d));return d
class BoundOnly:
 def __init__(self):self.calls=[]
 def json(self,p,d=None):self.calls.append(('json',str(p),d));return metadata(p,d)
 def bind(self,p,d,retain=True,gate=False):ns['v10_ref']({'path':str(p),'sha256':d});self.calls.append(('bind',str(p),d,retain,gate));return b'fictional source/archive payload'
prefix_ref={'path':str(E/'persistent-string-promotion-generation7-completed-history-prefix-v1/history.json'),'sha256':'ca3a3e78aeed9f9671a38960ca34c1e8c4f5455c1eb7a43d1dfe0dde36fc32e5'}
history=metadata(prefix_ref['path'],prefix_ref['sha256'])
ck(len(history['jobs'])==13 and history['issuer']=='source_candidate'and history['all_jobs_since_disposition_listed']is False,'real incomplete source prefix remains non-authoritative')
ck(all(v is not None for v in ns['V13_STATIC_PROVENANCE'].values()),'all eight actual static descriptors filled')
ns['v13_require_activation']();checks.append('concrete static activation shape passes')
for mode,cls in [('snapshot',Snapshot),('bound',BoundOnly)]:
 reader=cls();values=ns['v13_static_provenance'](reader)
 ck(set(values)==set(ns['V13_STATIC_PROVENANCE']),'all actual static JSON records checked '+mode)
 ck(values['canonical_promotion']['candidate_compiled']is False,'actual canonical promotion remains uncompiled '+mode)
 provenance=ns['v13_preparation_provenance'](reader,history)
 ck(provenance['before_source']=={'path':ns['V13_PREP_BEFORE'],'sha256':ns['V13_PREP_OLD']},'actual G7 archive membership selects exact retained Preparation '+mode)
 view=ns['V13PreparationHistoricalSourceView'](reader,mode,provenance);view.file(ns['V13_PREP_SOURCE'],ns['V13_PREP_OLD'])
 ck(reader.calls[-1][1:3]==(ns['V13_PREP_BEFORE'],ns['V13_PREP_OLD']),'correct ordinary fictional reader used '+mode)
 ck(any(row[1:3]==(ns['V13_PREP_SOURCE'],ns['V13_PREP_NEW'])for row in reader.calls),'static promotion current Preparation digest reaches unwrapped reader '+mode)
 ck(any(row[1:3]==(ns['V13_ARCHIVE']['path'],ns['V13_ARCHIVE']['sha256'])for row in reader.calls),'archive raw-binding request is recorded without physical archive read '+mode)
 if mode=='bound':ck(all(row[-2:]==(False,False)for row in reader.calls if row[0]=='bind'),'BoundOnly uses retainFalse ordinary inputs')
def mutate(ref,edit,call,label):
 key=(ref['path'],ref['sha256']);saved=copy.deepcopy(cache[key]);edit(cache[key])
 try:refuse(call,label)
 finally:cache[key]=saved
static=lambda:ns['v13_static_provenance'](Snapshot())
provenance=lambda:ns['v13_preparation_provenance'](Snapshot(),history)
promotion=ns['V13_STATIC_PROVENANCE']['canonical_promotion']
mutate(promotion,lambda v:v.update(candidate_compiled=True),static,'fictional upgrade to compiled candidate rejected')
mutate(promotion,lambda v:v['current_sources']['AguaLArenaNameStringPromotionPreparation'].update(sha256=ns['V13_PREP_OLD']),static,'replayed old Preparation source in current694 map rejected')
mutate(promotion,lambda v:v.update(physically_checked_current_source_bytes=v['physically_checked_current_source_bytes']+1),static,'wrong physical source-byte sum rejected')
mutate(promotion,lambda v:v.update(insertion_byte_offset=True),static,'boolean insertion offset rejected')
mutate(ns['V13_STATIC_PROVENANCE']['v7_root_preservation_disposition'],lambda v:v.update(preserved_by_sessions=[20696]),static,'wrong preserving session rejected')
mutate(ns['V13_STATIC_PROVENANCE']['v7_independent_preservation_review'],lambda v:v['checked_files'].pop(ns['V13_PREP_MANIFEST']),static,'omitted peer archive anchor rejected')
mutate(ns['V13_STATIC_PROVENANCE']['v7_root_actual_review'],lambda v:v.update(terminal_validation_variant='generic shell equivalence'),static,'generic shell normalization scope rejected')
bad=copy.deepcopy(history);bad['jobs'][-2]['actual_command_count']=117;refuse(lambda:ns['v13_preparation_provenance'](Snapshot(),bad),'incomplete failed48634 receipt count rejected')
manifest=cache[(ns['V13_PREP_MANIFEST'],ns['V13_STATIC_PROVENANCE']['v7_whole_generation_manifest']['sha256'])]
before_ref={'path':str(Path(ns['V13_PREP_MANIFEST']).parent/'inventory-before.json'),'sha256':manifest['inventory_before_sha256']}
after_ref={'path':str(Path(ns['V13_PREP_MANIFEST']).parent/'inventory-after.json'),'sha256':manifest['inventory_after_sha256']}
keys=[(v['path'],v['sha256'])for v in (before_ref,after_ref)];saved=[copy.deepcopy(cache[k])for k in keys]
for k in keys:cache[k].pop('generation/AguaLArenaNameStringPromotionPreparation.v')
try:refuse(provenance,'matching inventories that omit failed source member rejected')
finally:
 for k,v in zip(keys,saved):cache[k]=v
saved=ns['V13_STATIC_PROVENANCE']['canonical_promotion'];ns['V13_STATIC_PROVENANCE']['canonical_promotion']=None;reader=Snapshot()
try:refuse(lambda:ns['v13_static_provenance'](reader),'missing completed promotion descriptor rejected before reads');ck(reader.calls==[],'missing descriptor causes no I/O')
finally:ns['V13_STATIC_PROVENANCE']['canonical_promotion']=saved
report={'schema':'persistent_string_promotion_v13_completed_static_migration_fixture_checks_v1','checks_passed':True,'check_count':len(checks),'checks':checks,'source_sha256':'b62997ab33ec7ed605cad3a560cb333ec1b6e4e6e6c0c6688e4acdcbfd46f3ed','checked_source_metadata':checked,'snapshot_and_BoundOnly_checked':True,'actual_static_json_joins_checked':True,'actual_source_prefix_used_only_for_provenance_membership':prefix_ref,'actual_full_later_history_predicate_executed':False,'payload_reader_scope':'All file/bind requests are explicit in-memory labels only. Only bounded repository JSON metadata read physically, including archive inventories; no archive bytes/native receipts/canonical source payloads read. Mutations exist only in owned cached metadata fixture copies.','execution_authorization':False,'operational_entrypoints_executed':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(report,sort_keys=True,indent=2)+'\n').encode()
with(D/'static-checks.json').open('xb')as f:f.write(b)
print(json.dumps({'checks':len(checks),'metadata_files':len(checked),'static_checks':{'path':str(D/'static-checks.json'),'sha256':hashlib.sha256(b).hexdigest()},'full_port_complete':False},sort_keys=True))
