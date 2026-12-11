"""Owned fictional selection cases; no payload hash, stat census or preparation."""
import copy,hashlib,json
from pathlib import Path
H=Path(__file__).parent;P=H/'assemble.py';ns={'__name__':'source_selection_fixtures','__file__':str(P)}
exec(compile(P.read_bytes(),str(P),'exec'),ns);S=ns['Selection'];checks=[]
def okay(label,fn):fn();checks.append(label)
def rejects(label,fn):
 try:fn()
 except (ValueError,KeyError):checks.append(label);return
 raise AssertionError('mutation accepted: '+label)
a='1'*64;b='2'*64;file='/workspace/conleche-to-hol-rocq/rocq/fictional_fixture.v'
s=S();s.add(file,a,'owned fictional selection');okay('ordinary declaration retained',lambda:ns['need'](s.pins=={file:a},'pin'))
rejects('conflicting digest rejected',lambda:s.add(file,b,'fictional collision'))
rejects('relative path rejected',lambda:S().add('rocq/fictional.v',a,'fictional'))
rejects('parent traversal rejected',lambda:S().add('/workspace/../fictional.v',a,'fictional'))
rejects('malformed digest rejected',lambda:S().add(file,'0'*63,'fictional'))
for (original,sha),before in ns['HISTORICAL'].items():
 t=S();t.add(original,sha,'exact historical fixture');okay('exact historical source redirected '+Path(original).name,lambda:ns['need'](t.pins=={before:sha},'historical pair'))
 t.add(original,ns['CURRENT'][original],'current fixture');okay('current source kept physical '+Path(original).name,lambda:ns['need'](t.pins[original]==ns['CURRENT'][original],'current pin'))
 other=S();other.add(original,a,'unrecognized digest remains physical');okay('no broad digest rewriting '+Path(original).name,lambda:ns['need'](other.pins=={original:a},'unknown digest'))
rejects('alias needs preexisting fixed canonical digest',lambda:S().add(ns['PY_ALIAS'],ns['PY_SHA'],'fictional alias'))
t=S();t.add(ns['PY_CANONICAL'],ns['PY_SHA'],'canonical');t.add(ns['PY_ALIAS'],ns['PY_SHA'],'only fixed reviewed alias');okay('fixed lexical alias is declared without physical alias leaf',lambda:ns['need'](ns['PY_ALIAS']not in t.pins and len(t.lexical_alias_declarations)==1,'alias handling'))
rejects('alias wrong digest refused',lambda:t.add(ns['PY_ALIAS'],a,'wrong alias'))
t=S();t.expand_doc('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/fictional/inventory-before.json',{'generation/fixture':{'kind':'file','path':file,'sha256':a,'size':1}});okay('archive inventory member does not become a live input',lambda:ns['need'](not t.pins and len(t.opaque_inventories)==1,'opaque inventory'))
receipt='/workspace/.proof-native/fictional-metadata/receipt.json';copy_path='/workspace/conleche-to-hol-rocq/verification/cloud/evidence/fictional/001-copy.json'
doc={'schema':1,'inputs':{file:a},'command':['fictional'],'evidence_files':{'admission.json':b}}
t=S();t.expand_doc(copy_path,doc);okay('copied receipt does not relocate raw evidence',lambda:ns['need'](str(Path(copy_path).parent/'admission.json')not in t.pins and t.pins[file]==a,'copy scope'))
t=S();t.explicit_native_receipts.add(receipt);t.expand_doc(receipt,doc);okay('original receipt resolves exact relative evidence',lambda:ns['need'](t.pins[str(Path(receipt).parent/'admission.json')]==b,'original scope'))
t=S();t.descriptors({'receipt_refs':[{'path':file,'sha256':a}]},'fictional job');okay('explicit job descriptor arrays close',lambda:ns['need'](t.pins[file]==a,'descriptor array'))
t=S();t.descriptors({'path':file,'sha256':a,'imports':[]},'fictional source row');okay('extended descriptors require a separate declared source closure',lambda:ns['need'](not t.pins and len(t.extended_descriptors)==1,'extended row'))
t=S();opaque='/workspace/conleche-to-hol-rocq/verification/cloud/evidence/fictional/inventory-before.json';stdout='/workspace/conleche-to-hol-rocq/verification/cloud/evidence/fictional/failed.stdout.json';marker='/workspace/.proof-native/fictional/compiled/marker.json'
for p in (opaque,stdout,marker):t.add(p,a,'opaque fixture')
def forbidden(*args):raise AssertionError('opaque leaf was read')
t.doc=forbidden;t.closure({});checks.append('inventory/raw stdout/compiled-marker leaves are not opened by closure')
t=S();baseline={file:a}
for p,h in baseline.items():t.add(p,h,'baseline')
for p,h in ns['CURRENT'].items():t.add(p,h,'current')
for (p,h),before in ns['HISTORICAL'].items():t.add(before,h,'historical')
okay('complete baseline and two source pairs conserve',lambda:ns['preserve_baseline'](t,baseline))
bad=copy.deepcopy(t);del bad.pins[file];rejects('omitted baseline leaf rejected',lambda:ns['preserve_baseline'](bad,baseline))
bad=copy.deepcopy(t);bad.pins[file]=b;rejects('mutated nonhistorical baseline leaf rejected',lambda:ns['preserve_baseline'](bad,baseline))
for name in ('post-disposition-history.json','root-one-shot-gate.json','preparation-result.json'):
 bad=copy.deepcopy(t);bad.pins[str(ns['OUTPUT']/name)]=a;rejects('future output cannot be selected '+name,lambda:ns['preserve_baseline'](bad,baseline))
need=ns['need'];need(ns['CAPS']=={'files':8192,'leaf_bytes':268435456,'total_bytes':2147483648,'metadata_read_bytes':16777216},'unchanged literal caps');checks.append('all four literal caps unchanged')
record={'schema':'persistent_string_promotion_v7_selection_draft_fictional_checks_v1','source_sha256':hashlib.sha256(P.read_bytes()).hexdigest(),'checks':checks,'check_count':len(checks),'actual_metadata_selection_finalized':False,'selected_payload_bytes_read':False,'physical_leaf_stat_performed_by_tests':False,'actual_prepare_executed':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'source-checks.draft.json';p.open('x').write(json.dumps(record,indent=2,sort_keys=True)+'\n');print(json.dumps({'checks':len(checks),'source_sha256':record['source_sha256'],'check_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'full_port_complete':False},sort_keys=True))
