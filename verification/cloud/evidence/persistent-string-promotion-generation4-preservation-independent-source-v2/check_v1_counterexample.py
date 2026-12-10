"""Pure module lookup counterexample; no main, archive or runtime filesystem helper."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence';H=Path(__file__).parent
p=E/'persistent-string-promotion-generation4-preservation-source-v1/worker.py';expected='29b8c64d8e1484392c6e322278664f100aeac55b60a05087ea9684a6b342d180'
raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==expected
ns={'__name__':'_pure_v1_pin_counterexample','__file__':str(p)};exec(compile(raw,str(p),'exec'),ns)
assert ns['SOURCE']==R/'rocq/AguaLArenaPoolCopy0Loop.v'
assert ns['PINS'][ns['BUILD']/ns['SOURCE'].name]=='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'
assert ns['SOURCE']not in ns['PINS']
try:ns['PINS'][ns['SOURCE']]
except KeyError as error:observed={'type':type(error).__name__,'message':str(error)}
else:raise AssertionError('expected exact missing canonical SOURCE counterexample')
tree=ast.parse(raw);lookups=[{'line':n.lineno,'expression':ast.unparse(n)}for n in ast.walk(tree)if isinstance(n,ast.Subscript)and isinstance(n.value,ast.Name)and n.value.id=='PINS']
result={'schema':'persistent_string_promotion_generation4_preservation_v1_canonical_source_pin_counterexample_v1','worker':{'path':str(p),'sha256':expected},'canonical_source_label':str(ns['SOURCE']),'canonical_source_expected_sha256':'5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f','staged_pin_present':True,'canonical_pin_present':False,'pure_lookup_error':observed,'all_direct_pin_subscripts':lookups,'production_main_invoked':False,'filesystem_helper_invoked':False,'actual_build_or_canonical_proof_source_bytes_read':False,'archive_created_or_read':False,'proof_acceptance':False,'full_port_complete':False}
out=H/'v1-canonical-pin-counterexample.json'
with out.open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'counterexample':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'direct_pin_subscripts':lookups,'expected_error':observed,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
