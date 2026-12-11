"""Finite source/retained-metadata seal, with no runtime map dereference."""
import hashlib,json
from pathlib import Path
H=Path(__file__).resolve().parent;C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
context=json.loads((H/'context.json').read_bytes());report=json.loads((H/'derivation-report.json').read_bytes())
files=dict(context['checked_source_and_retained_metadata']);sizes={}
for path in sorted(H.iterdir()):
    assert path.is_file()and not path.is_symlink()and path.name not in ('manifest.json','freeze.json')
    files[str(path)]=hashlib.sha256(path.read_bytes()).hexdigest()
for name,digest in files.items():
    path=Path(name);assert path.is_relative_to(C)and path.resolve(strict=True)==path
    raw=path.read_bytes();assert len(raw)<=16*1024**2 and hashlib.sha256(raw).hexdigest()==digest
    sizes[name]=len(raw)
def save(name,value):
    raw=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
    with(H/name).open('xb')as stream:stream.write(raw)
    return{'path':str(H/name),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}
manifest=save('manifest.json',{'schema':'persistent_string_promotion_completed_prefix_source_manifest_v1',
    'checked_source_and_retained_metadata':dict(sorted(files.items())),'file_sizes':dict(sorted(sizes.items())),
    'file_count':len(files),'total_bytes':sum(sizes.values()),'history':report['history'],'mandatory_status':report['mandatory_status'],
    'vectors':report['vectors'],'source_checks_passed':report['checks_passed'],
    'root_history_issued':False,'complete_for_future_admission':False,'native_payload_maps_dereferenced':False,
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save('freeze.json',{'schema':'persistent_string_promotion_completed_prefix_source_freeze_v1','manifest':manifest,
    'source_only':True,'root_history_issued':False,'complete_for_future_admission':False,
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'history':report['history'],'mandatory_status':report['mandatory_status'],
    'finite_files':len(files),'source_checks':report['checks_passed'],'complete_for_future_admission':False,
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
