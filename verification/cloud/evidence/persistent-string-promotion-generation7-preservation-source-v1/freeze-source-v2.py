"""Freeze finite source and retained metadata; never dereference runtime maps."""
import hashlib
import json
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-generation7-preservation-source-v1'
RH=E/'persistent-string-promotion-generation7-preservation-root-source-v1'


def sha(value):return hashlib.sha256(value).hexdigest()


def encode(value):return(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()


def save(path,value):
    data=encode(value)
    with path.open('xb')as stream:stream.write(data)
    return{'path':str(path),'sha256':sha(data),'bytes':len(data)}


def main():
    assert not(H/'manifest.json').exists()and not(H/'freeze.json').exists()
    controls=json.loads((H/'complete-control-pins.json').read_bytes())
    tests=json.loads((H/'source-test-results.json').read_bytes())
    generation=json.loads((H/'generation.json').read_bytes())
    files=dict(controls['source_and_retained_metadata_read'])
    files.update(tests['checked_source_and_retained_metadata'])
    history_support=json.loads((H/'history-source-evidence.json').read_bytes())
    files.update(history_support['source_metadata_refs'])
    for parent in(H,RH):
        for path in sorted(parent.iterdir()):
            assert path.is_file()and not path.is_symlink()
            files[str(path)]=sha(path.read_bytes())
    sizes={}
    for name,expected in files.items():
        path=Path(name);assert path.is_relative_to(C)
        raw=path.read_bytes();assert sha(raw)==expected and len(raw)<=16*1024**2
        sizes[name]=len(raw)
    manifest={'schema':'persistent_string_promotion_generation7_preservation_source_manifest_v1',
        'checked_source_and_retained_metadata':dict(sorted(files.items())),'file_sizes':dict(sorted(sizes.items())),
        'file_count':len(files),'total_bytes':sum(sizes.values()),'generation':generation,
        'source_checks_passed':tests['checks_passed'],'declared_worker_pin_count':generation['worker_pin_count'],
        'declared_runner_input_count':generation['runner_input_count'],
        'runtime_payload_maps_dereferenced':False,'worker_or_launcher_executed':False,
        'archive_or_inventory_created':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    descriptor=save(H/'manifest.json',manifest)
    freeze=save(H/'freeze.json',{'schema':'persistent_string_promotion_generation7_preservation_source_freeze_v1',
        'manifest':descriptor,'source_only':True,'selected_worker':generation['worker'],'selected_root_launcher':generation['launcher'],
        'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
    print(json.dumps({'manifest':descriptor,'freeze':freeze,'finite_files':len(files),'source_checks':tests['checks_passed'],
                      'worker':generation['worker'],'recipe':generation['recipe'],'root_launcher':generation['launcher'],
                      'root_command_template':generation['root_command_template'],
                      'actual_preservation_executed':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))


if __name__=='__main__':main()
