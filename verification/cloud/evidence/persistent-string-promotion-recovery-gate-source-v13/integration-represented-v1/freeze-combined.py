"""Freeze exact finite source/metadata controls, never physical proof payloads."""
import hashlib,json,pathlib,sys
H=pathlib.Path(__file__).parent.parent
C=H.parent.parent
I=pathlib.Path(__file__).parent
files={}
def sha(raw):return hashlib.sha256(raw).hexdigest()
def read(path,expected=None):
    p=pathlib.Path(path)
    assert p.is_relative_to(C)and p.suffix in ('.py','.json','.md','.txt','.v')and not p.is_symlink()and p.stat().st_size<=16*2**20,str(p)
    raw=p.read_bytes();digest=sha(raw);assert expected is None or expected==digest,(str(p),expected,digest)
    assert str(p)not in files or files[str(p)]==digest
    files[str(p)]=digest;return raw
def doc(path,expected=None):return json.loads(read(path,expected))
def descriptor(value):
    assert type(value)is dict and set(value)=={'path','sha256'}
    read(value['path'],value['sha256']);return value
def encode(value):return (json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
assert len(sys.argv)==2,'explicit frozen MAT8/source context descriptor file'
extra=doc(sys.argv[1]);assert type(extra)is dict and {'materializer_draft','materializer_finalizer','materializer_manifest','materializer_freeze','prepared_context_source','prepared_context_root','prepared_context_peer'}<=set(extra)
for value in extra.values():descriptor(value)
generation=doc(I/'source-generation.json');parameters=doc(I/'parameters.json')
outputs={k:descriptor(generation[k])for k in ('guard','outer','plan','migration','helper')}
template=H/'guard-command-template.json';outputs['guard_command_template']={'path':str(template),'sha256':sha(read(template))}
plan=doc(outputs['plan']['path'],outputs['plan']['sha256'])
assert len(plan['actual_anchors'])==18 and all(x is None for x in plan['actual_anchors'].values())
assert plan['ready']is False and plan['execution_authorization']is False and plan['full_port_complete']is False
for path,digest in generation['checked_source_metadata'].items():read(path,digest)
for value in parameters.values():descriptor(value)
for key in ('helper_manifest','provider_manifest'):
    record=doc(parameters[key]['path'],parameters[key]['sha256'])
    for path,digest in record['files'].items():read(path,digest)
for key in ('helper_peer','provider_peer'):
    peer=doc(parameters[key]['path'],parameters[key]['sha256'])
    assert peer['source_review_passed']is True
    for path,digest in peer['checked_files'].items():read(path,digest)
for p in sorted(I.iterdir()):
    assert p.is_file();read(p)
read(H/'helper-representation-integration-v1/freeze-tool-return.json')
read(H/'historical-representation-source-v1/freeze-tool-return.json')
for path,digest in doc(extra['materializer_manifest']['path'],extra['materializer_manifest']['sha256'])['files'].items():read(path,digest)
assert all(not path.endswith(('.vo','.tar.gz','.part-000','.part-001','.part-002'))for path in files)
manifest={'schema':'promotion_v13_represented_combined_source_manifest_v1','outputs':outputs,'component_reviews':{k:parameters[k]for k in ('helper_peer','provider_peer')},
 'materializer_context':extra,'files':files,'file_count':len(files),'source_metadata_bytes':sum(pathlib.Path(p).stat().st_size for p in files),
 'declared_physical_source_inputs':plan['source_inputs'],'declared_current_sources_independently_rehashed_by_this_freezer':False,
 'scope':'Exact finite frozen source/metadata; generated physical source-input declarations are separate and require root verification. No archive decoding or payload capture.',
 'source_review_passed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
manifest_path=H/'manifest.json';raw=encode(manifest)
with manifest_path.open('xb')as f:f.write(raw)
freeze={'schema':'promotion_v13_represented_combined_source_freeze_v1','manifest':{'path':str(manifest_path),'sha256':sha(raw)},'outputs':outputs,
 'materializer_draft':extra['materializer_draft'],'file_count':len(files),'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
freeze_path=H/'freeze.json';raw=encode(freeze)
with freeze_path.open('xb')as f:f.write(raw)
print(json.dumps({'manifest':freeze['manifest'],'freeze':{'path':str(freeze_path),'sha256':sha(raw)},'file_count':len(files),'source_metadata_bytes':manifest['source_metadata_bytes']},sort_keys=True))
