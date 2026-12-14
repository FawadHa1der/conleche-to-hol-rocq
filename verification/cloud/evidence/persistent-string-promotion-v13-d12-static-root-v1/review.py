"""Root API rederivation of three held D12 source/configuration files."""
import ast
import datetime
import hashlib
import json
import os
import stat
import sys
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
S=E/'persistent-string-promotion-v13-d12-selection-builder-source-v1'
H=E/'persistent-string-promotion-v13-d12-selection-resolved-source-v1'
checked={}
def sha(b):return hashlib.sha256(b).hexdigest()
def identity(s):return (s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
def read(path,h):
    p=Path(path);assert p.is_absolute() and p.is_relative_to(R) and str(p)==str(path) and '..' not in p.parts
    assert p.suffix in {'.json','.py','.md','.txt'}
    for q in [p,*p.parents]:assert not stat.S_ISLNK(q.lstat().st_mode)
    before=p.lstat();assert stat.S_ISREG(before.st_mode) and before.st_nlink==1 and before.st_size<=32*2**20
    fd=os.open(p,os.O_RDONLY|os.O_NOFOLLOW)
    try:
        assert identity(os.fstat(fd))==identity(before)
        with os.fdopen(fd,'rb',closefd=False) as f:b=f.read(32*2**20+1)
        assert identity(os.fstat(fd))==identity(before)
    finally:os.close(fd)
    assert identity(p.lstat())==identity(before) and len(b)==before.st_size and sha(b)==h,str(p)
    b.decode('utf-8');assert b'\0' not in b
    item={'sha256':h,'bytes':len(b)};assert str(p) not in checked or checked[str(p)]==item
    checked[str(p)]=item;assert sum(v['bytes'] for v in checked.values())<=128*2**20
    return b
def doc(p,h):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]['sha256']}

assert sys.flags.isolated and sys.dont_write_bytecode and sys.flags.optimize==0
sourcepath=S/'build.draft03.py';source=read(sourcepath,'8a97a5b659f93da7fdaa010b6fce76c7ed5afed2c15dcbefd840c4ee3b265dfb')
assert len(source)==23085
manifest=doc(S/'manifest.json','b8d6edde1efea3093336753438c0847f0bd469aab9b0a5cd2b7dd8152b6bdf3f')
freeze=doc(S/'freeze.json','2eec29941d1301df66e9deb8925b4ee3f233ddb5403958f48825a1d26d75381a')
api=doc(S/'api-contract-v2.json','eaa8de9f6f71f70bf75c75fbb2ae56f49182501649d9e779c562ee40bb58c743')
peerpath=S/'independent-v1/final-review-v1.json'
peer=doc(peerpath,'fe9e2ef2bc4c83c7cb8d07f6a273b02ea5e426a21461b924ec21fae0620ccc99')
assert peer['source_review_passed'] is True and peer['blocking_findings']==[]
assert peer['positive_check_count']==35 and peer['negative_case_count']==105
assert peer['real_combined900_901_maps_used'] is True and peer['fixture_review_records_are_fictional_and_in_memory_only'] is True
for key in ('canonical_outputs_written','execution_authorization','runtime_admission','proof_acceptance','full_port_complete','selected_payload_leaf_bytes_read_or_statted','generated_planner_driver_MAT_or_provider_executed'):assert peer[key] is False
assert manifest['selected_source']==api['selected_source']=={'path':str(sourcepath),'sha256':sha(source),'bytes':23085}
assert manifest['selected_peer']=={'path':str(peerpath),'sha256':ref(peerpath)['sha256'],'bytes':31420}
assert freeze['source_API_review_passed'] is True
generation=doc(H/'generation.json','73bddfe18feb6387dff46c57156855fa718af29db9d301c18f71a17c3e689388')
assert generation['source_composition_passed'] is True and generation['blocking_findings']==[]
assert generation['builder_source']==manifest['selected_source']
assert generation['metadata_file_count']==37 and generation['metadata_bytes']==13527326
for key in ('canonical_outputs_written','complete_final_U_K_R_fit_established','current_absence_or_resource_observed','driver_bytes_emitted','generated_planner_driver_or_MAT_executed','selected_payload_read_or_stat_performed','execution_authorization','runtime_admission','proof_acceptance','full_port_complete'):assert generation[key] is False
paramsref=generation['actual_parameters'];params=doc(paramsref['path'],paramsref['sha256'])
assert paramsref['sha256']=='b0c079eaf1c6a482f92b200dcb48e22410aa2e85d399df6099c825e744026363'
assert params['planner_source_peer'] is params['planner_source_root'] is None
metadata={p:read(p,v['sha256']) for p,v in generation['checked_source_metadata'].items()}
assert len(metadata)==37 and sum(map(len,metadata.values()))==13527326
assert all(len(metadata[p])==v['bytes'] for p,v in generation['checked_source_metadata'].items())
tree=ast.parse(source)
assert all(isinstance(n,(ast.Expr,ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef,ast.ClassDef)) for n in tree.body)
assert {a.name for n in tree.body if isinstance(n,ast.Import) for a in n.names}=={'ast','copy','hashlib','json','math','re'}
assert [(n.module,[a.name for a in n.names]) for n in tree.body if isinstance(n,ast.ImportFrom)]==[('pathlib',['PurePosixPath'])]
assert not any(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id in {'exec','eval','open','__import__'} for n in ast.walk(tree))
ns={'__name__':'reviewed_pure_D12_source_builder','__file__':str(sourcepath)}
exec(compile(source,str(sourcepath),'exec',dont_inherit=True,optimize=0),ns)
derived=ns['static_packet'](params,metadata)
assert set(derived)=={'held_files','descriptors','audit'}
assert derived['descriptors']==generation['future_canonical_descriptors_not_placed_here']
assert derived['audit']==generation['pure_API_audit']
assert derived['audit']['retained_old_pair_count']==15721 and derived['audit']['static_carrier_count_not_final_SC']==15731
assert derived['audit']['known_anchor_count']==48 and derived['audit']['shallow_map_count']==16 and derived['audit']['pending_descriptor_count']==6
outputs={}
for role,v in generation['actual_held_files'].items():
    held=read(v['path'],v['sha256']);target=derived['descriptors'][role]['path']
    assert len(held)==v['bytes'] and derived['held_files'][target]==held
    outputs[target]={'sha256':sha(held),'bytes':len(held)}
assert len(outputs)==3 and sum(v['bytes'] for v in outputs.values())==33494
record={'schema':'promotion_v13_D12_static_builder_root_source_review_v1','issuer':'root',
        'recorded_utc':datetime.datetime.now(datetime.UTC).isoformat(timespec='microseconds'),
        'source_review_passed':True,'blocking_findings':[],'selected_builder':ref(sourcepath),
        'source_API_contract':ref(S/'api-contract-v2.json'),'independent_source_review':ref(peerpath),
        'held_generation':ref(H/'generation.json'),'parameters':paramsref,
        'input_metadata':generation['checked_source_metadata'],'input_metadata_count':37,'input_metadata_bytes':13527326,
        'checked_files':{p:v['sha256'] for p,v in checked.items()},'checked_metadata_sizes':{p:v['bytes'] for p,v in checked.items()},
        'rederived_outputs':outputs,'held_output_references':generation['actual_held_files'],
        'pure_API_audit':derived['audit'],'all_three_held_files_rederived_exactly':True,
        'static_carrier_count_not_final_SC':15731,'old15721_pairs_retained_before_stat':True,
        'actual_target_placement':False,'canonical_planner_source_clearance_issued':False,
        'driver_bytes_generated':False,'generated_planner_driver_or_MAT_executed':False,
        'physical_payload_read_or_stat':False,'actual_final_SC_count':None,'actual_final_SC_bytes':None,
        'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-v13-d12-static-builder-root-source-review-v1.json'
b=(json.dumps(record,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
print(json.dumps({'root_source_review':{'path':str(p),'sha256':sha(b),'bytes':len(b)},
                  'rederived_source_files':3,'rederived_source_bytes':33494,'metadata_files':len(checked),
                  'actual_targets_written':False,'runtime_admission':False,'full_port_complete':False},sort_keys=True))
