"""Root source/API review: derive a MAT9 byte buffer, without placing it."""
import ast
import datetime
import hashlib
import json
import os
import stat
import sys
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R/'verification/cloud'
E = C/'evidence'
S = E/'persistent-string-promotion-v13-g7-mat9-retarget-source-v1'
I = E/'persistent-string-promotion-v14-combined-source-root-v1'
O = E/'persistent-string-promotion-v13-g7-mat9-root-v1'
checked = {}

def digest(raw): return hashlib.sha256(raw).hexdigest()
def encode(value): return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False)+'\n').encode()
def identity(s): return (s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
def read(path, expected):
    p=Path(path)
    assert p.is_absolute() and p.is_relative_to(R) and str(p)==str(path) and '..' not in p.parts
    assert p.suffix in {'.json','.py','.txt','.md'}
    for q in [p,*p.parents]: assert not stat.S_ISLNK(q.lstat().st_mode)
    before=p.lstat(); assert stat.S_ISREG(before.st_mode) and before.st_nlink==1 and before.st_size<=16*2**20
    fd=os.open(p,os.O_RDONLY|os.O_NOFOLLOW)
    try:
        assert identity(os.fstat(fd))==identity(before)
        with os.fdopen(fd,'rb',closefd=False) as f: raw=f.read(16*2**20+1)
        assert identity(os.fstat(fd))==identity(before)
    finally: os.close(fd)
    assert identity(p.lstat())==identity(before) and len(raw)==before.st_size and digest(raw)==expected,str(p)
    raw.decode('utf-8'); assert b'\0' not in raw
    item={'sha256':expected,'bytes':len(raw)}
    assert str(p) not in checked or checked[str(p)]==item
    checked[str(p)]=item
    assert sum(v['bytes'] for v in checked.values())<=64*2**20
    return raw
def doc(path,expected): return json.loads(read(path,expected))
def ref(path): return {'path':str(path),'sha256':checked[str(path)]['sha256']}

assert sys.flags.isolated and sys.dont_write_bytecode and sys.flags.optimize==0
source_path=S/'build.draft03.py'
source=read(source_path,'d8271cb63e1a20f29b04b53b0558b36f2f939c35affd4b7932e860c0aa529585')
assert len(source)==20816
api=doc(S/'api-contract.json','bd15b830be8249a5d4d427d4a51eaa8380bb325b0ecb474feb1df60a078da495')
manifest=doc(S/'source-manifest.json','36697b6d635adc63de58dffe1b8de85fe635a9430def0a4b8380b8ef4f607f52')
freeze=doc(S/'freeze.json','fbaf546df7a31e75b015034ea77b43c73b8f310d943eafd81a1a06232ee51e0f')
peerpath=S/'independent-v1/review.json'
peer=doc(peerpath,'80fbf9fbc4cd1d35f870b74df602f6b7e6d08bfae23fd2fc5c4065cb2799aae7')
doc(S/'independent-v1/source-manifest.json','ea5d21db4e0cfd2682b92a83b4504dfbff01542d18bd2b269335df790455904f')
doc(S/'independent-v1/freeze.json','0702988ab62ac0b8a99cf2444b600a43100788cd72ddbbcb0146b1697f9a7089')
assert manifest['selected_builder']==api['selected_builder']==ref(source_path)
assert manifest['independent_source_review']==ref(peerpath)
assert freeze['source_manifest']==ref(S/'source-manifest.json')
assert peer['source_review_passed'] is True and peer['blocking_findings']==[]
assert peer['check_count']==45 and peer['negative_case_count']==168
assert peer['checked_files']=={str(source_path):digest(source)}
for k in ('actual_MAT9_derivation_verified','actual_target_writes','future_actual_root_or_peer_resolved','operational_code_executed','execution_authorization','runtime_admission','proof_acceptance','full_port_complete'):
    assert peer[k] is False
for p,h in manifest['offline_audit_checked_files'].items(): read(p,h)
for p,h in peer['offline_audit_checked_files'].items(): read(p,h)
issuance=doc(I/'generation.json','a88af8205d026fecd69ca5acd4a5d1afbe5cc6e844c29070bdd180628f6af2a8')
tool=doc(I/'issuance-tool-return.json','ddb1848555ecee2449e212e1c5002cd0f523cc66dec9fe7d00e704dd77ff4a3d')
assert tool['tool']=='exec_command' and tool['result']['chunk_id']=='995d40' and tool['result']['exit_code']==0
toolout=json.loads(tool['result']['output'])
assert toolout['generation']=={**ref(I/'generation.json'),'bytes':checked[str(I/'generation.json')]['bytes']}
assert issuance['source_review_passed'] is True and issuance['blocking_findings']==[]
actual_refs={role:{k:issuance['canonical_'+role][k] for k in ('path','sha256')} for role in ('peer','root')}
assert actual_refs['root']=={'path':str(C/'persistent-string-promotion-recovery-root-source-review-v14.json'),'sha256':'016f45ba49d0d52f9a37f38be1aec2abfd306eefe80a3af11d7546b9be7a1540'}
assert actual_refs['peer']=={'path':str(C/'persistent-string-promotion-recovery-independent-source-review-v14.json'),'sha256':'84dd7a0aa52e34116c5b3ada20ca52965c02149d2119d04c96521a8dd1086010'}
for role in ('peer','root'): assert toolout['canonical_'+role]==issuance['canonical_'+role]
tree=ast.parse(source)
assert all(isinstance(n,(ast.Expr,ast.Import,ast.Assign,ast.FunctionDef)) for n in tree.body)
assert {a.name for n in tree.body if isinstance(n,ast.Import) for a in n.names}=={'ast','copy','datetime','hashlib','json','math','re'}
assert not any(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id in {'open','exec','eval','__import__'} for n in ast.walk(tree))
namespace={'__name__':'root_reviewed_pure_mat9_source_builder','__file__':str(source_path)}
exec(compile(source,str(source_path),'exec',dont_inherit=True,optimize=0),namespace)
params=namespace['pending_parameters']()
params['source_root']=actual_refs['root'];params['source_peer']=actual_refs['peer']
inputs={**api['fixed_metadata'],'source_root':actual_refs['root'],'source_peer':actual_refs['peer']}
buffers={v['path']:read(v['path'],v['sha256']) for v in inputs.values()}
assert len(buffers)==10
derived=namespace['build'](buffers,params)
assert set(derived)=={'files','report'} and set(derived['files'])=={api['proposed_output_path']}
target=api['proposed_output_path'];candidate=derived['files'][target];report=derived['report']
assert len(candidate)==62250 and report['candidate']=={'path':target,'sha256':digest(candidate),'bytes':len(candidate)}
assert report['changed_roles']==['helper','plan','outer','guard','source_root','source_peer'] and report['unchanged_source_role_count']==21
assert report['all_other_source_bytes_unchanged'] is report['all_other_module_AST_unchanged'] is True
assert report['root_runtime_checked_file_count']==901 and report['peer_runtime_checked_file_count']==900
assert report['actual_MAT9_placement'] is report['MAT9_source_root_review'] is report['MAT9_source_peer_review'] is None
for k in ('offline_provenance_recursively_selected','bounded_source_hash_inventory_replayed','proposed_target_observed_absent_or_reserved','materializer_or_provider_executed','history_or_full_capture_validated','final_physical_selection_or_memory_admitted','execution_authorization','runtime_admission','proof_acceptance','full_port_complete'):
    assert report[k] is False
record={'schema':'promotion_v13_g7_mat9_builder_root_source_review_v1','issuer':'root',
        'recorded_utc':datetime.datetime.now(datetime.UTC).isoformat(timespec='microseconds'),
        'source_review_passed':True,'blocking_findings':[],
        'selected_builder':ref(source_path),'api_contract':ref(S/'api-contract.json'),
        'independent_source_review':ref(peerpath),'actual_combined_source_issuance':ref(I/'generation.json'),
        'checked_files':{p:v['sha256'] for p,v in sorted(checked.items())},
        'checked_metadata_sizes':{p:v['bytes'] for p,v in sorted(checked.items())},
        'parameters':params,'input_metadata':{p:checked[p] for p in buffers},
        'input_metadata_count':len(buffers),'input_metadata_bytes':sum(map(len,buffers.values())),
        'rederived_output_content':report['candidate'],'pure_derivation_report':report,
        'pure_builder_invoked_by_review':True,'actual_targets_written':False,
        'canonical_MAT9_source_clearance_issued':False,
        'scope':'Pure reviewed source/API rederivation on ten actual pinned source/metadata buffers. No MAT9 execution, capture, runtime admission or final physical fit.',
        'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-v13-g7-mat9-builder-root-source-review-v1.json';raw=encode(record)
with p.open('xb') as f: f.write(raw);f.flush();os.fsync(f.fileno())
print(json.dumps({'root_source_review':{'path':str(p),'sha256':digest(raw),'bytes':len(raw)},'candidate':report['candidate'],'metadata_files':len(checked),'input_metadata_bytes':record['input_metadata_bytes'],'actual_targets_written':False,'runtime_admission':False,'full_port_complete':False},sort_keys=True))
