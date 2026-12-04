#!/usr/bin/env python3
"""Independent repository-only static audit and blocked pure fixture replay."""
import argparse, ast, copy, datetime, hashlib, io, json, math, os, re, stat, sys, traceback, types
from pathlib import Path

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT = C/'evidence/prefix1713-preparation-outer-independent-v3'
OUT.mkdir(exist_ok=False)
FLAGS = dict(actual_execution=False, actual_preparation=False, kernel_executed=False,
             usable_as_origin=False, proof_acceptance=False, full_port_complete=False)
checked = {}
def digest(path):
    path = Path(path)
    assert path.is_relative_to(C) and path.suffix not in ('.gz','.tar','.vo','.vos','.vok','.so','.a')
    value = hashlib.sha256(path.read_bytes()).hexdigest()
    checked[str(path)] = value
    return value
def read(path):
    digest(path)
    return json.loads(Path(path).read_text())
def save(name, record):
    with (OUT/name).open('x') as stream:
        json.dump(record, stream, sort_keys=True, indent=2, allow_nan=False); stream.write('\n')
anchors = {
 C/'failed-main-prefix1713-preparation-outer-candidate-v3.json':'0d92a9056702c44fbb2ca2b7a77f9405d19674415257ebc26cdea18f121cd79f',
 C/'evidence/prefix1713-preparation-outer-source-v3/source-freeze.json':'0a3660c4e56ca81015a435248d616f3dcbb97e1e232eb09a001a4b8b78fb01f7',
 C/'evidence/prefix1713-preparation-outer-source-v3/manifest.json':'f87e5e2fa9f96d29d3ccef895a9801fb6e272306559ccfa65174e7ae1892737f',
 C/'evidence/launch-prefix1713-preparation-actual-v3.py':'ff2ac2b51e018cddcb72d5dd0a8215352ba58923a1bc23513d183dae266fdeaa',
 C/'evidence/run-prefix1713-preparation-guard-v3.py':'bc8603f3df0eb7720cdb4df60c6e97c370b67fafac778a1d81946f66e3e64498',
}
for path, sha in anchors.items(): assert digest(path)==sha, str(path)
manifest=read(C/'evidence/prefix1713-preparation-outer-source-v3/manifest.json')
assert manifest['file_count']==len(manifest['files'])==138
for path, sha in manifest['files'].items(): assert digest(path)==sha, path
candidate=read(C/'failed-main-prefix1713-preparation-outer-candidate-v3.json')
recipe=read(candidate['preparation_recipe']['path'])
assert digest(candidate['preparation_recipe']['path'])==candidate['preparation_recipe']['sha256']
argv=recipe['command_argv']; inputs=[argv[i+1] for i,v in enumerate(argv) if v=='--input']; outputs=[argv[i+1] for i,v in enumerate(argv) if v=='--output']
assert len(argv)==198 and len(inputs)==74 and len(outputs)==8
assert inputs==recipe['runner_input_paths'] and outputs==recipe['runner_expected_output_paths']
assert argv==candidate['command_argv'] and inputs==candidate['runner_input_paths']
assert recipe['outer_policy']==candidate['resource_policy']
assert recipe['outer_policy']['rss_cap_bytes']==2*2**30 and recipe['outer_policy']['reserve_bytes']==7*2**30 and recipe['outer_policy']['timeout_seconds']==1800
assert recipe['origin_spec']['sha256']=='8cc9b30e4bf298de5221141418685f2e2c809fadddbce5035c1f609606b78abf'
unopened=[]
for path, sha in recipe['expected_input_sha256_except_self'].items():
    p=Path(path)
    if not p.is_relative_to(C) or p.suffix in ('.gz','.tar'): unopened.append({'path':path,'sha256':sha})
    else: assert digest(p)==sha
assert len(unopened)==5
assembly=read(C/'evidence/prefix1713-preparation-outer-v3-assembly.json')
source=(C/'evidence/launch-prefix1713-preparation-actual-v3.py').read_text()
defs={n.name:n for n in ast.parse(source).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
upstream={}
for path, sha in assembly['source_pins'].items():
    assert digest(path)==sha
    for n in ast.parse(Path(path).read_text()).body:
        if isinstance(n,(ast.FunctionDef,ast.ClassDef)): upstream.setdefault(n.name,[]).append(n)
for name, sha in assembly['inherited_exact_ast_sha256'].items():
    value=ast.dump(defs[name], include_attributes=False)
    assert hashlib.sha256(value.encode()).hexdigest()==sha
    assert any(value==ast.dump(n,include_attributes=False) for n in upstream[name]),name
assert len(assembly['inherited_exact_ast_sha256'])==20
save('static-audit.json',{'schema':'prefix1713_preparation_outer_independent_static_v3','checked_files':checked,
     'author_manifest_refs':138,'literal_argv_elements':198,'input_count':74,'output_count':8,
     'exact_inherited_definitions':20,'unopened_original_external_or_archive_descriptors':unopened,**FLAGS})

# Deny actual file access beyond repository evidence/source and deny process APIs.
# All required stdlib modules are already loaded above.
blocked=[]
def audit(event,args):
    if event in ('open','os.listdir','os.scandir','os.mkdir','os.remove','os.rename','os.rmdir'):
        value=args[0]
        if isinstance(value,(str,bytes,os.PathLike)):
            path=Path(os.fsdecode(value))
            if not path.is_absolute() or not path.is_relative_to(C) or path.suffix in ('.gz','.tar','.vo','.vos','.vok','.so','.a'):
                blocked.append((event,str(path))); raise RuntimeError('independent review forbids path '+str(path))
    if event.startswith(('subprocess.','socket.','fcntl.')) or event in ('os.system','os.exec','os.fork','os.posix_spawn','os.kill','os.killpg'):
        blocked.append((event,'blocked')); raise RuntimeError('independent review forbids '+event)
sys.addaudithook(audit)
names=['test-prefix1713-preparation-outer-v3.py','test-prefix1713-preparation-outer-v3-flow-guard.py']
replays=[]; namespaces=[]
for index,name in enumerate(names):
    original=C/'evidence'/name; text=original.read_text()
    tree=ast.parse(text)
    node=next(n for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name)and t.id=='OUT'for t in n.targets))
    segment=ast.get_source_segment(text,node)
    replacement="OUT=C/'evidence/prefix1713-preparation-outer-independent-v3/replay-%d'"%index
    assert text.count(segment)==1
    transformed=text.replace(segment,replacement)
    replay=OUT/('replay-'+name)
    with replay.open('x')as stream:stream.write(transformed)
    ns={'__file__':str(replay),'__name__':'independent_pure_replay'}
    exec(compile(transformed,str(replay),'exec',dont_inherit=True,optimize=0),ns)
    result=read(OUT/('replay-%d'%index)/'result.json')
    replays.append({'original':{'path':str(original),'sha256':digest(original)},
        'transformed':{'path':str(replay),'sha256':digest(replay)},'only_change':'exclusive OUT constant',
        'positive':result['positive'],'negative':result['negative']})
    namespaces.append(ns)
assert sum(r['positive']for r in replays)==21 and sum(r['negative']for r in replays)==158
assert not blocked,blocked
save('author-replay-summary.json',{'schema':'prefix1713_preparation_outer_independent_author_replay_v3','replays':replays,
     'file_process_and_lock_audit_hook_active':True,'blocked_access_attempts':blocked,**FLAGS})
print(json.dumps({'static_references':len(checked),'author_positive':21,'author_negative':158,'blocked_attempts':blocked}))
