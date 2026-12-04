"""Independent source-only V1/V2 delta, source/ownership and recipe check."""
import ast
import hashlib
import json
import os
from pathlib import Path
import sys

sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[3]
CLOUD=ROOT/'verification/cloud'
DEST=CLOUD/'evidence/hol-remaining100-independent-source-v2'
sys.path.insert(0,str(CLOUD))
def guard(event,args):
    if event in ('subprocess.Popen','os.system','os.fork','os.posix_spawn','os.exec'):
        raise AssertionError('process forbidden')
    if event in ('open','os.scandir','os.listdir') and args and isinstance(args[0],(str,bytes,os.PathLike)):
        p=os.fsdecode(args[0])
        if '/workspace/.proof-native' in p or p.startswith(('/usr/bin/','/bin/','/usr/sbin/','/sbin/')):
            raise AssertionError('actual build/prefix/system executable access forbidden')
sys.addaudithook(guard)
import hol_remaining100_contract_v1 as c
from hol_remaining100_snapshot_v2 import Snapshot,strict_json_loads
def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def load(name):return strict_json_loads((CLOUD/name).read_bytes())
def node_map(path):
    tree=ast.parse(path.read_text())
    return {node.name:node for node in ast.walk(tree)if isinstance(node,(ast.FunctionDef,ast.AsyncFunctionDef))}
def dump(node):return ast.dump(node,include_attributes=False)

old=load('remaining100-linux-plan-v1.json');new=load('remaining100-linux-plan-v2.json')
freeze=load('evidence/hol-remaining100-source-v2/freeze.json')
assert sha(CLOUD/'evidence/hol-remaining100-source-v2/freeze.json')=='551d8a769aa925f698f2d5116f448217e666a0b14799f61793ef5ab935be6129'
assert sha(CLOUD/'hol-remaining100-independent-source-review-v1.json')=='f2aa686526eb29f921e4ee152678ad919e4f389470a9c7bb5a7ce15a009c56f1'
assert sha(CLOUD/'evidence/hol-remaining100-independent-source-v1/manifest.json')=='d6f3153b934d15b0ecb97199c585b229689f4cc7036ce90a70dbaa04af4e67c0'
pins={**freeze['pins'],**freeze['preserved_v1'],**freeze['unchanged_reused_sources']}
for path,digest in pins.items():assert sha(ROOT/path)==digest,path

snapshot_old=node_map(CLOUD/'hol_remaining100_snapshot_v1.py')
snapshot_new=node_map(CLOUD/'hol_remaining100_snapshot_v2.py')
unchanged=[]
for name,node in snapshot_old.items():
    if name=='json':continue
    assert dump(node)==dump(snapshot_new[name]),name
    unchanged.append(name)
assert set(snapshot_new)-set(snapshot_old)=={'strict_json_loads','unique_object','no_constant','finite_float','same_json'}
evidence_old=node_map(CLOUD/'hol_remaining100_evidence_v1.py')
evidence_new=node_map(CLOUD/'hol_remaining100_evidence_v2.py')
resource_unchanged=[]
for name in ('natural','finite_seconds','memory_headroom','process_identity'):
    assert dump(evidence_old[name])==dump(evidence_new[name]),name
    resource_unchanged.append(name)
old_resources=ast.unparse(evidence_old['verify_resource_evidence']).replace('json.loads(line)','strict_json_loads(line)')
assert old_resources==ast.unparse(evidence_new['verify_resource_evidence'])

producer_old=(CLOUD/'rebuild_hol_remaining100_v1.py').read_text()
producer_new=(CLOUD/'rebuild_hol_remaining100_v2.py').read_text()
for stem in ('hol_remaining100_snapshot','hol_remaining100_evidence','remaining100-linux-plan'):
    producer_new=producer_new.replace(stem+'_v2',stem+'_v1').replace(stem+'-v2',stem+'-v1')
producer_new=producer_new.replace(sha(CLOUD/'remaining100-linux-plan-v2.json'),sha(CLOUD/'remaining100-linux-plan-v1.json'))
assert producer_old==producer_new

changes={'schema','status','build_dir','evidence_dir','launch_argv','recipe','source_and_helper_pins','correction_scope','preserved_v1'}
for key in old.keys()|new.keys():
    if key not in changes:assert old.get(key)==new.get(key),key
assert new['build_dir'].endswith('/hol-linux-remaining100-v2')
assert new['evidence_dir'].endswith('/hol-linux-remaining100-evidence-v2')
normalized=json.loads(json.dumps(new['recipe']).replace(new['build_dir'],old['build_dir']))
assert normalized==old['recipe']
normalized_argv=[v.replace('-v2','-v1').replace('_v2','_v1')for v in new['launch_argv']]
assert normalized_argv==old['launch_argv']
samepins=dict(old['source_and_helper_pins'])
for stem in ('hol_remaining100_snapshot','hol_remaining100_evidence'):
    del samepins[str(CLOUD/(stem+'_v1.py'))]
    samepins[str(CLOUD/(stem+'_v2.py'))]=sha(CLOUD/(stem+'_v2.py'))
for rel in ('hol-remaining100-independent-source-review-v1.json','evidence/hol-remaining100-independent-source-v1/manifest.json'):
    samepins[str(CLOUD/rel)]=sha(CLOUD/rel)
assert samepins==new['source_and_helper_pins']

snap=Snapshot();data=c.load_contract(snap);sources,exports=c.source_contract(snap,data)
source_line_count=sum(len(Path(row['source']).read_text().splitlines())for row in sources)
core={'stdlib':str(Path(data['prefix'])/'lib/ocaml'),
      'package_dirs':{'zarith':str(Path(data['prefix'])/'lib/zarith'),'camlp5':str(Path(data['prefix'])/'lib/camlp5')}}
recipe=c.recipe(data,Path(new['build_dir']),core)
assert recipe==new['recipe'] and len(recipe)==106
assert all(row['command'][:2]==['/usr/bin/env','-i']for row in recipe)
assert [row['seconds']for row in recipe]==[90]*104+[30,1200]
assert len([row for row in recipe if row['label'].startswith('compile_')])==103
oldlink=data['prior_link_command'];oldobjects=oldlink[oldlink.index('zarith.cma')+1:-2]
link=recipe[-3]['command'];linkstart=link.index('zarith.cma')+1
assert link[linkstart:linkstart+len(oldobjects)]==oldobjects
assert len(link[linkstart+len(oldobjects):-2])==103
repo_pins={path:digest for path,digest in data['pin_paths'].items()if Path(path).is_relative_to(ROOT)}
for path,digest in repo_pins.items():snap.file(path,digest)
for name in c.CONTROL_NAMES:snap.file(CLOUD/name,freeze['unchanged_reused_sources'][str((CLOUD/name).relative_to(ROOT))])
pure_closure=('review_hol_remaining100_v2.py','hol_remaining100_snapshot_v2.py',
              'hol_remaining100_contract_v1.py','hol_remaining100_evidence_v2.py','hol_export_ownership_v1.py')
imports={}
for name in pure_closure:
    tree=ast.parse((CLOUD/name).read_text())
    found=[n.module for n in ast.walk(tree)if isinstance(n,ast.ImportFrom)]+[v.name for n in ast.walk(tree)if isinstance(n,ast.Import)for v in n.names]
    assert not any('rebuild_' in str(value) or value in ('subprocess','linux_job','hol_evidence')for value in found),name
    imports[name]=found
bindings=snap.finish()
for path,digest in pins.items():assert sha(ROOT/path)==digest,('after',path)
report={'schema':'hol_remaining100_independent_source_delta_v2','v1_frozen_preserved':True,
        'source_count':len(sources),'source_line_count':source_line_count,'exact_export_count':len(exports),
        'unqualified_export_names':sum('.'not in row['name']for row in exports),
        'repository_contract_pins_checked':len(repo_pins),'source_sha256':{r['source']:r['source_sha256']for r in sources},
        'all_ownership_and_conclusions_rederived':True,'all_ML_controls_unchanged':True,
        'snapshot_function_AST_unchanged_except_json':unchanged,
        'resource_arithmetic_function_AST_unchanged':resource_unchanged,
        'resource_sample_logic_unchanged_except_strict_decoder':True,
        'producer_identical_after_version_and_plan_hash_normalization':True,
        'all_nonversion_plan_fields_unchanged':True,'normalized_exact106recipe_unchanged':True,
        'recipe_rederived_independently_from_unchanged_contract':True,'new_suffix_compiles':103,
        'resource_policy':new['resource_policy'],'pure_auditor_imports':imports,'source_terminal_observations':bindings,
        'all_paths_read_are_repository_sources_frozen_metadata_or_fixtures':True,
        'actual_prefix_build_native_outputs_and_system_executables_read':False,
        'proof_tools_processes_or_locks_executed':False,'proof_acceptance':False,'full_port_complete':False}
with (DEST/'source-delta.json').open('x')as stream:json.dump(report,stream,indent=2,sort_keys=True);stream.write('\n')
print(json.dumps({k:report[k]for k in ('source_count','source_line_count','exact_export_count','repository_contract_pins_checked','new_suffix_compiles')}))
