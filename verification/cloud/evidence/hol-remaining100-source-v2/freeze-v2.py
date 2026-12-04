"""Freeze separately named V2 using only repository source and frozen metadata."""
import hashlib,json,os,re,shlex,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[4];C=ROOT/'verification/cloud';HERE=Path(__file__).parent
sys.path.insert(0,str(C))
def deny(event,args):
 if event in ('subprocess.Popen','os.system','os.fork','os.posix_spawn'):raise AssertionError('process forbidden')
 if event in ('open','os.scandir','os.listdir')and args and isinstance(args[0],(str,bytes,os.PathLike))and '/workspace/.proof-native'in os.fsdecode(args[0]):raise AssertionError('native/prefix/build access forbidden')
sys.addaudithook(deny)
from hol_remaining100_snapshot_v2 import Snapshot,strict_json_loads
import hol_remaining100_contract_v1 as c
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
oldpins=strict_json_loads((HERE/'preserved-v1-pins.json').read_bytes())
for name,digest in oldpins.items():assert sha(ROOT/name)==digest
peer_manifest=C/'evidence/hol-remaining100-independent-source-v1/manifest.json'
peer=strict_json_loads(peer_manifest.read_bytes())
for name,digest in peer['files'].items():assert sha(ROOT/name)==digest
s=Snapshot();data=c.load_contract(s);sources,exports=c.source_contract(s,data)
oldplan=s.json(C/'remaining100-linux-plan-v1.json','5d520631ab6c41711c3e9ca9df0d6ee47f8acfa3f85bcaf7b5547db7428dbe93')
first=oldplan['recipe'][0]['command'];includes=[first[i+1]for i,arg in enumerate(first)if arg=='-I']
pprow=next(row['command']for row in oldplan['recipe']if '-pp'in row['command']);pp=shlex.split(pprow[pprow.index('-pp')+1])
core_model={'stdlib':includes[0],'package_dirs':{'zarith':includes[2],'camlp5':pp[pp.index('-I')+1]}}
oldbuild=oldplan['build_dir'];newbuild=oldbuild.removesuffix('-v1')+'-v2'
new_evidence=oldplan['evidence_dir'].removesuffix('-v1')+'-v2'
newrecipe=c.recipe(data,Path(newbuild),core_model)
def relocate(value):
 if isinstance(value,str):return value.replace(oldbuild,newbuild)
 if isinstance(value,list):return [relocate(v)for v in value]
 if isinstance(value,dict):return {k:relocate(v)for k,v in value.items()}
 return value
assert newrecipe==relocate(oldplan['recipe'])
plan=dict(oldplan);plan.update(schema='hol_remaining100_linux_plan_v2',build_dir=newbuild,evidence_dir=new_evidence,recipe=newrecipe,
 status='source_only_v2_schema_json_correction_requires_root_and_independent_review')
pins={}
for name in oldplan['source_and_helper_pins']:
 newname=name.replace('hol_remaining100_snapshot_v1.py','hol_remaining100_snapshot_v2.py').replace('hol_remaining100_evidence_v1.py','hol_remaining100_evidence_v2.py')
 pins[newname]=s.file(newname)
for name in ['hol-remaining100-independent-source-review-v1.json','evidence/hol-remaining100-independent-source-v1/manifest.json']:
 path=C/name;pins[str(path)]=s.file(path)
plan['source_and_helper_pins']=pins
plan['launch_argv']=['python3','-B','verification/cloud/rebuild_hol_remaining100_v2.py','--build-dir',newbuild,'--evidence',new_evidence,'--execute']
plan['preserved_v1']={'rejected_plan_sha256':sha(C/'remaining100-linux-plan-v1.json'),'independent_rejection_sha256':sha(C/'hol-remaining100-independent-source-review-v1.json'),'independent_preservation_manifest_sha256':sha(peer_manifest)}
plan['correction_scope']='Strict runner primitives, duplicate-key/nonfinite JSON rejection, typed metadata comparisons and version/path bindings only; unchanged100 sources/516exports/106commands/limits.'
s.finish()
path=C/'remaining100-linux-plan-v2.json'
with path.open('x')as f:json.dump(plan,f,indent=2,sort_keys=True);f.write('\n')
plan_sha=sha(path)
producer=C/'rebuild_hol_remaining100_v2.py';producer.write_text(re.sub(r"PLAN_SHA = '[0-9a-f]+'","PLAN_SHA = '"+plan_sha+"'",producer.read_text(),count=1));producer_sha=sha(producer)
auditor=C/'review_hol_remaining100_v2.py';text=auditor.read_text();text=re.sub(r"PLAN_SHA = '[0-9a-f]+'","PLAN_SHA = '"+plan_sha+"'",text,count=1);text=re.sub(r"PRODUCER_SHA = '[0-9a-f]+'","PRODUCER_SHA = '"+producer_sha+"'",text,count=1);auditor.write_text(text)
names=['remaining100-linux-plan-v2.json','rebuild_hol_remaining100_v2.py','review_hol_remaining100_v2.py','hol_remaining100_snapshot_v2.py','hol_remaining100_evidence_v2.py','test_hol_remaining100_v2.py','HOL_REMAINING100_RECONSTRUCTION_V2.md']
reused=['hol_remaining100_contract_v1.py','remaining100-contract-v1.json','remaining100_prestate.ml','remaining100_exports.ml','remaining100_ledger.ml']
for name,digest in oldpins.items():assert sha(ROOT/name)==digest
for name,digest in peer['files'].items():assert sha(ROOT/name)==digest
record={'schema':'hol_remaining100_source_freeze_v2','status':'frozen_source_candidate_pending_independent_review','ready':False,'authorized':False,'accepted':False,'full_port_complete':False,
 'pins':{str((C/n).relative_to(ROOT)):sha(C/n)for n in names},'unchanged_reused_sources':{str((C/n).relative_to(ROOT)):sha(C/n)for n in reused},
 'preserved_v1':oldpins,'preserved_peer_file_count':len(peer['files']),'peer_files_rehashed_unchanged_before_and_after':True,
 'original100_source_and516_export_contract_unchanged':True,'new106_recipe_only_relocates_new_build_path':True,
 'resource_and_compiler_scope_changed':False,'actual_prefix_build_or_proof_evidence_read':False,'proof_process_or_lock_executed':False}
with (HERE/'freeze.json').open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'plan_sha256':plan_sha,'producer_sha256':producer_sha,'auditor_sha256':sha(auditor),'freeze_sha256':sha(HERE/'freeze.json'),'preserved_peer_files':len(peer['files'])}))
