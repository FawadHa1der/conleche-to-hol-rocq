"""Exact textual retarget of the reviewed advisory observer; never executes it."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=Path(__file__).parent
old=E/'persistent-string-promotion-v13-advisory-identity-width-source-v1/observe.py';raw=old.read_bytes();assert hashlib.sha256(raw).hexdigest()=='87223ef03f0d5df5d85451586e2d919cd89ef433c52e8761aa1de0be97983758'
text=raw.decode();changes=[
 ('persistent-string-promotion-v13-advisory-identity-width-source-v1/observe.py','persistent-string-promotion-v13-advisory-identity-width-source-v2/observe.py'),
 ('persistent-string-promotion-v13-advisory-identity-width-observation-v1','persistent-string-promotion-v13-advisory-identity-width-observation-v2'),
 ('persistent-string-promotion-boundary-selection-v10-draft/source-resolution-observation-v1','persistent-string-promotion-boundary-selection-v11-draft/source-resolution-observation-v1'),
 ('9bf8e5511c451c00be6143ba69927498a30493ff12f9e69336b184ccae0295dd','3b38cf56142243822c0c69c8bcf7fc1a60e842eaa32f983c32b208f4d22e8447'),
 ('b9183dfb4e33e6e648e257fb4f9961b568f9a8441ec32c57b1abd32eb8d02a63','125afcfd300e09973509d08ecf3c61f88b36c85789912b6f1f18912269e4e60b'),
 ('persistent-string-promotion-v13-initial-selection-root-source-observation-v1.json','persistent-string-promotion-v13-initial-selection-root-source-observation-v2.json'),
 ('66f06d30745297cb98a37c43d60b842473e04daa9e435e79f71aebe197c0e2d1','cd947d91156cddb0285a224c1f3aad158cce0080615550627464a5abd1b606ed'),
 ("root['input_count']==15714","root['input_count']==15721"),
 ("root['physical_bytes_stat_only']==1879111469","root['physical_bytes_stat_only']==1879160269")]
for before,after in changes:assert text.count(before)==1;text=text.replace(before,after)
new=text.encode();trees=[ast.parse(raw),ast.parse(new)]
def nodes(tree):
 out={}
 for n in tree.body:
  if isinstance(n,(ast.FunctionDef,ast.ClassDef)):out[n.name]=ast.dump(n,include_attributes=False)
  elif isinstance(n,ast.Assign):
   for target in n.targets:
    if isinstance(target,ast.Name):out[target.id]=ast.dump(n,include_attributes=False)
 return out
a,b=map(nodes,trees);assert a.keys()==b.keys();different=sorted(k for k in a if a[k]!=b[k]);assert different==['CENSUS','DECLARATION','OBS','OUTPUT','ROOT_OBSERVATION','SELF','main']
restored=text
for before,after in reversed(changes):assert restored.count(after)==1;restored=restored.replace(after,before)
assert restored.encode()==raw
target=O/'observe.py'
with target.open('xb')as f:f.write(new)
refs={
 'declaration':{'path':str(E/'persistent-string-promotion-boundary-selection-v11-draft/source-resolution-observation-v1/declaration.json'),'sha256':'3b38cf56142243822c0c69c8bcf7fc1a60e842eaa32f983c32b208f4d22e8447'},
 'census':{'path':str(E/'persistent-string-promotion-boundary-selection-v11-draft/source-resolution-observation-v1/stat-census.json'),'sha256':'125afcfd300e09973509d08ecf3c61f88b36c85789912b6f1f18912269e4e60b'},
 'root_observation':{'path':str(C/'persistent-string-promotion-v13-initial-selection-root-source-observation-v2.json'),'sha256':'cd947d91156cddb0285a224c1f3aad158cce0080615550627464a5abd1b606ed'}}
docs={}
for k,ref in refs.items():
 p=Path(ref['path']);data=p.read_bytes();assert len(data)<=16*2**20 and hashlib.sha256(data).hexdigest()==ref['sha256'];docs[k]=json.loads(data)
assert docs['root_observation']['source_observation_checked']is True and docs['root_observation']['declaration']==refs['declaration']and docs['root_observation']['stat_census']==refs['census']
assert docs['declaration']['file_count']==docs['root_observation']['input_count']==docs['census']['file_count']==15721
assert docs['root_observation']['physical_bytes_stat_only']==docs['census']['physical_bytes']==1879160269
assert docs['declaration']['input_refs'].keys()==docs['census']['rows'].keys()
assert all(row['declared_sha256']==docs['declaration']['input_refs'][p]for p,row in docs['census']['rows'].items())
report={'schema':'promotion_v13_advisory_width_observer_retry_retarget_v1','historical_source':{'path':str(old),'sha256':hashlib.sha256(raw).hexdigest()},'new_source':{'path':str(target),'sha256':hashlib.sha256(new).hexdigest(),'bytes':len(new)},'changed_named_AST_nodes':different,'exact_replacements':changes,'all_other_source_bytes_unchanged':True,'source_inputs':refs,'output_directory':str(E/'persistent-string-promotion-v13-advisory-identity-width-observation-v2'),'actual_input_count_from_metadata':15721,'actual_advisory_size_sum_from_metadata':1879160269,'root_alone_may_execute_main_after_source_review':True,'collection_and_serializer_algorithms_unchanged':True,'source_generation_executed_observer':False,'payload_reads_or_stat_calls_performed':False,'current_identity_widths_or_absence_claimed':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'source-retarget.json';data=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
with p.open('xb')as f:f.write(data)
print(json.dumps({'source':report['new_source'],'retarget':{'path':str(p),'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data)},'observer_executed':False,'full_port_complete':False},sort_keys=True))
