"""Preserve failed attempt and prepare the exact parameter-only single-target retry. No compile."""
from pathlib import Path
import ast,copy,difflib,hashlib,json,re,shutil
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-order-signal'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def put(p,d):
 assert not p.exists();p.write_text(json.dumps(d,indent=2)+'\n')
P1=L/(S+'-firstcheck-proposal-v1.json');p1=load(P1);attempt=L/(S+'-firstcheck-attempt1-checkpoint.json');a=load(attempt)
assert sha(attempt)=='cc802b0c740c2b833a8d547616fbce2f7671a181fe152e214f62d32f9a46ba52' and a['helper_exited_and_reaped'] and a['helper_exit_code']==1 and a['passed_modules']==['SourceParallelSpawnTaskOrder']
for name,row in p1['sources'].items():
 source=R/'rocq'/(name+'.v');assert sha(source)==row['sha256'];archive=L/(S+'-attempt1-'+name+'.v');assert not archive.exists();shutil.copyfile(source,archive)
name='SourceParallelSpawnTaskOrder';snapshot=N/'main4428-retained-order-firstcheck-v1';assert not snapshot.exists();snapshot.mkdir()
for ext in ['.v','.vo']:
 source=N/'build'/(name+ext);assert sha(source)==a['outputs'][name][ext];shutil.copyfile(source,snapshot/source.name)
source=R/'rocq/SourceParallelSignalWaitValue.v';old=source.read_text();prefix='mode fuel pins ds hash parts base gate jobs owner key';assert old.count('S.Step '+prefix)==2 and old.count('S.Runs '+prefix)==2
new=old.replace('S.Step '+prefix,'S.Step owner key').replace('S.Runs '+prefix,'S.Runs owner key');source.write_text(new)
diff=L/(S+'-signal-parameter-repair-v2.diff');assert not diff.exists();diff.write_text(''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='attempt1/SourceParallelSignalWaitValue.v',tofile='attempt2/SourceParallelSignalWaitValue.v')))
C=R/p1['prior_checkpoint'];c=load(C);mods=['SourceParallelSignalWaitValue'];sources={mods[0]:{**p1['sources'][mods[0]],'sha256':sha(source),'source_text':new}}
seen=set()
def visit(name):
 if name in seen:return
 seen.add(name)
 for block in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',(R/'rocq'/(name+'.v')).read_text()):
  for dep in block.split():visit(dep)
visit(mods[0]);assert not(seen-set(mods)-set(c['objects']))
retained={**p1['retained_local_pairs'],'SourceParallelSpawnTaskOrder':{'source_sha256':a['outputs'][name]['.v'],'object_sha256':a['outputs'][name]['.vo']}}
b=load(p1['source_proposal']);b.update(status='parameter_only_repair_signal_source_bound_to4426_and_retained_Order',new_source_order=mods,sources=sources,accepted_direct_provider_tables={mods[0]:b['accepted_direct_provider_tables'][mods[0]]},proof_body_counts=[4],original_two_source_binding=p1['source_proposal'],original_two_source_binding_sha256=p1['source_proposal_sha256'],original_two_source_proposal=str(P1),original_two_source_proposal_sha256=sha(P1),exact_source_diff=str(diff),exact_source_diff_sha256=sha(diff),correction='SignalInstruction.Step and Runs retain only owner/key after Section generalization: their definitions do not mention mode/fuel/pins/ds/hash/parts/base/gate/jobs. Four invalid applications are corrected, with no other source changes. The original ill-typed source is archived, not represented as a prior proved proposition.',retained_local_pairs=retained,retained_Order_snapshot=str(snapshot),attempt1_receipt=str(attempt),attempt1_receipt_sha256=sha(attempt),no_source_edit_or_execution=False,no_compiler_execution=True)
SP=L/(S+'-firstcheck-source-binding-v2.json');put(SP,b)
p=copy.deepcopy(p1);p.update(status='prepared_parameter_only_signal_retry_no_launch',source_proposal=str(SP),source_proposal_sha256=sha(SP),new_modules=mods,sources=sources,direct_local_imports={mods[0]:sources[mods[0]]['direct_imports']},transitive_source_modules=len(seen),old_provider_modules=len(seen)-1,retained_local_pairs=retained,retained_Order_snapshot=str(snapshot),prior_wrapper=str(L/(S+'-firstcheck-v1.py')),prior_wrapper_sha256=sha(L/(S+'-firstcheck-v1.py')),preserved_source_statement_and_proof_bytes=False,exact_parameter_only_correction=True,root_source_review_applies_to_preserved_original_bytes=True,scope='One SignalWaitValue compile only after correcting four dropped-Section-parameter applications. Successful Order source/VO is retained and not rebuilt; original4426 guards/providers unchanged. No added premise or operational-definition change, no independent kernel acceptance.',metadata_generator=str(Path(__file__).resolve()),metadata_generator_sha256=sha(__file__))
for key,suffix in [('log','-firstcheck-attempt2.log'),('receipt','-firstcheck-attempt2-checkpoint.json'),('stdoutstderr','-firstcheck-attempt2-stdoutstderr.log')]:p[key]=str(L/(S+suffix));assert not Path(p[key]).exists()
p['command']=['python3',p['strict_builder'],'--prior-checkpoint',p['prior_checkpoint'],'--log',p['log'],'--time']+mods
for f in [SP,P1,Path(p1['source_proposal']),Path(p['prior_wrapper']),attempt,L/(S+'-firstcheck-attempt1.log'),L/(S+'-firstcheck-attempt1-stdoutstderr.log'),diff]+list(L.glob(S+'-attempt1-*.v')):p['preserved_evidence'][str(f)]=sha(f)
P=L/(S+'-firstcheck-proposal-v2.json');put(P,p)
h=Path(p['prior_wrapper']).read_text().replace(P1.name,P.name).replace(sha(P1),sha(P));ast.parse(h);H=L/(S+'-firstcheck-v2.py');assert not H.exists();H.write_text(h)
print(json.dumps({'proposal':sha(P),'helper':sha(H),'binding':sha(SP),'source':sha(source),'diff':sha(diff),'transitive':len(seen),'retained_pairs':retained},indent=2))
