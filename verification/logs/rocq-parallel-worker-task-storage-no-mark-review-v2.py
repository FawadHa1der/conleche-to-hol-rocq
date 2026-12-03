"""Read-only source/diff/provider review. No compiler, prover, process, Git or parent action."""
from pathlib import Path
import argparse,json,hashlib,re,difflib
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();load=lambda p:json.loads(Path(p).read_text())
a=argparse.ArgumentParser();a.add_argument('--output',required=True);a=a.parse_args();out=Path(a.output);assert not out.exists()
P=L/'rocq-parallel-worker-task-storage-source-proposal-v2.json';assert sha(P)=='952333212dd095720bf62a1fd9c4a91722bb5727cf7575da6565610e59d54306';p=load(P);repair=p['fidelity_repair']
oldp=Path(repair['preserved_v1_proposal']);assert sha(oldp)==repair['preserved_v1_proposal_sha256']=='5b02ca856f4572f863baadad6b1e110545bb9fdbc23342050194f3498dcbd180';old=load(oldp)
for path,h in repair['preserved_v1_source_snapshots'].items():assert sha(path)==h
for name,row in old['sources'].items():
 snap=L/('rocq-parallel-worker-task-storage-v1-'+name+'.v');assert sha(snap)==row['sha256']and snap.read_text()==row['source_text']
s=old['sources']['SourceParallelWorkerTaskStore']['source_text']
s=s.replace('relation covers its marking-free path. IO-error production and worker','relation covers its marking-free path: installed requires the stored\n    noMark flag to be true. Return and lost-claim rounds admit either flag.\n    IO-error production and worker')
s=s.replace('Inductive Cell:=Working(origin:O.Origin)(owner:nat)(pc:PC)','(** owner is an abstract caller/scheduler actor assignment. It is neither\n    the worker lane nor a proved native task/thread identity. *)\nInductive Cell:=Working(origin:O.Origin)(owner:nat)(pc:PC)')
s=s.replace('Inductive Round(owner lane:nat):','Inductive Round(owner lane:nat)(noMark:bool):')
s=s.replace('Round owner lane','Round owner lane noMark')
s=s.replace('Theorem round_actual owner lane pc','Theorem round_actual owner lane noMark pc')
s=s.replace('Theorem round_control owner lane pc','Theorem round_control owner lane noMark pc')
s=s.replace('Theorem no_round_after_return owner lane timing','Theorem no_round_after_return owner lane noMark timing')
needle=' |installed:forall timing cont low high before key outLow outHigh selected search claimed completed nextTiming packet next,\n';assert s.count(needle)==1;s=s.replace(needle,needle+' noMark=true->\n')
s=s.replace('completed nextTiming packet next Select Claim Timed];','completed nextTiming packet next NoMark Select Claim Timed];')
s=s.replace('Round owner(O.lane(O.code origin))','Round owner(O.lane(O.code origin))(O.noMark(O.code origin))')
s=s.replace('round_actual owner(O.lane(O.code birth))','round_actual owner(O.lane(O.code birth))(O.noMark(O.code birth))')
assert s==p['sources']['SourceParallelWorkerTaskStore']['source_text']==Path(p['sources']['SourceParallelWorkerTaskStore']['path']).read_text()
assert p['sources']['SourceParallelStoredTaskEffects']==old['sources']['SourceParallelStoredTaskEffects']
assert Path(p['sources']['SourceParallelStoredTaskEffects']['path']).read_text()==old['sources']['SourceParallelStoredTaskEffects']['source_text']
expected=''.join(difflib.unified_diff(old['sources']['SourceParallelWorkerTaskStore']['source_text'].splitlines(keepends=True),s.splitlines(keepends=True),fromfile='preserved-v1/SourceParallelWorkerTaskStore.v',tofile='v2/SourceParallelWorkerTaskStore.v'))
assert Path(repair['exact_diff']).read_text()==expected and sha(repair['exact_diff'])==repair['exact_diff_sha256']=='e2e07ace46a6e78e8387012d7f9a01e0da7907ded6dafa136159729f88ff9f27'
round_block=s[s.index('Inductive Round'):s.index('Theorem round_actual')]
return_block=round_block.split(' |returning:',1)[1].split(' |lost:',1)[0]
lost_block=round_block.split(' |lost:',1)[1].split(' |installed:',1)[0]
installed_block=round_block.split(' |installed:',1)[1]
assert 'noMark=true'not in return_block and 'noMark=true'not in lost_block
assert installed_block.count('noMark=true->')==1 and installed_block.index('noMark=true->')<installed_block.index('Q.Call ')
assert s.count('Round owner(O.lane(O.code origin))(O.noMark(O.code origin))')==2
assert s.count('next NoMark Select Claim Timed];')==2
# Create/publish, read/wait semantics, and immutable completed cells retain their exact bodies.
def between(text,start,end):return text[text.index(start):text.index(end,text.index(start))]
before=old['sources']['SourceParallelWorkerTaskStore']['source_text']
for start,end in [('Definition put','Section Program.'),(' |create:',' |advance:'),(' |publish:','Inductive Runs:'),('Lemma pending_other','Theorem no_round_after_return')]:
 assert between(s,start,end)==between(before,start,end),(start,end)
assert 'owner is an abstract caller/scheduler actor assignment'in s
assert 'No equality or disequality between owner, lane or handle is asserted.'in repair['owner_status']
cp=Path(p['baseline_checkpoint']);assert sha(cp)==p['baseline_checkpoint_sha256']=='0f44f34692cc89b8e5a511a2f5aee2fef3fe044c9ae320affb01fc36e6935c0c';c=load(cp);assert c['module_count']==4420
seen=set()
def visit(name):
 if name in seen:return
 seen.add(name);path=R/'rocq'/(name+'.v');h=sha(path);assert h==p['transitive_source_closure']['source_sha256'][name]
 if name not in p['sources']:assert h==c['objects'][name]['source_sha256']==old['transitive_source_closure']['source_sha256'][name]
 for block in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',path.read_text()):
  for dep in block.split():visit(dep)
for name,row in p['sources'].items():
 assert sha(row['path'])==row['sha256'] and Path(row['path']).read_text()==row['source_text']
 assert row['compiled']is False and row['kernel_checked']is False
 assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Admit)\b',re.sub(r'\(\*.*?\*\)','',row['source_text'],flags=re.S))
 assert row['direct_local_imports']==old['sources'][name]['direct_local_imports'];visit(name)
assert len(seen)==1618 and len(seen-set(p['sources']))==1616 and seen==set(p['transitive_source_closure']['source_sha256'])
for name,row in repair['provider_source_review'].items():assert sha(row['path'])==row['sha256']==c['objects'][name]['source_sha256']
for path,row in p['source_evidence'].items():assert sha(path)==row['sha256']
lean=Path(next(path for path in p['source_evidence']if path.endswith('ParInstall.lean')));lines=lean.read_text().splitlines()
for span,text in p['selected_ParInstall_lines'].items():
 a,b=map(int,span.split('-'));assert '\n'.join(lines[a-1:b])==text
assert 'if !sh.noMark then'in p['selected_ParInstall_lines']['603-623']
assert 'Runtime.markPersistent r'in p['selected_ParInstall_lines']['603-623']and 'Runtime.markPersistent cs'in p['selected_ParInstall_lines']['603-623']
result={'status':'stored_noMark_source_fidelity_v2_read_only_passed_no_compilation','proposal_sha256':sha(P),'reviewer_sha256':sha(__file__),'preserved_v1_proposal_sha256':sha(oldp),'exact_diff_sha256':sha(repair['exact_diff']),'new_source_hashes':{n:row['sha256']for n,row in p['sources'].items()},'stored_flag_passed_to_round':True,'installed_requires_noMark_true':True,'return_and_lost_allow_both_flags':True,'source_branch_direction_verified':'!sh.noMark marks r and cs; skip-mark provider requires noMark=true','create_publish_completed_cell_and_observation_bodies_unchanged':True,'owner_abstract_native_identity_unproved':True,'exact_old_provider_sources':1616,'new_source_units':2,'transitive_source_closure':1618,'source_provider_gaps':[],'both_sources_uncompiled_unsealed':True,'source_fidelity_v1_failure_preserved':True,'no_new_provider_or_semantic_callback':True,'no_compiler_proof_parent_or_global_metadata_action':True,'full_port_complete':False}
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
