"""Bounded source/proposal/guard review only: no toolchain, processes or proof execution."""
from pathlib import Path
import argparse,ast,hashlib,json,re
W=Path(__file__).resolve().parents[3];R=W/'port';L=R/'verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);a=ap.parse_args();out=Path(a.output);assert not out.exists()
P=L/'rocq-parallel-install-spawn-prefix-firstcheck-proposal-v2.json';assert sha(P)=='a98b26daa5ac0a582eb005ec62a889cc252dc69aeb81bc1e57dc92f3dddfb692';p=load(P)
assert sha(p['source_proposal'])==p['source_proposal_sha256']=='18df833444a179b97c6194d79fa5812ba333c71717e65149e9aa117f8e27b3c4';original=load(p['source_proposal'])
assert p['sources']==original['sources'];assert p['new_modules']==list(p['sources'])==['SourceParallelInstallTaskOrigins','SourceParallelInstallSpawnPrefix']
review=Path(p['independent_source_review']);assert sha(review)==p['independent_source_review_sha256']=='d35b946e3819f81c5b69e9a1a70baa34bf695061e60b23de9d106a95d8fd74da';r=load(review)
C=R/p['prior_checkpoint'];assert sha(C)==p['prior_checkpoint_sha256']=='b718a160f357edcee84e03e0bc3f3c0427d4984d1950b8839693347fb828b8cd';c=load(C)
assert c['module_count']==p['prior_modules']==len(c['objects'])==4418 and c['assumption_categories']==p['prior_assumption_categories']=='all four empty'
assert c['compile_resource_limit_kib']==12582912 and c['compile_system_memory_free_percentage_floor']==20
for name,row in original['supporting_source_pins'].items():assert sha(row['path'])==row['sha256']
up=Path(original['upstream']['path']);assert sha(up)==original['upstream']['sha256'];lines=up.read_text().splitlines()
for n,line in original['upstream']['selected_lines'].items():assert lines[int(n)-1]==line
seen=set()
def visit(name):
 if name in seen:return
 seen.add(name);q=R/'rocq'/(name+'.v');s=q.read_text();h=sha(q)
 assert h==r['transitive_source_closure']['source_sha256'][name]
 if name not in p['new_modules']:assert h==c['objects'][name]['source_sha256']
 imports=sum([t.split()for t in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',s)],[])
 for dep in imports:visit(dep)
for name,row in p['sources'].items():
 assert sha(row['path'])==row['sha256'] and Path(row['path']).read_text()==row['source_text'] and name not in c['objects']
 assert not(W/'.proof-native/build'/(name+'.vo')).exists()
 imports=sum([t.split()for t in re.findall(r'From ConLeche Require Import\s+([\w\s]+)\.',row['source_text'])],[])
 assert imports==row['direct_local_imports']==p['direct_local_imports'][name]
 assert all(dep in c['objects']or dep in p['new_modules'][:p['new_modules'].index(name)]for dep in imports)
 assert not re.search(r'\b(?:Admitted|Axiom|Axioms|admit|Admit)\b',re.sub(r'\(\*.*?\*\)','',row['source_text'],flags=re.S));visit(name)
assert len(seen)==p['transitive_source_modules']==1659 and len(seen&set(c['objects']))==p['old_provider_modules']==1657
assert set(r['transitive_source_closure']['source_sha256'])==seen and not p['missing_original_provider_modules']
B=Path(p['strict_builder']);assert sha(B)==p['strict_builder_sha256']=='5d5f4fc2fa0cb9830101d0e866c76fe90a46bf6a2cc88de13fc1774aae88d5cb';s=B.read_text();ast.parse(s)
assert 'rss_limit = 12 * 1024 * 1024'in s and 'pressure_floor = 20'in s and 'time.monotonic() - start > 300'in s and "OCAMLRUNPARAM='o=1'"in s
assert 'finally:'in s and 'proc.wait()'in s and 'cannot rebuild frozen object'in s and s.count('verify_inputs()')==3
assert p['guard_policy']==dict(per_compiler_seconds=300,compiler_rss_kib=12582912,system_memory_free_percentage_floor=20,actual_free_kib_admission_floor=None,OCAMLRUNPARAM='o=1')
assert p['command']==['python3',str(B),'--prior-checkpoint',p['prior_checkpoint'],'--log',p['log'],'--time']+p['new_modules']
for key in ['log','receipt','stdoutstderr']:assert not Path(p[key]).exists()
wrapper=L/'rocq-parallel-install-spawn-prefix-firstcheck-v2.py';ast.parse(wrapper.read_text())
assert 'if percent<20:'in wrapper.read_text() and 'prelaunch_free_floor_kib=None'in wrapper.read_text() and 'if free<'not in wrapper.read_text()
result=dict(status='two_spawn_prefix_firstcheck_metadata_read_only_passed_no_compiler',proposal_sha256=sha(P),source_review_sha256=sha(review),reviewer_sha256=sha(__file__),wrapper_sha256=sha(wrapper),strict_builder_sha256=sha(B),prior_checkpoint_sha256=sha(C),prior_modules=4418,new_modules=p['new_modules'],transitive_source_modules=1659,prior_provider_modules=1657,unadmitted_modules=[],exact_source_bytes_unchanged=True,guards=p['guard_policy'],firstcheck_only=True,independent_kernel_required=True,full_port_complete=False,no_compiler_proof_or_parent_action=True)
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
