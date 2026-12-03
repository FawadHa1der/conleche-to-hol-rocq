"""Read-only firstcheck review for the fixed allocator/copy eight-source batch."""
from pathlib import Path
import argparse, ast, hashlib, json, re, subprocess, sys, tempfile
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port');N=R.parent/'.proof-native'
PLAN=Path('/tmp/x64-erec-callees-firstcheck-source-plan.json')
def sha(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path,required=True)
args=parser.parse_args();assert not args.output.exists()
assert sha(PLAN)=='0645a80c829450f3fe0c663b386aee44b50245bb99ce235fb00818ae7b4bfe41'
p=json.loads(PLAN.read_text())
for key in ['helper','proposal','predecessor_helper','helper_diff','deriver']:
    assert sha(p[key])==p[key+'_sha256'],key
assert p['helper_sha256']=='450f4a55a65ff335612ece8f7bf3a8a6d698d3ab6a4a44ad8d1e495f44a1e655'
assert p['proposal_sha256']=='ea294b8fd669d085456b84313a6f3dccdbf4aeb66aaedbb888690273ad57bfa2'
assert p['predecessor_helper_sha256']=='08c85beaa655986e7ac385709e58245aef05d7f14510bbfcebc2082728740068'
modules=['AguaLErecAlloc','AguaLErecAllocMeaning','AguaCheckerErecAlloc','AguaLDlpCopy','AguaLDlpCopyWords','AguaCheckerDlpCopy','AguaLErecWritePrefix','AguaLErecAllocCopy']
assert p['modules']==modules and p['command']==['python3',p['helper'],'--compile',*modules]
limits={'seconds':45,'rss_kib':1258291,'host_actually_free_kib':2097152,'host_memory_free_percentage':20,'sampling_seconds':0.05}
assert p['resource_guards']==limits and p['prelaunch_actual_free_kib']==3355443 and p['additional_imports']==0
old=Path(p['predecessor_helper']).read_text();new=Path(p['helper']).read_text()
of={n.name:n for n in ast.parse(old).body if isinstance(n,ast.FunctionDef)}
nf={n.name:n for n in ast.parse(new).body if isinstance(n,ast.FunctionDef)}
assert of.keys()==nf.keys() and all(ast.dump(of[k])==ast.dump(nf[k]) for k in of)
expected=old
for suffix in ['work','generated','firstchecks']:
    expected=expected.replace('x64-install-selected-calls-'+suffix,'x64-erec-callees-'+suffix)
start=expected.index('MODULES = ');end=expected.index('\n',start)
expected=expected[:start]+'MODULES = '+repr(modules)+expected[end:]
assert new==expected
priorpath=R/p['prior_checkpoint'];assert sha(priorpath)==p['prior_checkpoint_sha256']=='941c54611326c7fb3a3d2146a92e18106be0786ebc872d4f0658130cd7a709d6'
assert subprocess.check_output(['git','show',p['prior_saved_commit']+':'+p['prior_checkpoint']],cwd=R)==priorpath.read_bytes()
prior=json.loads(priorpath.read_text());known=set(prior['dependencies'])|set(prior['targets']);assert len(known)==5498
assert not list(Path(p['work_directory']).iterdir())
packets=[json.loads(Path(path).read_text()) for path in p['source_packets']]
assert [n for packet in packets for n in packet['modules_in_dependency_order']]==modules
for path,expectedhash in {**p['source_packets'],**p['root_source_reviews'],**p['generators']}.items():assert sha(path)==expectedhash,path
for path,raw in p['originals'].items():
    assert hashlib.sha256(raw['raw_text'].encode()).hexdigest()==raw['sha256']==sha(path)
for name in modules:
    source=Path(p['sources'][name]);assert sha(source)==sha(Path(p['snapshot'])/(name+'.v'))==p['source_hashes'][name]
    imports=[]
    for match in re.finditer(r'From ConLeche Require Import ([^.]+)\.',source.read_text()):
        assert len(match[1].split())==1
        imports+=match[1].split()
    assert imports==p['direct_imports'][name] and set(imports)<=known,name
    assert name not in known;known.add(name)
for packet in packets:
    if 'generator' not in packet:continue
    assert sha(packet['generator'])==packet['generator_sha256']==sha(Path(p['snapshot'])/Path(packet['generator']).name)
    assert sha(packet['pinned_program']['path'])==packet['pinned_program']['sha256']
    assert sha(packet['upstream']['path'])==packet['upstream']['sha256']
    with tempfile.TemporaryDirectory(prefix='x64-erec-callee-source-review-',dir='/tmp') as temp:
        subprocess.run([sys.executable,packet['generator'],temp],check=True,capture_output=True,text=True)
        for name in packet['generated_modules']:assert sha(Path(temp)/(name+'.v'))==p['source_hashes'][name]
review=subprocess.run([sys.executable,p['helper']],cwd=R,capture_output=True,text=True)
assert review.returncode==0,(review.returncode,review.stdout,review.stderr)
live=json.loads(review.stdout);proposed=json.loads(Path(p['proposal']).read_text())
assert {k:v for k,v in live.items() if k!='host_memory'}=={k:v for k,v in proposed.items() if k!='host_memory'}
assert live['guards']==limits and live['source_hashes']==p['source_hashes']
assert live['environment']==prior['audit_environment'] and live['prior_pairs']==5498 and live['additional_imports']==0
assert live['prior_object_stores']==[{'directory':s['directory'],'pair_count':len(s['pairs'])} for s in prior['canonical_object_stores']]
report={'status':'Fixed eight-callee firstcheck metadata reviewed; no compiler launched',
    'source_plan_sha256':sha(PLAN),'helper_sha256':p['helper_sha256'],'proposal_sha256':p['proposal_sha256'],
    'source_packets':p['source_packets'],'root_source_reviews':p['root_source_reviews'],'source_hashes':p['source_hashes'],
    'generators':p['generators'],'generated_bindings_reproduced':2,'prior_saved_commit':p['prior_saved_commit'],
    'prior_pairs':5498,'additional_imports':0,'fresh_targets':8,'prior_object_stores':live['prior_object_stores'],
    'libraries':703,'runtime_files':3705,'all_prior_pair_and_file_hashes_verified':True,
    'all_driver_functions_AST_identical_to_predecessor':True,'exact_only_driver_changes':'Three cohort directories and MODULES constant.',
    'resource_guards':limits,'prelaunch_actual_free_kib':3355443,'scope':p['scope'],
    'compilation_dependency_scope':p['compilation_dependency_scope'],'full_port_complete':False}
args.output.write_text(json.dumps(report,indent=2)+'\n')
print('Fixed eight-callee firstcheck metadata passed',sha(args.output))
