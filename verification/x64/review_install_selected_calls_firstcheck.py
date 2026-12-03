from pathlib import Path
import argparse, ast, hashlib, json, re, subprocess, sys, tempfile
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port')
N=R.parent/'.proof-native'
PLAN=Path('/tmp/x64-install-selected-calls-firstcheck-source-plan.json')
def sha(path):
    with Path(path).open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path,required=True);args=parser.parse_args();assert not args.output.exists()
p=json.loads(PLAN.read_text())
for key in ['source_proposal','source_root_review','helper','proposal','predecessor_helper','helper_derivation','helper_diff']:
    assert sha(p[key])==p[key+'_sha256'],key
assert p['source_proposal_sha256']=='44252cc613592facd03d1a2d2338cd1535a1c0192a991646093c7b780a55ccb7'
assert p['source_root_review_sha256']=='429a317eca247175cb3f647811b54e4e49b4f11efd8b9479352fac51c4bd0d37'
assert p['helper_sha256']=='08c85beaa655986e7ac385709e58245aef05d7f14510bbfcebc2082728740068'
assert p['proposal_sha256']=='ed4296973935c6be98dac77e9ec84b0c1977f5e904d225fb402e3ba35aa10aaf'
s=json.loads(Path(p['source_proposal']).read_text())
assert p['modules']==s['modules_in_dependency_order'] and len(set(p['modules']))==8
assert p['source_hashes']==s['source_hashes']
assert p['command']==['python3',p['helper'],'--compile',*p['modules']]
assert p['resource_guards']=={'seconds':45,'rss_kib':1258291,'host_actually_free_kib':2097152,'host_memory_free_percentage':20,'sampling_seconds':0.05}
assert p['prelaunch_actual_free_kib']==3355443 and p['additional_imports']==0
priorpath=R/p['prior_checkpoint'];assert sha(priorpath)==p['prior_checkpoint_sha256']=='941c54611326c7fb3a3d2146a92e18106be0786ebc872d4f0658130cd7a709d6'
assert subprocess.check_output(['git','show',p['prior_saved_commit']+':'+p['prior_checkpoint']],cwd=R)==priorpath.read_bytes()
prior=json.loads(priorpath.read_text());known=set(prior['dependencies'])|set(prior['targets']);assert len(known)==5498
assert not list(Path(p['work_directory']).iterdir()),'initial isolated work must be empty'
for name in p['modules']:
    src=(Path(s['generated_directory'])if name in s['generated_modules']else R/'rocq')/(name+'.v')
    assert sha(src)==sha(Path(s['snapshot'])/(name+'.v'))==p['source_hashes'][name]
    deps=[]
    for m in re.finditer(r'From ConLeche Require Import ([^.]+)\.',src.read_text()):
        assert len(m[1].split())==1
        deps+=m[1].split()
    assert deps==s['direct_imports'][name] and set(deps)<=known,name
    assert name not in known;known.add(name)
assert len(known)==5506
assert sha(s['generator'])==sha(Path(s['snapshot'])/Path(s['generator']).name)==s['generator_sha256']
assert sha(R/s['pinned_program']['path'])==s['pinned_program']['sha256']
assert sha(s['upstream']['path'])==s['upstream']['sha256']
with tempfile.TemporaryDirectory(prefix='x64-selected-calls-review-',dir='/tmp')as temp:
    subprocess.run([sys.executable,s['generator'],temp],check=True,capture_output=True,text=True)
    for name in s['generated_modules']:assert sha(Path(temp)/(name+'.v'))==p['source_hashes'][name]
old=Path(p['predecessor_helper']).read_text();new=Path(p['helper']).read_text()
of={n.name:n for n in ast.parse(old).body if isinstance(n,ast.FunctionDef)}
nf={n.name:n for n in ast.parse(new).body if isinstance(n,ast.FunctionDef)}
for name in ['sha','memory','preserve_prelaunch_observation','configuration','source']:
    assert ast.dump(of[name])==ast.dump(nf[name]),name
oldmap="'-R', str(PRIOR_OBJECTS), 'ConLeche', '-R', str(IMPORT_OBJECTS), 'ConLeche', '-R', '.', 'ConLeche'"
newmap="'-R', str(PRIOR_OBJECTS), 'ConLeche', '-R', str(IMPORT_OBJECTS), 'ConLeche', '-R', str(SELECTION_OBJECTS), 'ConLeche', '-R', '.', 'ConLeche'"
assert ast.get_source_segment(new,nf['check'])==ast.get_source_segment(old,of['check']).replace(oldmap,newmap)
for name,value in [('MODULES',p['modules']),('LIMITS',p['resource_guards'])]:
    found=[n for n in ast.parse(new).body if isinstance(n,ast.Assign)and isinstance(n.targets[0],ast.Name)and n.targets[0].id==name]
    assert len(found)==1 and ast.literal_eval(found[0].value)==value
# No --compile: this reads all exact prior stores, files, libraries and runtime.
review=subprocess.run([sys.executable,p['helper']],cwd=R,capture_output=True,text=True)
assert review.returncode==0,(review.returncode,review.stdout,review.stderr)
live=json.loads(review.stdout);proposed=json.loads(Path(p['proposal']).read_text())
assert {k:v for k,v in live.items()if k!='host_memory'}=={k:v for k,v in proposed.items()if k!='host_memory'}
assert live['guards']==p['resource_guards'] and live['source_hashes']==p['source_hashes']
assert live['environment']==prior['audit_environment'] and live['prior_pairs']==5498 and live['additional_imports']==0
assert live['prior_object_stores']==[{'directory':x['directory'],'pair_count':len(x['pairs'])}for x in prior['canonical_object_stores']]
report={'status':'Eight-source firstcheck metadata review passed; no compiler launched','source_plan_sha256':sha(PLAN),
        'helper_sha256':p['helper_sha256'],'proposal_sha256':p['proposal_sha256'],'source_root_review_sha256':p['source_root_review_sha256'],
        'source_proposal_sha256':p['source_proposal_sha256'],'source_hashes':p['source_hashes'],'generator_sha256':s['generator_sha256'],
        'generated_source_reproduced':True,'prior_saved_commit':p['prior_saved_commit'],'prior_pairs':5498,'additional_imports':0,
        'fresh_targets':8,'prospective_total':5506,'prior_object_stores':live['prior_object_stores'],'library_count':703,'runtime_count':3705,
        'all_prior_pair_and_file_hashes_verified':True,'monitor_observer_configuration_finally_reap_exact':True,
        'check_only_change':'Add the third immutable prior mapping before the fresh isolated work directory.',
        'guards':p['resource_guards'],'prelaunch_actual_free_kib':3355443,'scope':p['scope'],'full_port_complete':False}
args.output.write_text(json.dumps(report,indent=2)+'\n');print('Eight-source metadata-only review passed',sha(args.output))
