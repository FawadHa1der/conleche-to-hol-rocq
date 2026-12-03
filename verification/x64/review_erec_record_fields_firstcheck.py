"""Metadata-only firstcheck review. No proof/compiler is launched."""
from pathlib import Path
import argparse,ast,hashlib,json,re,subprocess,sys,tempfile
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port')
PLAN=Path('/tmp/x64-erec-record-fields-firstcheck-source-plan.json')
def sha(p):
 with Path(p).open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path,required=True);args=parser.parse_args();assert not args.output.exists()
assert sha(PLAN)=='67b60480b8f86f42527fe2fa9e8c51a0d149df79ddcb164fef542e5b2f232644'
p=json.loads(PLAN.read_text())
for key in ['helper','proposal','predecessor_helper','helper_diff','deriver','source_packet','root_source_review']:assert sha(p[key])==p[key+'_sha256'],key
assert p['helper_sha256']=='d2431c84f699455cdbc2293e6dd87066aa59b290ecb14ebca016ffe9378f4110'
assert p['proposal_sha256']=='58b2f80e574fb9762d2dfc1772327250af598f34605bab266ef5c6609f4ed84e'
old=Path(p['predecessor_helper']).read_text();new=Path(p['helper']).read_text();expected=old
for a,b in p['exact_driver_replacements']:assert a in expected;expected=expected.replace(a,b)
assert new==expected
back=new
for a,b in reversed(p['exact_driver_replacements']):assert b in back;back=back.replace(b,a)
assert back==old
of={x.name:x for x in ast.parse(old).body if isinstance(x,ast.FunctionDef)};nf={x.name:x for x in ast.parse(new).body if isinstance(x,ast.FunctionDef)}
assert of.keys()==nf.keys()
for n in of:
 if n not in ['verify','check']:assert ast.dump(of[n])==ast.dump(nf[n]),n
# Only the command's one additional accepted-store mapping differ in check().
oldcheck=ast.dump(of['check']);newchecktext=ast.unparse(nf['check'])
normalized=newchecktext.replace("'-R', str(ENCLOSING_OBJECTS), 'ConLeche', ",'')
assert ast.dump(ast.parse(normalized).body[0])==oldcheck
assert ast.dump(next(x for x in ast.walk(of['check'])if isinstance(x,ast.Try)))==ast.dump(next(x for x in ast.walk(nf['check'])if isinstance(x,ast.Try)))
limits={'seconds':45,'rss_kib':1258291,'host_actually_free_kib':2097152,'host_memory_free_percentage':20,'sampling_seconds':0.05}
assert p['resource_guards']==limits and p['prelaunch_actual_free_kib']==3355443 and p['additional_imports']==0
assert p['command']==['python3',p['helper'],'--compile',*p['modules']]
assert len(p['modules'])==8 and len(set(p['modules']))==8
assert not list(Path(p['work_directory']).iterdir())
priorpath=Path(p['prior_checkpoint']);assert sha(priorpath)==p['prior_checkpoint_sha256']
assert subprocess.check_output(['git','show',p['prior_saved_commit']+':'+str(priorpath.relative_to(R))],cwd=R)==priorpath.read_bytes()
prior=json.loads(priorpath.read_text());known=set(prior['dependencies'])|set(prior['targets']);assert len(known)==5522
packet=json.loads(Path(p['source_packet']).read_text());assert p['modules']==packet['ordered_targets']
for path,original in p['originals'].items():assert sha(path)==hashlib.sha256(original['raw_text'].encode()).hexdigest()==original['sha256'],path
for n in p['modules']:
 source=Path(p['sources'][n]);assert sha(source)==sha(Path(p['snapshot'])/(n+'.v'))==p['source_hashes'][n]
 imports=[]
 for match in re.finditer(r'From ConLeche Require Import ([^.]+)\.',source.read_text()):
  assert len(match[1].split())==1;imports+=match[1].split()
 assert imports==packet['sources'][n]['direct_ConLeche_imports'] and set(imports)<=known,n
 assert n not in known;known.add(n)
rootreview=json.loads(Path(p['root_source_review']).read_text())
assert len(rootreview['source_sha256'])==6
for n,digest in rootreview['source_sha256'].items():assert digest==p['source_hashes'][n]
for path,digest in packet['generator_support_files'].items():assert sha(path)==digest
assert packet['decl_read_offsets']==[2,5,6,7,8]
for generator,digest in p['generators'].items():
 assert sha(generator)==digest
 with tempfile.TemporaryDirectory(prefix='erec-record-fields-firstcheck-review-')as directory:
  subprocess.run([sys.executable,generator,directory],capture_output=True,text=True,check=True)
  for n in ['AguaCheckerErecCiMeaning','AguaCheckerErecVgMeaning']:assert sha(Path(directory)/(n+'.v'))==p['source_hashes'][n]
review=subprocess.run([sys.executable,p['helper']],cwd=R,capture_output=True,text=True);assert review.returncode==0,(review.stdout,review.stderr)
live=json.loads(review.stdout);frozen=json.loads(Path(p['proposal']).read_text())
assert {k:v for k,v in live.items()if k!='host_memory'}=={k:v for k,v in frozen.items()if k!='host_memory'}
assert live['guards']==limits and live['source_hashes']==p['source_hashes'] and live['prior_pairs']==5522
assert live['environment']==prior['audit_environment'] and live['additional_imports']==0
assert live['prior_object_stores']==[{'directory':s['directory'],'pair_count':len(s['pairs'])}for s in prior['canonical_object_stores']]
report={'status':'Record-field firstcheck metadata passed; no compiler launched','source_plan_sha256':sha(PLAN),'source_packet_sha256':p['source_packet_sha256'],'root_source_review_sha256':p['root_source_review_sha256'],'helper_sha256':p['helper_sha256'],'proposal_sha256':p['proposal_sha256'],'source_hashes':p['source_hashes'],'generators':p['generators'],'generated_bindings_reproduced':2,'prior_saved_commit':p['prior_saved_commit'],'prior_pairs':5522,'additional_imports':0,'fresh_targets':8,'prior_object_stores':live['prior_object_stores'],'libraries':703,'runtime_files':3705,'all_prior_pair_and_file_hashes_verified':True,'monitor_observer_configuration_sha_AST_unchanged':True,'exact_driver_changes':'Cohort paths/targets, saved5522 identity/counts and one additional accepted object-store mapping. check() AST identical after removing that command mapping; monitor/finally unchanged.','resource_guards':limits,'prelaunch_actual_free_kib':3355443,'scope':p['scope'],'remaining_obligations':p['remaining_obligations'],'full_port_complete':False}
args.output.write_text(json.dumps(report,indent=2)+'\n');print('RECORD_FIELDS_FIRSTCHECK_REVIEW_PASS',sha(args.output))
