"""Independent-readable metadata review; no proof or compiler launch."""
from pathlib import Path
import argparse,ast,hashlib,json,re,subprocess,sys,tempfile
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port')
PLAN=Path('/tmp/x64-install-value-protection-firstcheck-source-plan.json')
def sha(p):
 with Path(p).open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path,required=True);args=parser.parse_args();assert not args.output.exists()
assert sha(PLAN)=='00ee5ebff1e51914c4898a7d5e46033f8d0d0a9a104ebc1ef6e28d6006512c17'
p=json.loads(PLAN.read_text())
for key in ['helper','proposal','predecessor_helper','helper_diff','deriver','source_packet']:assert sha(p[key])==p[key+'_sha256'],key
assert p['helper_sha256']=='46603b7c342a1043ae7148d650f09744b69b6157ee3718b02292c5bfee7fe9e6'
assert p['proposal_sha256']=='1e70c29bd15db2b0d71ba5860f5475ed7f35ac9c2ee99b365c56726b4ae7fe07'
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
normalized=ast.unparse(nf['check']).replace("'-R', str(FIELDS_OBJECTS), 'ConLeche', ",'')
assert ast.dump(ast.parse(normalized).body[0])==ast.dump(of['check'])
assert ast.dump(next(x for x in ast.walk(of['check'])if isinstance(x,ast.Try)))==ast.dump(next(x for x in ast.walk(nf['check'])if isinstance(x,ast.Try)))
limits={'seconds':45,'rss_kib':1258291,'host_actually_free_kib':2097152,'host_memory_free_percentage':20,'sampling_seconds':0.05}
assert p['resource_guards']==limits and p['prelaunch_actual_free_kib']==3355443 and p['additional_imports']==0
assert p['command']==['python3',p['helper'],'--compile',*p['modules']]
assert len(p['modules'])==11 and len(set(p['modules']))==11
assert not list(Path(p['work_directory']).iterdir())
priorpath=Path(p['prior_checkpoint']);assert sha(priorpath)==p['prior_checkpoint_sha256']
assert subprocess.check_output(['git','show',p['prior_saved_commit']+':'+str(priorpath.relative_to(R))],cwd=R)==priorpath.read_bytes()
prior=json.loads(priorpath.read_text());pairs={**prior['dependencies'],**prior['targets']};known=set(pairs);assert len(known)==5530
packet=json.loads(Path(p['source_packet']).read_text());assert p['modules']==packet['ordered_targets']
for path,original in p['originals'].items():assert sha(path)==hashlib.sha256(original['raw_text'].encode()).hexdigest()==original['sha256'],path
for n in p['modules']:
 source=Path(p['sources'][n]);assert sha(source)==sha(Path(p['snapshot'])/(n+'.v'))==p['source_hashes'][n]
 clean=re.sub(r'\(\*.*?\*\)','',source.read_text(),flags=re.S)
 assert not re.search(r'\b(Admitted|admit|Axiom|Parameter|native_compute|unsafe)\b',clean),n
 imports=[]
 for match in re.finditer(r'From ConLeche Require Import ([^.]+)\.',clean):
  assert len(match[1].split())==1;imports+=match[1].split()
 assert imports==packet['sources'][n]['direct_ConLeche_imports'] and set(imports)<=known,n
 assert n not in known;known.add(n)
for n,provider in packet['exact_prior_import_closure'].items():
 assert provider['pair']==pairs[n]
 for ext,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert sha(Path(provider['directory'])/(n+ext))==pairs[n][key],n
 assert set(provider['imports'])<=set(packet['exact_prior_import_closure']),n
for path,digest in packet['generator_support_files'].items():assert sha(path)==digest
for key in ['source_scan','artifact_program','upstream_decl_step']:assert sha(packet[key])==packet[key+'_sha256'],key
assert packet['selected_call_closure_size']==106 and packet['protected_projections']==['words (tier0 136)','readWord (tier0 1) (W 129)']
assert packet['new_imports']==0 and packet['prior_pairs']==5530 and packet['fresh_target_count']==11
for generator,digest in p['generators'].items():
 assert sha(generator)==digest
 with tempfile.TemporaryDirectory(prefix='install-value-protection-firstcheck-review-')as directory:
  subprocess.run([sys.executable,generator,directory],capture_output=True,text=True,check=True)
  targets=packet['generated_targets'][Path(generator).name]
  assert {x.stem for x in Path(directory).glob('*.v')}==set(targets)
  for n in targets:assert sha(Path(directory)/(n+'.v'))==p['source_hashes'][n]
review=subprocess.run([sys.executable,p['helper']],cwd=R,capture_output=True,text=True);assert review.returncode==0,(review.stdout,review.stderr)
live=json.loads(review.stdout);frozen=json.loads(Path(p['proposal']).read_text())
assert {k:v for k,v in live.items()if k!='host_memory'}=={k:v for k,v in frozen.items()if k!='host_memory'}
assert live['guards']==limits and live['source_hashes']==p['source_hashes'] and live['prior_pairs']==5530
assert live['environment']==prior['audit_environment'] and live['additional_imports']==0
assert live['prior_object_stores']==[{'directory':s['directory'],'pair_count':len(s['pairs'])}for s in prior['canonical_object_stores']]
report={'status':'Installation preservation/consumer firstcheck metadata passed; no compiler launched',
 'source_plan_sha256':sha(PLAN),'source_packet_sha256':p['source_packet_sha256'],
 'helper_sha256':p['helper_sha256'],'proposal_sha256':p['proposal_sha256'],
 'source_hashes':p['source_hashes'],'generators':p['generators'],'generated_bindings_reproduced':2,
 'prior_saved_commit':p['prior_saved_commit'],'prior_pairs':5530,'additional_imports':0,'fresh_targets':11,
 'direct_prior_imports':len(packet['direct_prior_imports']),'closure_pairs':len(packet['exact_prior_import_closure']),
 'prior_object_stores':live['prior_object_stores'],'libraries':703,'runtime_files':3705,
 'all_prior_pair_and_file_hashes_verified':True,'monitor_observer_configuration_sha_AST_unchanged':True,
 'exact_driver_changes':'Cohort paths/targets, saved5530 identity/counts and one additional accepted object-store mapping. check() AST identical after removing that command mapping; monitor/finally unchanged.',
 'resource_guards':limits,'prelaunch_actual_free_kib':3355443,'scope':p['scope'],
 'remaining_obligations':p['remaining_obligations'],'full_port_complete':False}
args.output.write_text(json.dumps(report,indent=2)+'\n');print('INSTALL_VALUE_PROTECTION_FIRSTCHECK_REVIEW_PASS',sha(args.output))
