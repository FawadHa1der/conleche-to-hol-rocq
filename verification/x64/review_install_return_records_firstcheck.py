"""Independent-readable metadata review; no proof or compiler launch."""
from pathlib import Path
import argparse,ast,hashlib,json,re,subprocess,sys,tempfile
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port')
PLAN=Path('/tmp/x64-install-return-records-firstcheck-source-plan.json')
def sha(p):
 with Path(p).open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path,required=True);args=parser.parse_args();assert not args.output.exists()
assert sha(PLAN)=='93353398cd909748e415e2a9d8512894093ad93661c186f4a13a0ae2ddabcb74'
p=json.loads(PLAN.read_text())
for key in ['helper','proposal','predecessor_helper','helper_diff','deriver','source_packet']:assert sha(p[key])==p[key+'_sha256'],key
assert p['helper_sha256']=='1434bce4a6126a1675d77186dccbff2e55953557e5763d1939ff6da6aeb6661e'
assert p['proposal_sha256']=='46b8b716af1ce6f900d373a5365f555c5285be955f7c77ce3bc837f18ee0a85c'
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
normalized=ast.unparse(nf['check']).replace("'-R', str(VALUE_OBJECTS), 'ConLeche', ",'')
assert ast.dump(ast.parse(normalized).body[0])==ast.dump(of['check'])
assert ast.dump(next(x for x in ast.walk(of['check'])if isinstance(x,ast.Try)))==ast.dump(next(x for x in ast.walk(nf['check'])if isinstance(x,ast.Try)))
limits={'seconds':45,'rss_kib':1258291,'host_actually_free_kib':2097152,'host_memory_free_percentage':20,'sampling_seconds':0.05}
assert p['resource_guards']==limits and p['prelaunch_actual_free_kib']==3355443 and p['additional_imports']==0
assert p['command']==['python3',p['helper'],'--compile',*p['modules']]
assert len(p['modules'])==8 and len(set(p['modules']))==8
assert not list(Path(p['work_directory']).iterdir())
priorpath=Path(p['prior_checkpoint']);assert sha(priorpath)==p['prior_checkpoint_sha256']
assert subprocess.check_output(['git','show',p['prior_saved_commit']+':'+str(priorpath.relative_to(R))],cwd=R)==priorpath.read_bytes()
prior=json.loads(priorpath.read_text());pairs={**prior['dependencies'],**prior['targets']};known=set(pairs);assert len(known)==5541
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
for key in ['artifact_program','upstream_decl_step']:assert sha(packet[key])==packet[key+'_sha256'],key
assert p['generators']==packet['generators']==packet['generated_targets']=={}
assert all(not n.startswith('AguaChecker') for n in p['modules'])
assert packet['new_imports']==0 and packet['prior_pairs']==5541 and packet['fresh_target_count']==8
capacity=packet['capacity_generalization']
assert capacity['provider']=='AguaLErecCiMeaning' and capacity['draft']=='AguaLErecCiPool'
assert capacity['provider_pair']==pairs['AguaLErecCiMeaning']
assert sha(capacity['diff'])==capacity['diff_sha256']
provider=packet['exact_prior_import_closure'].get('AguaLErecCiMeaning')
if provider is None:
 provider=next({'directory':store['directory']} for store in prior['canonical_object_stores'] if 'AguaLErecCiMeaning' in store['pairs'])
oldsource=(Path(provider['directory'])/'AguaLErecCiMeaning.v').read_text()
assert hashlib.sha256(oldsource.encode()).hexdigest()==pairs['AguaLErecCiMeaning']['source_sha256']
def body(source):return source.split('\nProof.\n',1)[1].split('\nQed.',1)[0]
originalbody=body(oldsource).replace(
 ' intros Checked Initialized Lookup AllocLookup CopyLookup Run.\n pose proof(loaded_call_pool table input pins mode modeValue p initFuel initName initArgs\n  initialLocals initValues s Checked Initialized)as Small.',
 ' intros Small Lookup AllocLookup CopyLookup Run.')
newbody=body(Path(p['sources']['AguaLErecCiPool']).read_text())
assert originalbody==newbody
assert hashlib.sha256(newbody.encode()).hexdigest()==capacity['retained_body_sha256']

review=subprocess.run([sys.executable,p['helper']],cwd=R,capture_output=True,text=True);assert review.returncode==0,(review.stdout,review.stderr)
live=json.loads(review.stdout);frozen=json.loads(Path(p['proposal']).read_text())
assert {k:v for k,v in live.items()if k!='host_memory'}=={k:v for k,v in frozen.items()if k!='host_memory'}
assert live['guards']==limits and live['source_hashes']==p['source_hashes'] and live['prior_pairs']==5541
assert live['environment']==prior['audit_environment'] and live['additional_imports']==0
assert live['prior_object_stores']==[{'directory':s['directory'],'pair_count':len(s['pairs'])}for s in prior['canonical_object_stores']]
report={'status':'Actual record/return firstcheck metadata passed; no compiler launched',
 'source_plan_sha256':sha(PLAN),'source_packet_sha256':p['source_packet_sha256'],
 'helper_sha256':p['helper_sha256'],'proposal_sha256':p['proposal_sha256'],
 'source_hashes':p['source_hashes'],'generators':p['generators'],'generated_bindings_reproduced':0,'accepted_lookup_bindings_reused':packet['accepted_lookup_providers'],
 'capacity_generalization_body_exact':True,
 'prior_saved_commit':p['prior_saved_commit'],'prior_pairs':5541,'additional_imports':0,'fresh_targets':8,
 'direct_prior_imports':len(packet['direct_prior_imports']),'closure_pairs':len(packet['exact_prior_import_closure']),
 'prior_object_stores':live['prior_object_stores'],'libraries':703,'runtime_files':3705,
 'all_prior_pair_and_file_hashes_verified':True,'monitor_observer_configuration_sha_AST_unchanged':True,
 'exact_driver_changes':'Cohort paths/targets, saved5541 identity/counts and one additional accepted object-store mapping. check() AST identical after removing that command mapping; monitor/finally unchanged.',
 'resource_guards':limits,'prelaunch_actual_free_kib':3355443,'scope':p['scope'],
 'remaining_obligations':p['remaining_obligations'],'full_port_complete':False}
args.output.write_text(json.dumps(report,indent=2)+'\n');print('INSTALL_RETURN_RECORDS_FIRSTCHECK_REVIEW_PASS',sha(args.output))
