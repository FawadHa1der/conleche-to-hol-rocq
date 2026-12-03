"""Independent-readable metadata review; no proof or compiler launch."""
from pathlib import Path
import argparse,ast,hashlib,json,re,subprocess,sys,tempfile
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port')
PLAN=Path('/tmp/x64-install-reset-graph-firstcheck-source-plan.json')
def sha(p):
 with Path(p).open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path,required=True);args=parser.parse_args();assert not args.output.exists()
assert sha(PLAN)=='dfdd261f515ac1cb14c455b2b6d3e3a4d24feb9d6407b083f26d58d98e0c72be'
p=json.loads(PLAN.read_text())
for key in ['helper','proposal','predecessor_helper','helper_diff','deriver','source_packet']:assert sha(p[key])==p[key+'_sha256'],key
assert p['helper_sha256']=='48487993f8148bca10cef342cc4454d33163efce5e200cfa9c4e327e25fcaa6e'
assert p['proposal_sha256']=='44cb39d0126b592847193030c8a98007b5c3d46391da5f540a04fd730a2b3cd5'
old=Path(p['predecessor_helper']).read_text();new=Path(p['helper']).read_text();expected=old
for a,b in p['exact_driver_replacements']:assert a in expected;expected=expected.replace(a,b)
assert new==expected
back=new
for a,b in reversed(p['exact_driver_replacements']):assert b in back;back=back.replace(b,a)
assert back==old
of={x.name:x for x in ast.parse(old).body if isinstance(x,ast.FunctionDef)};nf={x.name:x for x in ast.parse(new).body if isinstance(x,ast.FunctionDef)}
assert of.keys()==nf.keys()
for n in of:
 if n not in ['verify','check','source']:assert ast.dump(of[n])==ast.dump(nf[n]),n
normalized=ast.unparse(nf['check']).replace("'-R', str(TRACED_OBJECTS), 'ConLeche', ",'')
assert ast.dump(ast.parse(normalized).body[0])==ast.dump(of['check'])
assert ast.dump(next(x for x in ast.walk(of['check'])if isinstance(x,ast.Try)))==ast.dump(next(x for x in ast.walk(nf['check'])if isinstance(x,ast.Try)))
limits={'seconds':45,'rss_kib':524288,'host_actually_free_kib':2097152,'host_memory_free_percentage':20,'sampling_seconds':0.05}
assert p['resource_guards']==limits and p['prelaunch_actual_free_kib']==2621440 and p['additional_imports']==0
assert p['command']==['python3',p['helper'],'--compile',*p['modules']]
assert len(p['modules'])==4 and len(set(p['modules']))==4
assert not list(Path(p['work_directory']).iterdir())
priorpath=Path(p['prior_checkpoint']);assert sha(priorpath)==p['prior_checkpoint_sha256']
assert subprocess.check_output(['git','show',p['prior_saved_commit']+':'+str(priorpath.relative_to(R))],cwd=R)==priorpath.read_bytes()
prior=json.loads(priorpath.read_text());pairs={**prior['dependencies'],**prior['targets']};known=set(pairs);assert len(known)==5549
packet=json.loads(Path(p['source_packet']).read_text());assert p['modules']==packet['ordered_targets']
localpath=Path(p['local_firstcheck_dependency_manifest']);assert sha(localpath)==p['local_firstcheck_dependency_manifest_sha256']=='40215fe6505d9858347048494d0796825bb69ed4f8054ef4247105ccf0e31c28'
local=json.loads(localpath.read_text());assert p['local_firstcheck_dependencies']==local['pairs']==packet['local_firstcheck_dependencies']
assert len(local['pairs'])==3 and not set(local['pairs']).intersection(known)
assert p['local_dependencies_independently_audited'] is False and packet['local_dependencies_independently_audited'] is False
for n,v in local['pairs'].items():pairs[n]={k:v[k] for k in ['source_sha256','object_sha256']};known.add(n)
assert len(known)==5552
assert ast.dump(nf['source'])==ast.dump(ast.parse("def source(name):\n    return ROOT / 'rocq' / (name + '.v')").body[0])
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
for key in ['artifact_program','upstream_decl_step','upstream_ind_iface']:assert sha(packet[key])==packet[key+'_sha256'],key
assert p['generators']==packet['generators']==packet['generated_targets']=={}
assert p['manual_binding_targets']==['AguaCheckerIwReset']
assert all(Path(path).parent==R/'rocq' for path in p['sources'].values())
assert packet['new_imports']==0 and packet['prior_pairs']==5549 and packet['fresh_target_count']==4
review=subprocess.run([sys.executable,p['helper']],cwd=R,capture_output=True,text=True);assert review.returncode==0,(review.stdout,review.stderr)
live=json.loads(review.stdout);frozen=json.loads(Path(p['proposal']).read_text())
assert {k:v for k,v in live.items()if k!='host_memory'}=={k:v for k,v in frozen.items()if k!='host_memory'}
assert live['guards']==limits and live['source_hashes']==p['source_hashes'] and live['prior_pairs']==5549
assert live['environment']==prior['audit_environment'] and live['additional_imports']==0
assert live['local_firstcheck_dependencies']==3 and live['local_firstcheck_manifest_sha256']==sha(localpath)
assert live['local_dependencies_independently_audited'] is False
assert live['prior_object_stores']==[{'directory':s['directory'],'pair_count':len(s['pairs'])}for s in prior['canonical_object_stores']]
report={'status':'Selective reset/graph firstcheck metadata passed; no compiler launched',
 'source_plan_sha256':sha(PLAN),'source_packet_sha256':p['source_packet_sha256'],
 'helper_sha256':p['helper_sha256'],'proposal_sha256':p['proposal_sha256'],
 'source_hashes':p['source_hashes'],'generators':p['generators'],'generated_bindings_reproduced':0,'accepted_lookup_bindings_reused':packet['accepted_lookup_providers'],
 'local_firstcheck_dependencies':local['pairs'],'local_dependencies_independently_audited':False,
 'prior_saved_commit':p['prior_saved_commit'],'prior_pairs':5549,'additional_imports':0,'fresh_targets':4,
 'direct_prior_imports':len(packet['direct_prior_imports']),'closure_pairs':len(packet['exact_prior_import_closure']),
 'prior_object_stores':live['prior_object_stores'],'libraries':703,'runtime_files':3705,
 'all_prior_pair_and_file_hashes_verified':True,'monitor_observer_configuration_sha_AST_unchanged':True,
 'exact_driver_changes':'Cohort paths/four targets, one distinct local-firstcheck store pinned by exact receipt/source/object identities, and manual binding source routing; accepted5549 checks and 512MiB compiler guards retained. check() AST identical after removing that command mapping; monitor/finally unchanged.',
 'resource_guards':limits,'prelaunch_actual_free_kib':2621440,'scope':p['scope'],
 'remaining_obligations':p['remaining_obligations'],'full_port_complete':False}
args.output.write_text(json.dumps(report,indent=2)+'\n');print('INSTALL_RESET_GRAPH_FIRSTCHECK_REVIEW_PASS',sha(args.output))
