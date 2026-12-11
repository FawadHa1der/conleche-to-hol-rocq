"""Root source, history and physical declared-input review; no worker or process scan."""
import ast,datetime,hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-generation7-preservation-source-v1'
checked={};sizes={}
def read(p,h=None):
 p=Path(p);assert p.is_absolute() and p.resolve(strict=True)==p
 for a in p.parents:assert stat.S_ISDIR(a.lstat().st_mode) and a.resolve(strict=True)==a
 s=p.lstat();assert stat.S_ISREG(s.st_mode) and s.st_nlink==1 and s.st_size<=64*2**20
 b=p.read_bytes();t=p.lstat();assert all(getattr(s,k)==getattr(t,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 d=hashlib.sha256(b).hexdigest();assert h is None or h==d,(str(p),d,h);checked[str(p)]=d;sizes[str(p)]=len(b);return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(d):return doc(d['path'],d['sha256'])
def functions(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
def assign(n):return n.targets[0].id if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)else None
manifest=doc(H/'manifest.json','d6d402021cf19e23cd2febf39391692d52063740a60091f60fcb9ebb92a56896')
assert manifest['file_count']==len(manifest['checked_source_and_retained_metadata'])==208 and manifest['source_checks_passed']==60
for p,h in manifest['checked_source_and_retained_metadata'].items():read(p,h)
doc(H/'freeze.json','13813bd429e91423d7a7d8699793939c704401d9672280e77d3309398a273e32')
old=read(E/'persistent-string-promotion-generation6-preservation-source-v1/worker.py','c084bc4c351a5d40c9636f7d4819e43b936b464b4877ae0b4e8420fe01de9b28').decode()
new=read(H/'worker.py','edaedfd4218799ced487473592ff69edce6a8aa361cf7da2288981d68b8eb0ee').decode()
of,nf=functions(old),functions(new);assert set(of)==set(nf)and len(of)==16 and all(of[k]==nf[k]for k in of if k!='main')
delta=doc(H/'conservation.json');expected=of['main']
for a,b in delta['main_literal_changes'].items():assert expected.count(a)==1;expected=expected.replace(a,b)
assert expected==nf['main']
changed={'BUILD','COLLECTION','DEST','FAILED','HISTORY','OUTER','PINS','SOURCE','TEMPLATE'}
rest=lambda s:[ast.dump(n,include_attributes=False)for n in ast.parse(s).body if assign(n)not in changed and not(isinstance(n,ast.FunctionDef)and n.name=='main')]
assert rest(old)==rest(new) and set(delta['changed_assignments'])==changed
# Independently require the entire actual archive/readback/reinventory block unchanged.
block=lambda s:s[s.index('    before = inventory(controls)'):s.index("    report = {")]
oldblock=block(of['main']).replace('==12411','==12441').replace('==718','==721').replace('==99063667','==97433822')
assert oldblock==block(nf['main'])
n=next(n for n in ast.parse(new).body if assign(n)=='PINS');wp=ast.literal_eval(n.value.generators[0].iter.func.value);assert len(wp)==3154
recipe=doc(H/'launch-recipe.json','bf55e265b5bdcd5f4c46de8ae8860bf085ef0b9039ba12c6484b40f02bc17793');rp=recipe['exact_input_sha256'];assert len(rp)==3156
assert rp==wp|{recipe['worker']['path']:recipe['worker']['sha256'],recipe['loader']['path']:recipe['loader']['sha256']}
for p,h in rp.items():read(p,h)
history=ref(recipe['history']);assert recipe['history']['sha256']=='56566dd43f85e499d9bb44e37ea2f07f806629eff70ae96fed65fe7a0241b0cd'
assert (len(history['leaders']),len(history['required_absent_pids']),len(history['jobs']))==(703,64,12)
prior=ref(history['prior_history']);assert history['prior_history']['sha256']=='a7e86a942bd95309e02c330f6e582288865d738ddcb340b30abd840887b01dab'
ref(history['prior_gate']);preflight=ref(history['prior_preflight']);gate=preflight['root_scheduling_gate']
assert history['prior_leaders']==gate['leaders'] and history['prior_controls']==prior['all_known_control_pids']==gate['required_absent_pids'] and history['jobs'][:11]==prior['jobs']
assert history['jobs'][3]['session_id']is None and history['jobs'][-1]['session_id']==48634 and history['jobs'][-1]['preservation']is None
assert [j['session_id']for j in history['jobs']]==[72360,87689,35992,None,46479,73700,64642,70628,20696,42707,46293,48634]
assert history['new_controls']==[166343,166345,166346,166347,166363]
assert history['required_absent_pids']==sorted(set(history['prior_controls'])|set(history['new_controls']))
obs={r['pid']:r for r in preflight['prior_group_scan']['observations']};chain=[];pid=166347
while pid:chain.append(obs[pid]);pid=obs[pid]['ppid']
assert chain==history['recorded_launcher_ancestry']and [r['pid']for r in chain]==[166347,166346,166345,166343,599]and chain[-1]['start_ticks']==1908
assert history['observed_per_attempt_control_rows']==chain[:-1] and history['excluded_persistent_executor']['recorded_row']==chain[-1]
for row in chain:
 raw=row['raw_stat'];tail=raw[raw.rindex(')')+2:].split();assert int(raw.split('(',1)[0])==row['pid']and tail[0]==row['state']and int(tail[1])==row['ppid']and int(tail[2])==row['pgrp']and int(tail[19])==row['start_ticks']
B=Path('/workspace/.proof-native/linux-persistent-string-promotion-v7');result=doc(B/'partial-extension-result.json');assert result['status']=='not_passed'and len(result['commands'])==118
leaders=[];inputs={};evidence={};statuses=[]
for command in result['commands']:
 receipt=doc(command['receipt'],command['receipt_sha256']);leaders.append(receipt['leader']);statuses.append(receipt['status']);assert receipt['leader']['ppid']==166363 and rp[command['receipt']]==command['receipt_sha256']
 for p,h in receipt['inputs'].items():assert rp[p]==h and(p not in inputs or inputs[p]==h);inputs[p]=h
 for name,h in receipt['evidence_files'].items():p=str(Path(command['receipt']).parent/name);assert rp[p]==h;evidence[p]=h
assert len(inputs)==956 and len(evidence)==589 and leaders==history['new_leaders']and history['leaders']==history['prior_leaders']+leaders
assert history['command_receipts']==[{'path':r['receipt'],'sha256':r['receipt_sha256']}for r in result['commands']]
assert statuses.count('command_passed_not_proof_accepted')==117 and statuses[-1]=='command_failed'
assert receipt['status']=='command_failed'and receipt['exit_code']==1 and receipt['elapsed_seconds']==0.6428923299972666
assert receipt['failure']=='RuntimeError: nonzero command exit'and 'stop_action'not in receipt
assert command['label']=='compile_AguaLArenaNameStringPromotionPreparation'and history['failed_receipt_stop_action_key_absent']is True
assert hashlib.sha256(read(Path(command['receipt']).parent/'command.log')).hexdigest()=='80f0e8e653fe5fd4125b8e30ad168991090eb2a559b751404f1511223125c980'
markers=[doc(p)for p in(B/'compiled').glob('*.json')];assert len(markers)==692 and sum(x['kind']=='compiled'for x in markers)==115 and sum(x['kind']=='reused_partial_certificate'for x in markers)==577
failedsha='a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e'
read(B/'AguaLArenaNameStringPromotionPreparation.v',failedsha);read(R/'rocq/AguaLArenaNameStringPromotionPreparation.v',failedsha)
assert not(B/'AguaLArenaNameStringPromotionPreparation.vo').exists()
policy={'lock':'/workspace/.proof-linux/proof.lock','reserve_bytes':7*2**30,'rss_cap_bytes':2*2**30,'sampling_seconds':0.1,'timeout_seconds':600};assert recipe['policy']==policy
assert recipe['future_root_admission']['all_required_control_pids']==history['required_absent_pids']
assert recipe['future_root_admission']['minimum_effective_headroom_bytes']==9*2**30 and recipe['future_root_admission']['minimum_disk_free_bytes']==2*2**30
oldlaunch=read(E/'persistent-string-promotion-generation6-preservation-root-source-v1/launch.py','9c7dc30503b2294c900311c09adae3b6e265e5482366f98ef24536bdea11849d').decode()
launcher=E/'persistent-string-promotion-generation7-preservation-root-source-v1/launch.py';newlaunch=read(launcher,'1c0d8fe03c40f8f211b014b4ea0074ac0fbe4f9ac7224d00d0adc83c973be70d').decode()
expected=oldlaunch.replace('generation6','generation7').replace('persistent-string-promotion-failure-v6','persistent-string-promotion-failure-v7').replace("len(history['leaders'])==582 and len(history['required_absent_pids'])==47","len(history['leaders'])==703 and len(history['required_absent_pids'])==64").replace('complete582/47 history','complete703/64 history');assert newlaunch==expected
lf,lg=functions(oldlaunch),functions(newlaunch);assert len(lf)==8 and set(lf)==set(lg)and all(lf[k]==lg[k]for k in lf if k!='main')
template=doc(launcher.parent/'command-template.json','85c69ab92a684198eb4508bad9fae1d8c700ccd21b60568b7f4373f1f676abb9')
assert len(sys.argv)==3
peerpath=Path(sys.argv[1]);assert peerpath==C/'persistent-string-promotion-generation7-preservation-independent-source-review-v1.json'
peer=doc(peerpath,sys.argv[2]);assert peer['source_review_passed']is True and peer['blocking_findings']==[]
for p,h in peer['checked_files'].items():read(p,h)
read(Path(__file__).resolve())
out=C/'persistent-string-promotion-generation7-preservation-root-source-review-v1.json'
record={'schema':'persistent_string_promotion_generation7_preservation_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'actual_preservation_authorized_after_fresh_serial_admission':True,'independent_review':{'path':str(peerpath),'sha256':sys.argv[2]},'worker':recipe['worker'],'launcher':{'path':str(launcher),'sha256':checked[str(launcher)]},'policy':policy,'checked_files':checked,'required_historical_groups':703,'required_controls':64,'root_declared_runner_input_count_hashed':len(rp),'root_declared_runner_input_bytes_hashed':sum(sizes[p]for p in rp),'root_scope':'Source and all3156 declared runtime inputs physically read and hashed. Recorded task ancestry terminates at shared service599; exclude only this persistent service. Full prior11 jobs unchanged including null session. All118 receipt leaders and parents independently derived; no producer ancestry invented. No fresh process scan, archive, compiler or kernel executed. Failed48634 preservation remains unresolved until actual archive review.','source_delta':'All15 worker helpers and7 launcher helpers unchanged; fixed generation paths, failure literals and census only; complete archive/readback/CRC/padding/reinventory block conserved. Syntax failure has no stop_action key; no signal inferred.','whole_generation_preservation_accepted':False,'actual_archive_created':False,'fresh_absence_observed':False,'compiler_launch_authorized':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
with out.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_review':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'checked_files':len(checked),'declared_runner_inputs':len(rp),'declared_runner_input_bytes':record['root_declared_runner_input_bytes_hashed'],'actual_archive_authorized_after_fresh_serial_admission':True,'proof_acceptance':False,'full_port_complete':False}))
