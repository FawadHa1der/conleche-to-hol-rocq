"""Root source and declared-input review; never executes worker or scans processes."""
import ast,datetime,hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-generation6-preservation-source-v1'
checked={};sizes={}
def read(p,h=None):
 p=Path(p);assert p.is_absolute() and p.resolve(strict=True)==p
 s=p.lstat();assert stat.S_ISREG(s.st_mode) and s.st_nlink==1 and s.st_size<=64*2**20
 b=p.read_bytes();t=p.lstat();assert all(getattr(s,k)==getattr(t,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 d=hashlib.sha256(b).hexdigest();assert h is None or h==d,(str(p),d,h);checked[str(p)]=d;sizes[str(p)]=len(b);return b
def doc(p,h=None):return json.loads(read(p,h))
def functions(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
manifest=doc(H/'manifest.json','1275ee81b9f1ae07d49f2b2c1f0dcbbb93ffd5c0b72642cedf43d4bcc682f46a')
assert manifest['file_count']==len(manifest['checked_source_and_retained_metadata'])==163 and manifest['source_checks_passed']==58
for p,h in manifest['checked_source_and_retained_metadata'].items():read(p,h)
doc(H/'freeze.json','4225c2a46bc7c677c436b73477d76bccc8d5fd97c737136be5bedc72d621e5d5')
old=read(E/'persistent-string-promotion-generation5-preservation-source-v1/worker.py','19e8e4ae57b7e973a2f38f4409fcae19938413f793669d0a50cb1d0a79df736a').decode()
new=read(H/'worker.py','c084bc4c351a5d40c9636f7d4819e43b936b464b4877ae0b4e8420fe01de9b28').decode()
of,nf=functions(old),functions(new);assert set(of)==set(nf)and len(of)==16 and all(of[k]==nf[k]for k in of if k!='main')
delta=doc(H/'conservation.json');expected=of['main'];assert len(delta['main_literal_changes'])==11
for a,b in delta['main_literal_changes'].items():assert expected.count(a)==1;expected=expected.replace(a,b)
assert expected==nf['main']
def assign(n):return n.targets[0].id if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)else None
changed={'BUILD','COLLECTION','DEST','FAILED','HISTORY','OUTER','PINS','TEMPLATE'}
rest=lambda s:[ast.dump(n,include_attributes=False)for n in ast.parse(s).body if assign(n)not in changed and not(isinstance(n,ast.FunctionDef)and n.name=='main')]
assert rest(old)==rest(new) and set(delta['changed_assignments'])==changed
n=next(n for n in ast.parse(new).body if assign(n)=='PINS');wp=ast.literal_eval(n.value.generators[0].iter.func.value);assert len(wp)==3112
recipe=doc(H/'launch-recipe.json','19da67073ad42495ca5d6ffd0618a20ce43ff9a0828510d0e8cf559e3814893c');rp=recipe['exact_input_sha256'];assert len(rp)==3114
assert rp==wp|{recipe['worker']['path']:recipe['worker']['sha256'],recipe['loader']['path']:recipe['loader']['sha256']}
for p,h in rp.items():read(p,h)
history=doc(recipe['history']['path'],'73f6559974fd324808a39b9f75dd4e75b4dfb28eb815b9b6eab8c33eed70831a');assert recipe['history']['sha256']==checked[recipe['history']['path']]
assert (len(history['leaders']),len(history['required_absent_pids']),len(history['jobs']))==(582,47,8)
prior=doc(E/'persistent-string-promotion-boundary-bindings-v6/post-disposition-history.json','f4ff46595461716b672b384ed4ebd099d2f0425e1ada183411a64e0c637f477f')
doc(history['prior_gate']['path'],history['prior_gate']['sha256'])
gate=doc(history['prior_preflight']['path'],history['prior_preflight']['sha256'])['root_scheduling_gate']
assert history['prior_leaders']==gate['leaders'] and history['prior_controls']==prior['all_known_control_pids']==gate['required_absent_pids'] and history['jobs'][:7]==prior['jobs']
assert history['jobs'][3]['session_id']is None and history['jobs'][-1]['session_id']==70628 and history['jobs'][-1]['preservation']is None
assert history['new_controls']==[132226,132228,132229,132230,132233]
assert history['required_absent_pids']==sorted(set(history['prior_controls'])|set(history['new_controls']))
preflight=doc(E/'persistent-string-promotion-actual-launch-v6/preflight.json');obs={r['pid']:r for r in preflight['prior_group_scan']['observations']}
chain=[];pid=132230
while pid:chain.append(obs[pid]);pid=obs[pid]['ppid']
assert chain==history['recorded_launcher_ancestry']and [r['pid']for r in chain]==[132230,132229,132228,132226,599]and chain[-1]['start_ticks']==1908
B=Path('/workspace/.proof-native/linux-persistent-string-promotion-v6');result=doc(B/'partial-extension-result.json');assert result['status']=='not_passed'and len(result['commands'])==115
leaders=[];inputs={};evidence={}
for command in result['commands']:
 receipt=doc(command['receipt'],command['receipt_sha256']);leaders.append(receipt['leader']);assert receipt['leader']['ppid']==132233 and rp[command['receipt']]==command['receipt_sha256']
 for p,h in receipt['inputs'].items():assert rp[p]==h and(p not in inputs or inputs[p]==h);inputs[p]=h
 for n,h in receipt['evidence_files'].items():p=str(Path(command['receipt']).parent/n);assert rp[p]==h;evidence[p]=h
assert len(inputs)==951 and len(evidence)==574 and leaders==history['new_leaders']and history['leaders']==history['prior_leaders']+leaders
assert receipt['status']=='resource_stopped'and receipt['exit_code']==-15 and receipt['elapsed_seconds']==300.14434465199884
assert receipt['stop_action']==[{'pid':132797,'signal':15,'start_ticks':4915789}]
markers=[doc(p)for p in(B/'compiled').glob('*.json')];assert len(markers)==689 and sum(x['kind']=='compiled'for x in markers)==112 and sum(x['kind']=='reused_partial_certificate'for x in markers)==577
policy={'lock':'/workspace/.proof-linux/proof.lock','reserve_bytes':7*2**30,'rss_cap_bytes':2*2**30,'sampling_seconds':0.1,'timeout_seconds':600};assert recipe['policy']==policy
oldlaunch=read(E/'persistent-string-promotion-generation5-preservation-root-source-v1/launch.py','aca32de3871608c89ec2b37d5e4040ac984abd77962f9cf27d98d315de99aacf').decode()
launcher=E/'persistent-string-promotion-generation6-preservation-root-source-v1/launch.py';newlaunch=read(launcher,'9c7dc30503b2294c900311c09adae3b6e265e5482366f98ef24536bdea11849d').decode()
expected=oldlaunch.replace('generation5','generation6').replace('persistent-string-promotion-failure-v5','persistent-string-promotion-failure-v6').replace("len(history['leaders'])==466 and len(history['required_absent_pids'])==38","len(history['leaders'])==582 and len(history['required_absent_pids'])==47").replace('complete466/38 history','complete582/47 history');assert newlaunch==expected
template=doc(launcher.parent/'command-template.json','622cc4058f5355dd5b8b78c948b1cc53b4c0366ec7fb554c48aa49f9b0e71edf')
assert len(sys.argv)==3
peerpath=Path(sys.argv[1]);assert peerpath==C/'persistent-string-promotion-generation6-preservation-independent-source-review-v1.json'
peer=doc(peerpath,sys.argv[2]);assert peer['source_review_passed']is True and peer['blocking_findings']==[]
for p,h in peer['checked_files'].items():read(p,h)
read(Path(__file__).resolve())
out=C/'persistent-string-promotion-generation6-preservation-root-source-review-v1.json'
record={'schema':'persistent_string_promotion_generation6_preservation_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'actual_preservation_authorized_after_fresh_serial_admission':True,'independent_review':{'path':str(peerpath),'sha256':sys.argv[2]},'worker':recipe['worker'],'launcher':{'path':str(launcher),'sha256':checked[str(launcher)]},'policy':policy,'checked_files':checked,'required_historical_groups':582,'required_controls':47,'root_declared_runner_input_count_hashed':len(rp),'root_declared_runner_input_bytes_hashed':sum(sizes[p]for p in rp),'root_scope':'Source and all3114 declared runtime inputs physically read and hashed; exact recorded task control cutoff at persistent service599 accepted only for archive admission. No new process scan, archive, proof or kernel executed. Full old7 jobs retained, null session preserved; failed70628 preservation remains unresolved until actual archive review.','source_delta':'All15 worker helpers and7 launcher helpers unchanged;11 fixed main literals and8 assignments only; archive/readback/CRC/padding/reinventory and resource policy unchanged.','whole_generation_preservation_accepted':False,'actual_archive_created':False,'fresh_absence_observed':False,'compiler_launch_authorized':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
with out.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_review':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'checked_files':len(checked),'declared_runner_inputs':len(rp),'declared_runner_input_bytes':record['root_declared_runner_input_bytes_hashed'],'actual_archive_authorized_after_fresh_serial_admission':True,'proof_acceptance':False,'full_port_complete':False}))
