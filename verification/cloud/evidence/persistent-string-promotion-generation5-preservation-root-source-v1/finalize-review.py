"""Root finite source/input review. Does not execute preservation or scan processes."""
import ast, datetime, hashlib, json, stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'
H=E/'persistent-string-promotion-generation5-preservation-source-v1'
checked={}; sizes={}
def read(p,h=None):
 p=Path(p); assert p.is_absolute() and p.resolve(strict=True)==p, str(p)
 s=p.lstat(); assert stat.S_ISREG(s.st_mode) and s.st_nlink==1,str(p)
 b=p.read_bytes(); after=p.lstat(); fields=('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'); assert all(getattr(s,k)==getattr(after,k) for k in fields),str(p)
 d=hashlib.sha256(b).hexdigest(); assert h is None or d==h,(str(p),d,h)
 checked[str(p)]=d; sizes[str(p)]=len(b); return b
def doc(p,h=None): return json.loads(read(p,h))
manifest=doc(H/'manifest.json','4ae66637cfb1e68784694d0a39bca7ea50eda0f9a78d107d4c8d00c9778b397e')
for p,h in manifest['checked_files'].items(): read(p,h)
assert len(manifest['checked_files'])==38
doc(H/'freeze.json','5fb789f044db77a968ffc32ba8b30c8f6e4bc1839a199977140711e8732fe9a2')
doc(C/'persistent-string-promotion-generation5-preservation-source-candidate-v1.json','f87ef53c937356184ff2bf834ba27229dd14df3aa27d6473e74533943d52cc01')
old=read(E/'persistent-string-promotion-generation4-preservation-source-v2/worker.py','08c99863cd63ea8039f6e55cb6ae6a8022cbf4ac1996804869d6872de5037d89').decode()
new=read(H/'worker.py','19e8e4ae57b7e973a2f38f4409fcae19938413f793669d0a50cb1d0a79df736a').decode()
ot,nt=ast.parse(old),ast.parse(new)
of={n.name:ast.get_source_segment(old,n) for n in ot.body if isinstance(n,ast.FunctionDef)}
nf={n.name:ast.get_source_segment(new,n) for n in nt.body if isinstance(n,ast.FunctionDef)}
assert set(of)==set(nf) and len(of)==16
assert all(of[k]==nf[k] for k in of if k!='main')
conservation=doc(H/'conservation.json'); expected=of['main']
for a,b in conservation['main_literal_or_terminal_predicate_changes'].items():
 assert expected.count(a)==1,(a,expected.count(a)); expected=expected.replace(a,b)
assert expected==nf['main'],'exact reviewed main delta'
def pins(t):
 n=next(n for n in t.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='PINS')
 return ast.literal_eval(n.value.generators[0].iter.func.value)
wp=pins(nt); assert len(wp)==2480
recipe=doc(H/'launch-recipe.json','1b66732ff31c54b89db0771fa6dd4aea6ba9d9ea76633c77e2579aa5cc0769ee')
rp=recipe['exact_input_sha256']; assert len(rp)==2482
assert rp==wp|{recipe['worker']['path']:recipe['worker']['sha256'],recipe['loader']['path']:recipe['loader']['sha256']}
for p,h in rp.items():read(p,h)
history=doc(recipe['history']['path'],recipe['history']['sha256'])
assert len(history['leaders'])==466 and len(history['required_absent_pids'])==38
assert history['new_controls']==[105111,105113,105114,105115,105205]
assert history['required_absent_pids']==sorted(set(history['prior_controls'])|set(history['new_controls']))
build=Path('/workspace/.proof-native/linux-persistent-string-promotion-v5')
result=doc(build/'partial-extension-result.json'); assert len(result['commands'])==115 and result['status']=='not_passed'
leaders=[]; inp={}; evidence={}
for item in result['commands']:
 receipt=doc(item['receipt'],item['receipt_sha256']); leaders.append(receipt['leader'])
 assert rp[item['receipt']]==item['receipt_sha256']
 for p,h in receipt['inputs'].items():
  assert rp[p]==h and (p not in inp or inp[p]==h); inp[p]=h
 for n,h in receipt['evidence_files'].items():
  p=str(Path(item['receipt']).parent/n); assert rp[p]==h; evidence[p]=h
assert len(inp)==951 and len(evidence)==574 and leaders==history['new_leaders']
assert history['leaders']==history['prior_leaders']+leaders
assert receipt['status']=='resource_stopped' and receipt['exit_code']==-15
assert receipt['elapsed_seconds']==300.10398433799855
assert receipt['stop_action']==[{'pid':105627,'signal':15,'start_ticks':3927349}]
markers=[doc(p) for p in (build/'compiled').glob('*.json')]
assert len(markers)==689 and sum(x['kind']=='compiled' for x in markers)==112 and sum(x['kind']=='reused_partial_certificate' for x in markers)==577
assert recipe['policy']=={'lock':'/workspace/.proof-linux/proof.lock','reserve_bytes':7*2**30,'rss_cap_bytes':2*2**30,'sampling_seconds':0.1,'timeout_seconds':600}
launcher=E/'persistent-string-promotion-generation5-preservation-root-source-v1/launch.py'
read(launcher,'aca32de3871608c89ec2b37d5e4040ac984abd77962f9cf27d98d315de99aacf')
doc(launcher.parent/'command-template.json','543c9a437030a82c007e54e06e988daabde2d621a59e7d9ebd0507cf6a09e8c8')
peerpath=C/'persistent-string-promotion-generation5-preservation-independent-source-review-v1.json'
peer=doc(peerpath,'d532badfee131b3280bd8dbdd79f2932f439c3c0ac375bb3b35bac9761e0b5ee')
assert peer['source_review_passed'] is True and peer['blocking_findings']==[] and peer['independent_checks']==111
for p,h in peer['checked_files'].items():read(p,h)
for child in peer['child_reviews']:
 for k in ('manifest','freeze','review'):read(child[k]['path'],child[k]['sha256'])
read(E/'persistent-string-promotion-generation5-preservation-peer-freeze-collection-v1.json','a9bfb676506f92df612cd34c88e94c11f76bb61351e0166cb68addf2807d9111')
read(Path(__file__))
p=C/'persistent-string-promotion-generation5-preservation-root-source-review-v1.json'
d={'schema':'persistent_string_promotion_generation5_preservation_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':checked,'independent_review':{'path':str(peerpath),'sha256':checked[str(peerpath)]},'worker':recipe['worker'],'launcher':{'path':str(launcher),'sha256':checked[str(launcher)]},'source_review_passed':True,'actual_preservation_authorized_after_fresh_serial_admission':True,'required_historical_groups':466,'required_controls':38,'policy':recipe['policy'],'source_delta':'All15 worker helpers unchanged, exact reviewed main generation/timeout predicates and closed2482 runner input union. Full archive creation/member readback/gzip/tar ending/reinventory logic preserved. Root launcher reviewed with independent27 checks.','root_declared_runner_input_count_hashed':2482,'root_declared_runner_input_bytes_hashed':sum(sizes[p] for p in rp),'root_scope':'Source plus all2482 declared runtime inputs physically read and hashed. No worker/main, archive, process scan, proof or kernel executed. No independently decoded archive exists yet.','fresh_absence_observed':False,'actual_archive_created':False,'whole_generation_preservation_accepted':False,'compiler_launch_authorized':False,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
with p.open('x') as f:json.dump(d,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'root_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_files':len(checked),'declared_runner_inputs':2482,'declared_runner_input_bytes':d['root_declared_runner_input_bytes_hashed'],'archive_authorized_after_fresh_serial_admission':True,'proof_acceptance':False,'full_port_complete':False}))
