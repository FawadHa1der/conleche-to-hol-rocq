"""Source clearance of the minimal PINS repair; no archive or live scan."""
import ast,datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-generation4-preservation-source-v2';checked={}
def read(p,h=None):
 p=Path(p);b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or h==d,(str(p),d,h);checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
m=doc(H/'manifest.json','93ec0380a9648567d8d7da56ac39e59ccbc1b78b207f658b1b2b1114b8d07626')
for p,h in m['checked_files'].items():read(p,h)
doc(H/'freeze.json','737fca96cfa735eb5dadc009ccd3ad8fffb5bf7605d2f3009a228073f64f454f')
doc(C/'persistent-string-promotion-generation4-preservation-source-candidate-v2.json','3d1d06cdc8a1db904745817636f61dc5a786b09756a81529b5420f16f4e07711')
doc(E/'persistent-string-promotion-generation4-preservation-source-freeze-collection-v2.json','b15fb0b72b6582c8b72b556a851f6223e4a94ceeab421441a78c1abc11465eb6')
old=ast.parse(read(E/'persistent-string-promotion-generation4-preservation-source-v1/worker.py','29b8c64d8e1484392c6e322278664f100aeac55b60a05087ea9684a6b342d180'));new=ast.parse(read(H/'worker.py','08c99863cd63ea8039f6e55cb6ae6a8022cbf4ac1996804869d6872de5037d89'))
def pin_node(t):return next(n for n in t.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='PINS')
op,np=pin_node(old),pin_node(new);a=ast.literal_eval(op.value.generators[0].iter.func.value);b=ast.literal_eval(np.value.generators[0].iter.func.value)
assert len(a)==266 and len(b)==1043 and all(b.get(p)==h for p,h in a.items())
assert b[str(R/'rocq/AguaLArenaPoolCopy0Loop.v')]=='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'
old.body.remove(op);new.body.remove(np);assert ast.dump(old)==ast.dump(new),'only PINS may change'
doc(C/'persistent-string-promotion-generation4-preservation-attempt01-root-failure-v1.json','1d8a6f85ac59f4156016309cbe2c7aec9c4cc6f5459d4a9bfafc1b544fb6b0c5')
receipt=doc(E/'persistent-string-promotion-generation4-preservation-actual-v1/failed-attempt/receipt.json','7913e021c483272f29a7fd9a73386cf668c54eb3c5105319853a95a861ddebd9');assert len(receipt['inputs'])==1028 and all(b.get(p)==h for p,h in receipt['inputs'].items())
history=doc(H/'admission-history.json','4a30702f95dda1e7647a9d2942d6c76e0929981df0e1922b33ca0ba94494409a');prior=doc(E/'persistent-string-promotion-generation4-preservation-source-v1/history.json','da6e07d00c6f1b8f022d90d716c8e216bfa374f8fe73e1db2ea53608a3ce9e9f');canon=lambda x:json.dumps(x,sort_keys=True)
assert {canon(x)for x in history['leaders']}=={canon(x)for x in prior['leaders']}|{canon(receipt['leader'])}
assert history['required_absent_pids']==sorted(set(prior['required_absent_pids'])|{87171,87173,87174,87175})and len(history['leaders'])==350 and history['failed_archive_tool_session']is None
recipe=doc(H/'launch-recipe.json','6f94128892e8c996e822b0db07c5895427545efd2a01e480d36ce9f78c28e4dd');assert len(recipe['exact_input_sha256'])==1045 and all(recipe['exact_input_sha256'].get(p)==h for p,h in b.items())
assert recipe['policy']=={'lock':'/workspace/.proof-linux/proof.lock','reserve_bytes':7*2**30,'rss_cap_bytes':2*2**30,'sampling_seconds':0.1,'timeout_seconds':600}
launcher=E/'persistent-string-promotion-generation4-preservation-root-source-v3/launch.py';read(launcher,'ba2918b90e62f005d1d308470dfb178a32b76b49c274ac04c195fbfec6635939')
for v,h in [('v2','aaa1d46e24a8b9ee112bf2a58edc91d1b83d407136d3b04e31cf2466dd380eab'),('v3','339b2864c00660091f5ec522157b3339ff09a50ee1df1d564a04d5629d371b38')]:doc(E/('persistent-string-promotion-generation4-preservation-root-source-'+v)/'command-template.json',h)
assert len(sys.argv)==3;peerpath=Path(sys.argv[1]);assert peerpath.is_relative_to(C);peer=doc(peerpath,sys.argv[2]);assert peer['source_review_passed']is True and peer.get('blocking_findings',[])==[] and peer['proof_acceptance']is False and peer['full_port_complete']is False
for p,h in peer['checked_files'].items():read(p,h)
for k in ('manifest','freeze'):
 if k in peer:read(peer[k]['path'],peer[k]['sha256'])
read(E/'persistent-string-promotion-generation4-preservation-independent-source-freeze-collection-v2.json','b60df859276d3c8465ad1ccee91b827c062915fbb81f21d45aae52ec364511e9')
read(Path(__file__))
p=C/'persistent-string-promotion-generation4-preservation-root-source-review-v2.json'
d={'schema':'persistent_string_promotion_generation4_preservation_root_source_review_v2','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':checked,'independent_review':{'path':str(peerpath),'sha256':sys.argv[2]},'worker':recipe['worker'],'launcher':{'path':str(launcher),'sha256':checked[str(launcher)]},'source_review_passed':True,'actual_preservation_authorized_after_fresh_serial_admission':True,'required_historical_groups':350,'required_controls':29,'policy':recipe['policy'],'source_delta':'Only worker PINS changed: canonical5bad source, complete failed-archive1028input closure and failure controls. All functions and original failed-proof349/25 HISTORY remain unchanged. Runtime350/29 includes real failed-archive identities, with synchronous session kept null.','scope':'Complete failed-generation preservation and full readback only; failed build remains unusable as accepted proof origin.','fresh_absence_observed':False,'actual_archive_created':False,'whole_generation_preservation_accepted':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with p.open('x')as f:json.dump(d,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'root_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_files':len(checked),'archive_authorized_after_fresh_serial_admission':True,'proof_acceptance':False,'full_port_complete':False}))
