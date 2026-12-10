"""Authenticate source reviews and issue root archive-only source clearance."""
import ast,datetime,hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-generation4-preservation-source-v1';checked={}
def read(p,h=None):
 p=Path(p);s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<64*2**20
 b=p.read_bytes();digest=hashlib.sha256(b).hexdigest();assert h is None or digest==h,(str(p),digest,h);checked[str(p)]=digest;return b
def doc(p,h=None):return json.loads(read(p,h))
manifest=doc(H/'manifest.json','eaa58345cadcf561d4f2d427ade20dc57845e205fbd7def482dfbb605ee6a27b')
for p,h in manifest['checked_files'].items():read(p,h)
freeze=doc(H/'freeze.json','1bd01fb91221e5907c618a401b3c302848d370f42d4df7b9ec96607a73d94f51')
candidate=doc(C/'persistent-string-promotion-generation4-preservation-source-candidate-v1.json','d6d951d3f54bcbfac132a704471481c9d978496423c2c863dc27a8ae5e8d9a36')
outside=doc(E/'persistent-string-promotion-generation4-preservation-source-freeze-collection-v1.json','341ee00aae8c0e0260416f48e2a5d1630ff9fa4abfb7a21c9863dbe61523f3e0')
recipe=doc(H/'launch-recipe.json','e35bdef201dfc2511f25719981f174b23f1017847ffc10c18e62fe166f7eb0d9');history=doc(H/'history.json','da6e07d00c6f1b8f022d90d716c8e216bfa374f8fe73e1db2ea53608a3ce9e9f')
assert len(history['leaders'])==349 and len(history['required_absent_pids'])==25
assert recipe['future_root_admission']['all_required_control_pids']==history['required_absent_pids']
assert recipe['policy']=={'lock':'/workspace/.proof-linux/proof.lock','reserve_bytes':7*2**30,'rss_cap_bytes':2*2**30,'sampling_seconds':0.1,'timeout_seconds':600}
old=ast.parse(read(E/'preserve-persistent-string-promotion-generation3-failure-v1.py','9e19cd84afd8f23ba7663f218b66716dff8a80c38761192d1a44e49b0c056975'))
new=ast.parse(read(H/'worker.py','29b8c64d8e1484392c6e322278664f100aeac55b60a05087ea9684a6b342d180'))
defs=lambda t:{n.name:n for n in t.body if isinstance(n,ast.FunctionDef)};a,b=defs(old),defs(new)
for n in ('need','sha','read','save','row','inventory','complete_gzip'):assert ast.dump(a[n])==ast.dump(b[n])
launcher=E/'persistent-string-promotion-generation4-preservation-root-source-v2/launch.py';read(launcher,'c613d7493b69f80e09e46d55c91555fefd87b725590eb90cef1232f679a4b458')
lp=E/'persistent-string-promotion-generation4-preservation-launcher-independent-source-v1/review.json';l=doc(lp,'682a55df703d477508c8be195fe1048d418e47822968a7e9e9c46c0427b8d816');assert l['source_review_passed']is True and l['blocking_findings']==[]
for p,h in l['checked_files'].items():read(p,h)
incident=C/'persistent-string-promotion-generation4-independent-fixture-incident-root-v1.json';doc(incident,'04b3692973e7068bc8aabac855d77ea500c0c4288fa5ee7d5e031e3c07af6f73')
read(E/'persistent-string-promotion-generation4-preservation-root-source-v1/source-rejection.json')
assert len(sys.argv)==3
peerpath=Path(sys.argv[1]);assert peerpath.is_relative_to(C)
peer=doc(peerpath,sys.argv[2]);assert peer['source_review_passed']is True and peer['proof_acceptance']is False and peer['full_port_complete']is False
assert peer.get('blocking_findings',[])==[]
for p,h in peer['checked_files'].items():read(p,h)
for n in ('manifest','freeze'):read(peer[n]['path'],peer[n]['sha256'])
doc(E/'persistent-string-promotion-generation4-preservation-independent-source-freeze-collection-v1.json','e48bcb9b03ed72cee99c089eeaaa91f5370051085906db0e6abf269024b48e86')
read(Path(__file__))
p=C/'persistent-string-promotion-generation4-preservation-root-source-review-v1.json'
d={'schema':'persistent_string_promotion_generation4_preservation_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'checked_files':checked,'independent_review':{'path':str(peerpath),'sha256':sys.argv[2]},'worker':recipe['worker'],'launcher':{'path':str(launcher),'sha256':checked[str(launcher)]},
 'full_worker_and_launcher_source_reviewed':True,'source_review_passed':True,'actual_preservation_authorized_after_fresh_serial_admission':True,
 'required_historical_groups':349,'required_controls':25,'policy':recipe['policy'],
 'scope':'Archive only: retain complete failed V4 build and selected controls, verify every archive member and before/after bytes/metadata, full gzip CRC/EOF and tar padding. No proof acceptance, origin reuse or compiler dispatch.',
 'source_lifecycle_correction':'V2 launcher restores unchanged linux_job SIGTERM interruption handler before direct run; rejected V1 remains retained.',
 'independent_fixture_incident':'Failed17581 accidentally read real build and created discarded temporary archive. Exact failed source/returns and root incident remain retained; it is neither source-only nor accepted preservation. Corrected guarded fixture is a separate run.',
 'fresh_absence_observed':False,'actual_archive_created':False,'whole_generation_preservation_accepted':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with p.open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_source_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_file_count':len(checked),'archive_authorized_after_fresh_serial_admission':True,'proof_acceptance':False,'full_port_complete':False}))
