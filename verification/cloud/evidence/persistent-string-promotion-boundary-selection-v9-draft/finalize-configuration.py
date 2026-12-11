"""Bind only completed concrete source reviews into the finite selection config."""
import hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=Path(__file__).parent
source=D/'assemble-v4.py';raw=source.read_bytes();assert hashlib.sha256(raw).hexdigest()=='f627d9807d6f5d5ba37e2a0a1ed630f7113cbe955b65b8b5d470f84246eefceb'
ns={'__name__':'_source_configuration_only','__file__':str(source)};exec(compile(raw,str(source),'exec'),ns);m=ns['Metadata']();config=m.doc(ns['CONFIG_BASE'])
refs={
'source_plan':('persistent-string-promotion-launcher-candidate-v12.json','23e6b1b3ca3450ba76c289eac30a9ed2038f59e538bc118dc6ad471b03514d76'),
'v12_root_review':('persistent-string-promotion-recovery-root-source-review-v12.json','275c1fe996106d273148aab408657874820355b7af953af25e5982dd7cabf6b6'),
'v12_peer_review':('persistent-string-promotion-recovery-independent-source-review-v12.json','ff016ad88ab986accb09ba7dd21b7ee880de882b3ff6eba0739c16cbb0a16398'),
'materializer':('evidence/persistent-string-promotion-boundary-builder-source-v7/materialize_boundary.py','428479310665bb196248277517a1f689094603b645132fd2056188c3db226f2d'),
'materializer_root_review':('persistent-string-promotion-boundary-builder-root-source-review-v7.json','054d13424e98471c11ba4c73a3cd4b3f4d17ace1e062a6703d33b63bd781daf0'),
'materializer_peer_review':('persistent-string-promotion-boundary-builder-independent-source-review-v7.json','aee31fc0a3bb8f63c88936a1618fcae4a9aa0612081b8b27ecbbed911765a4da')}
for key,(relative,h)in refs.items():config[key]={'path':str(C/relative),'sha256':h};m.read(config[key])
packet={r['path']:r['sha256']for r in config['packet_metadata']}
roots=[E/'persistent-string-promotion-recovery-gate-source-v12',E/'persistent-string-promotion-boundary-builder-source-v7',E/'persistent-string-promotion-recovery-v12-composition-independent-v1',E/'persistent-string-promotion-boundary-builder-independent-source-v7',E/'persistent-string-promotion-recovery-root-review-source-v12',E/'persistent-string-promotion-boundary-builder-root-source-v7']
files=[]
for root in roots:
 assert root.is_dir()and root.resolve()==root
 files.extend(p for p in sorted(root.rglob('*'))if p.is_file()and p.suffix in ('.json','.py','.md','.txt','.diff','.sh'))
# Existing author source/check artifacts and five completed preflight records are
# provenance inputs. Future binding, closure, census and peer outputs are absent.
files.extend(p for p in sorted(D.iterdir())if p.is_file())
for name in ('source-preflight-review.json','preliminary-reconstruction-tool-return.json','v4-delta-inspection-tool-return.json','v4-independent-check-tool-return.json','preflight-retention-tool-return.json'):
 files.append(D/'independent-review'/name)
for p in files:
 st=p.lstat();assert stat.S_ISREG(st.st_mode)and st.st_nlink==1 and st.st_size<=16*2**20 and p.resolve()==p
 b=p.read_bytes();rr={'path':str(p),'sha256':hashlib.sha256(b).hexdigest()};m.read(rr)
 assert str(p)not in packet or packet[str(p)]==rr['sha256'];packet[str(p)]=rr['sha256']
for r in config.values():
 if type(r)is dict and set(r)=={'path','sha256'}:packet[r['path']]=r['sha256']
config['packet_metadata']=[{'path':p,'sha256':h}for p,h in sorted(packet.items())]
b=ns['encode'](config);assert len(b)<=16*2**20
with(D/'configuration.final.json').open('xb')as f:f.write(b)
print(json.dumps({'configuration':{'path':str(D/'configuration.final.json'),'sha256':hashlib.sha256(b).hexdigest()},'map_sources':len(config['map_sources']),'packet_metadata':len(packet),'checked_source_metadata':len(m.checked),'final_binding_created':False,'payload_reads':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
