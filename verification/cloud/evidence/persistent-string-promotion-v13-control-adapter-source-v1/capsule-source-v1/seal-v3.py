"""Freeze the finite held capsule-source packet; no operational consumer is run."""
import ast,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud'
H=C/'evidence/persistent-string-promotion-v13-control-adapter-source-v1/capsule-source-v1'
I=H.parent/'boundary-inventory'
NAMES=['build.py','build.draft02.py','build.draft03.py','extra_closure.py','test_build.py','test_build_draft02.py','test_build_draft03.py','source-checks.json','source-checks-v2.json','source-checks-v3.json','tests-tool-return.json','tests-v2-tool-return.json','tests-v3-tool-return.json','CONTRACT.md','PARAMETERS.pending.json','corrections.json','seal.py','build.draft04.py','test_build_draft04.py','source-checks-v4.json','tests-v4-tool-return.json','ADDENDUM-v4.md','manifest.json','freeze.json','seal-tool-return.json','commit-allowlist.txt','seal-v2.py','build.draft05.py','test_build_draft05.py','source-checks-v5.json','tests-v5-tool-return.json','ADDENDUM-v5.md','manifest-v2.json','freeze-v2.json','seal-v2-tool-return.json','commit-allowlist-v2.txt','seal-v3.py']
checked={};sizes={}
def read(p,h=None):
 p=Path(p);s=p.lstat();assert p.is_relative_to(C)and p.resolve()==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20
 b=p.read_bytes();a=p.lstat();assert(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)==(a.st_dev,a.st_ino,a.st_size,a.st_mtime_ns,a.st_ctime_ns)
 d=hashlib.sha256(b).hexdigest();assert h is None or d==h;assert str(p)not in checked or checked[str(p)]==d
 checked[str(p)]=d;sizes[str(p)]=len(b);return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def save(p,v):
 b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
for name in NAMES:read(H/name)
for name in ['inventory.py','inventory.json','manifest.json','tool-return.json','commit-allowlist.txt']:read(I/name)
inventory=doc(I/'inventory.json','fc4504e3182d59734e358a4abe8224b039d3bb7588568a4046b3cfdc725b81b5')
for descriptor in inventory['source_inventory'].values():read(descriptor['path'],descriptor['sha256'])
for name in ['source-checks.json','source-checks-v2.json','source-checks-v3.json','source-checks-v4.json','source-checks-v5.json']:
 report=doc(H/name)
 for p,h in report['checked_source_files'].items():read(p,h)
report=doc(H/'source-checks-v5.json','bfdbd1ad970d735276e8fd90322e6e2995709a9e3f873428002dbbff7c971b35')
assert report['check_count']==109 and report['original_consumer_top_level_called']is False and report['runtime_controls_created']is False
assert read(H/'build.draft05.py','fee660bebbf710a594b8650db494cb28072c1f8f764fd0f8f2870b523652a1ec')
assert read(H/'extra_closure.py','630284c3a7ca1e36d85963df747027577eebf8e579f4c4fa8572337590c0c74e')
for name in ('build.draft05.py','extra_closure.py'):ast.parse(read(H/name))
m=save(H/'manifest-v3.json',{'schema':'promotion_v13_boundary_control_source_manifest_v1','files':dict(sorted(checked.items())),'bytes':dict(sorted(sizes.items())),'file_count':len(checked),'total_bytes':sum(sizes.values()),'selected_source':ref(H/'build.draft05.py'),'fragment':ref(H/'extra_closure.py'),'source_checks':ref(H/'source-checks-v5.json'),'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
f=save(H/'freeze-v3.json',{'schema':'promotion_v13_boundary_control_source_freeze_v1','manifest':m,'selected_source':ref(H/'build.draft05.py'),'fragment':ref(H/'extra_closure.py'),'source_checks':ref(H/'source-checks-v5.json'),'source_checks_passed':True,'check_count':109,'concrete_role_parameters_resolved':False,'operational_source_candidates_created':False,'actual_issuer_or_confirmer_called':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
allow=[str((H/name).relative_to(R))for name in NAMES+['manifest-v3.json','freeze-v3.json','seal-v3-tool-return.json','commit-allowlist-v3.txt']]
with(H/'commit-allowlist-v3.txt').open('x')as out:out.write('\n'.join(sorted(allow))+'\n')
print(json.dumps({'manifest':m,'freeze':f,'checked_files':len(checked),'checked_bytes':sum(sizes.values()),'selected_source':ref(H/'build.draft05.py'),'runtime_controls_created':False,'full_port_complete':False},sort_keys=True))
