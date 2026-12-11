#!/usr/bin/env python3
import pathlib,json,hashlib,stat
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';O=C/'evidence/persistent-string-promotion-v6-endpoint-independent-readiness-v1'
checked={};sizes={}
def add(p,h=None):
 p=pathlib.Path(p);s=p.lstat();assert p.is_relative_to(C)and p.resolve(strict=True)==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*1024**2
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or h==d;checked[str(p)]=d;sizes[str(p)]=len(b);return b
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def save(p,j):p.open('xb').write((json.dumps(j,sort_keys=True,indent=2)+'\n').encode());add(p)
checks=json.loads(add(O/'readiness-checks.json','6a2bc4bfa889b18265f1e2790bb23d7a1a9b3b1e627dbc7df3cdc2a53c2224f9'))
assert checks['checks_passed']==len(checks['checks'])==63
for p,h in checks['checked_files'].items():add(p,h)
for p in sorted(O.iterdir()):
 if p.is_file():add(p)
assert checked[str(O/'supplemental-source-observations.json')]=='c88e4617f3d03125fa476cf66f25e64e5ee8886493a6894bceec9349083c32fc'
run=json.loads(add(O/'readiness-tool-return.json'));assert run['tool_result']['chunk_id']=='94468c'and run['tool_result']['exit_code']==0
false={'execution_authorization':False,'compiler_launch_authorized':False,'actual_endpoint_review_performed':False,'proof_acceptance':False,'full_port_complete':False,'usable_as_origin':False}
manifest={'schema':'persistent_string_promotion_v6_endpoint_readiness_manifest_v1','checked_files':dict(sorted(checked.items())),'file_sizes':dict(sorted(sizes.items())),'file_count':len(checked),'total_bytes':sum(sizes.values()),**false};save(O/'manifest.json',manifest)
freeze={'schema':'persistent_string_promotion_v6_endpoint_readiness_freeze_v1','manifest':ref(O/'manifest.json'),'checks':ref(O/'readiness-checks.json'),'projection':ref(O/'reviewed-launch-projection.json'),'command_template':ref(O/'command-template.json'),'obligations':ref(O/'obligations.json'),'checks_passed':63,'source_preparation_complete':True,'actual_result_anchors_supplied':False,'runtime_evidence_read':False,'blocking_findings':[],**false};save(O/'freeze.json',freeze)
print(json.dumps({'manifest':ref(O/'manifest.json'),'freeze':ref(O/'freeze.json'),'file_count':manifest['file_count'],'checks_passed':63,'full_port_complete':False},sort_keys=True))
