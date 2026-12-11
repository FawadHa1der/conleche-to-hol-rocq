"""Freeze explicit integration source/metadata files only; no runtime closure."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v11';I=H/'integration01'
def sha(b):return hashlib.sha256(b).hexdigest()
def encode(d):return (json.dumps(d,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def doc(p):return json.loads(p.read_bytes())
generation=doc(I/'source-generation.json');conservation=doc(I/'conservation.json');reads=doc(I/'generator-source-metadata-reads.json');template=doc(I/'guard-template-derivation.json')
paths=[I/n for n in ('build_combined_source.py','build-tool-return.json','source-generation.json','conservation.json','generator-source-metadata-reads.json','make_guard_template.py','guard-template-derivation.json','guard-template-tool-return.json','CONTRACT.md','freeze_integration.py')]
expected=dict(reads['checked_files'])
for key in ('plan','guard','outer','helper','migration'):
 value=generation[key];expected[value['path']]=value['sha256']
for key in ('old_template','template'):
 value=template[key];expected[value['path']]=value['sha256']
for p in paths:expected[str(p)]=sha(p.read_bytes())
checked={};sizes={}
for p,h in expected.items():
 p=Path(p);assert p.is_relative_to(C) and p.suffix in ('.py','.json','.md','.txt')
 b=p.read_bytes();assert sha(b)==h,str(p);checked[str(p)]=h;sizes[str(p)]=len(b)
assert conservation['guard']['changed_functions']==['main_v7','v7_source_authority']
assert conservation['outer']['changed_functions']==['main_v7','preflight_v7']
assert all(conservation[k]['complete_migration_fragment_byte_identical']is True and conservation[k]['all_old_V10_migration_definitions_unchanged']is True for k in ('guard','outer'))
plan=doc(Path(generation['plan']['path']));assert len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values())
assert all(plan[k]is False for k in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))
value={'schema':'persistent_string_promotion_v11_combined_source_integration_manifest_v1','checked_files':dict(sorted(checked.items())),'file_sizes':dict(sorted(sizes.items())),'plan':generation['plan'],'guard':generation['guard'],'outer':generation['outer'],'helper':generation['helper'],'migration':generation['migration'],'guard_command_template':template['template'],'scope':'Exact generated source and retained metadata only. Runtime plan source pins remain declarations; no canonical/native/archive/executable payload or process scan was accessed. Independent/root review and all fresh actual authority remain separate.','execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=I/'manifest.json'
with p.open('xb')as f:f.write(encode(value))
freeze={'schema':'persistent_string_promotion_v11_combined_source_integration_freeze_v1','manifest':{'path':str(p),'sha256':sha(p.read_bytes())},'checked_files':len(checked),'checked_bytes':sum(sizes.values()),'generation':generation,'guard_template':template['template'],'source_conservation_checked':True,'all18_runtime_anchors_null':True,'independent_and_root_source_review_still_required':True,'runtime_prepare_scan_archive_compile_or_audit_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
q=I/'freeze.json'
with q.open('xb')as f:f.write(encode(freeze))
print(json.dumps({'manifest':freeze['manifest'],'freeze':{'path':str(q),'sha256':sha(q.read_bytes())},'checked_files':len(checked),'checked_bytes':sum(sizes.values()),'full_port_complete':False},sort_keys=True))
