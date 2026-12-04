"""Independent source/retained-metadata audit; no installed prefix reads."""
import ast
import hashlib
import json
import os
from pathlib import Path
import stat
import sys

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud'
OUT=Path(__file__).resolve().parent
EXPECTED={
 'evidence/hol-remaining100-source-v3/source-freeze.json':'37c11c32283ca374e4ad35b2ebe6d4b617e21560e819d39660914f02ae82ffd1',
 'evidence/hol-remaining100-source-v3/manifest.json':'1f33e152bf52d5aa297224963292ffbc3720c3501a861a4f38a9fd770d16f9a1',
 'rebuild_hol_remaining100_v3.py':'1852e383b43603108164c4af5525afd8f4b6d0d233d0e562cec87645f4a9f011',
 'review_hol_remaining100_v3.py':'20689f1ac7506fbc8303c5910b103dd73315da8946b51ef9cfd882e8378d5c69',
 'hol_remaining100_toolchain_frame_v1.py':'634c000c85c75f7e88e9df2b8f2fa572ee371eccfad0513868dd3b1f496820eb',
 'hol_remaining100_evidence_v3.py':'b114c248e6b30c1b3f8c266684eee692cc1cc1e3e5493b8762dc1308329bd18a',
 'remaining100-linux-plan-v3.json':'ded34f2e5ebca4530f85a2d726be09531d1e3fe101abc5571d471c9652037ca1',
 'hol-remaining100-toolchain-frame-v1.json':'057ea1d88db78266b2e75b0ff5e0e100036ab74c1a8c5995a1f677221863d7aa',
 'hol-remaining100-toolchain-provenance-v1.json':'6fb762ce800db5cc5cdbf834ac692bc1757a07ed4e9bddb47565ab01ad4f611d',
 'linux-full-toolchain-inventory-v1.json':'d84dda8a18059465e9424b3c8cd5acc0cb32756962ca1260806c7faab7302c25',
 'evidence/hol-remaining100-toolchain-membership-diagnosis-v1/diagnosis.json':'eff13ecac4144cc898a0519d819b3b784565b97bd393acddfe547729889ec17c',
}
PINS={}
def forbid(event,args):
    if event in ('subprocess.Popen','os.system','os.fork','os.posix_spawn'):raise AssertionError('no process')
    if event in ('open','os.scandir','os.listdir')and args and isinstance(args[0],(str,bytes,os.PathLike)):
        p=os.path.abspath(os.fsdecode(args[0]));assert not any(p==q or p.startswith(q+'/')for q in ('/workspace/.proof-native','/proc'))
sys.addaudithook(forbid)
def read(p,expected=None):
    p=Path(p);assert p.is_absolute()and p.is_relative_to(R)and '..'not in p.parts
    b=p.read_bytes();h=hashlib.sha256(b).hexdigest()
    assert expected is None or h==expected,(p,h,expected)
    assert str(p)not in PINS or PINS[str(p)]==h
    PINS[str(p)]=h;return b
def js(p,h=None):return json.loads(read(p,h))
def funcs(raw):return {n.name:ast.dump(n,include_attributes=False)for n in ast.parse(raw).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}

for n,h in EXPECTED.items():read(C/n,h)
freeze=js(C/'evidence/hol-remaining100-source-v3/source-freeze.json')
manifest=js(C/'evidence/hol-remaining100-source-v3/manifest.json')
for n,row in manifest['files'].items():assert len(read(R/n,row['sha256']))==row['bytes']
assert len(manifest['files'])==176
old=js(C/'remaining100-linux-plan-v2.json');new=js(C/'remaining100-linux-plan-v3.json')
def rebase(x):
    if isinstance(x,str):return x.replace(old['build_dir'],new['build_dir']).replace(old['evidence_dir'],new['evidence_dir'])
    if isinstance(x,list):return [rebase(v)for v in x]
    if isinstance(x,dict):return {k:rebase(v)for k,v in x.items()}
    return x
assert rebase(old['recipe'])==new['recipe']and len(new['recipe'])==106
assert old['resource_policy']==new['resource_policy']
assert all(new['source_and_helper_pins'][p]==h for p,h in old['source_and_helper_pins'].items())
for p,h in new['source_and_helper_pins'].items():read(p,h)
for k in ['source_count','expected_export_count','accepted_mathematical_prefix','source_contract_sha256','new_audit_controls','namespace_scope']:
    assert old[k]==new[k]
contract=js(C/'remaining100-contract-v1.json')
assert len(contract['sources'])==100 and len(contract['exports'])==516 and len(contract['prior_math_units'])==242
for row in contract['sources']:read(row['source'],row['source_sha256'])
frame=js(C/'hol-remaining100-toolchain-frame-v1.json');inv=js(C/'linux-full-toolchain-inventory-v1.json')
prov=js(C/'hol-remaining100-toolchain-provenance-v1.json')
for p,h in prov['input_pins'].items():read(p,h)
meta=js(C/'evidence/hol-remaining100-toolchain-membership-diagnosis-v1/prefix-before-metadata.json')
assert meta==js(C/'evidence/hol-remaining100-toolchain-membership-diagnosis-v1/prefix-after-metadata.json')
prefix=Path(frame['prefix']);derived={};directories=[]
assert set(meta['roots'])=={str(prefix/'bin'),str(prefix/'lib')}
for root,rows in meta['roots'].items():
    root=Path(root)
    for rel,(kind,target)in rows.items():
        name=str((root/rel).relative_to(prefix))
        if kind==stat.S_IFDIR:
            assert target==str(prefix/name);directories.append(name)
        else:
            assert kind in (stat.S_IFREG,stat.S_IFLNK)
            rawlink=meta['path_identities'][str(root/rel)][0][3]
            derived[name]={'kind':'regular'if kind==stat.S_IFREG else'symlink',
              'canonical_relative':str(Path(target).relative_to(prefix)),'link_target':rawlink,'sha256':inv['sha256'][name]}
assert derived==frame['files']and sorted(directories)==frame['directories']
assert set(derived)==set(inv['sha256'])and len(derived)==9733 and len(directories)==202
aliases={n:r['link_target']for n,r in derived.items()if r['kind']=='symlink'}
assert aliases=={'bin/'+n:n+'.opt'for n in ('ocamlc','ocamldep','ocamllex','ocamlobjinfo','ocamlopt')}
assert len({r['canonical_relative']for r in derived.values()})==9728
for n,r in derived.items():
    target=derived[r['canonical_relative']];assert target['kind']=='regular'and target['sha256']==r['sha256']
static=js(C/'evidence/hol-remaining100-toolchain-membership-diagnosis-v1/selected-static32-result.json')
overlap={str(Path(p).relative_to(prefix)):h for p,h in static['inputs'].items()if Path(p).is_relative_to(prefix)and str(Path(p).relative_to(prefix))in derived}
assert len(overlap)==2542 and all(derived[n]['sha256']==h for n,h in overlap.items())
a=funcs(read(C/'hol_remaining100_evidence_v2.py'));b=funcs(read(C/'hol_remaining100_evidence_v3.py'))
assert a.keys()==b.keys();unchanged=[n for n in a if n!='predecessor'];assert all(a[n]==b[n]for n in unchanged)
assert read(C/'remaining100_exports.ml')==read(C/'remaining100_exports.ml',manifest['files']['verification/cloud/remaining100_exports.ml']['sha256'])
for name in ('review_hol_remaining100_v3.py','hol_remaining100_toolchain_frame_v1.py','hol_remaining100_evidence_v3.py','hol_remaining100_contract_v1.py','hol_remaining100_snapshot_v2.py'):
    tree=ast.parse(read(C/name));names=[n.module for n in ast.walk(tree)if isinstance(n,ast.ImportFrom)]+[x.name for n in ast.walk(tree)if isinstance(n,ast.Import)for x in n.names]
    assert not any(x and ('rebuild_'in x or x in ('subprocess','linux_job','fcntl'))for x in names)
source=read(C/'rebuild_hol_remaining100_v3.py').decode()
loop=next(n for n in ast.walk(ast.parse(source))if isinstance(n,ast.For)and ast.unparse(n.iter)=='commands')
calls=[ast.unparse(n.func)for n in ast.walk(loop)if isinstance(n,ast.Call)]
assert calls.count('toolchain.authenticate')==2 and calls.count('linux_job.run')==1
assert 'toolchain.merge_inputs' in source and "list(inputs)"in source
assert source.index("toolchain.authenticate(guard,data)")<source.index('attempt,receipt=linux_job.run')<source.index('toolchain.authenticate(after,data)')
author=json.loads((OUT/'author-suite-rerun.log').read_text().strip().splitlines()[-1]);extra=json.loads((OUT/'independent-tests.log').read_text().strip().splitlines()[-1])
assert author['tests_run']==97 and author['failures']==author['errors']==0 and not author['blocked_actual_access_attempts']
assert extra['independent_cases']==14 and extra['failures']==extra['errors']==0 and not extra['blocked_actual_access_attempts']
for p,h in list(PINS.items()):read(p,h)
report={'schema':'hol_remaining100_v3_independent_source_metadata_review','candidate_source_freeze_sha256':EXPECTED['evidence/hol-remaining100-source-v3/source-freeze.json'],
 'candidate_manifest_entries_rehashed':176,'checked_repository_files':len(PINS),'repository_pins':PINS,
 'recipe_commands':106,'compile_commands':new['compile_count'],'proof_source_units':100,'exact_exports':516,'accepted_mathematical_origin':242,
 'only_recipe_path_rebase':True,'old_resource_profile_exact':new['resource_policy'],'all_old_source_helper_pins_retained':True,
 'frame_rederived_from_retained_metadata_and_installed_hashes':True,'lexical_payload_count':9733,'canonical_payload_count':9728,
 'explicit_selected_aliases':aliases,'directory_count':202,'historical_static_overlap_hashes_unchanged':2542,
 'historical_alias_identity_not_claimed':frame['historical_alias_identity_claimed']is False,
 'new_receipt_map_includes_complete_canonical_payloads_and_provenance':True,'frame_before_after_each_command_source_order_checked':True,
 'unchanged_resource_and_receipt_functions':unchanged,'auditor_producer_import_absent':True,
 'author_fixture_rerun':author,'additional_independent_cases':extra,'actual_prefix_or_proof_or_process_reads':False,
 'proof_acceptance':False,'full_port_complete':False,'blocking_findings':[]}
p=OUT/'metadata-review.json'
with p.open('x')as f:json.dump(report,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'checked_repository_files':len(PINS),'metadata_review_sha256':hashlib.sha256(p.read_bytes()).hexdigest()}))
