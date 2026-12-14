#!/usr/bin/env python3
"""Inventory the finite frozen repair packet; no selected source execution."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

R = Path('/workspace/conleche-to-hol-rocq')
E = R/'verification/cloud/evidence'
P = E/'persistent-string-promotion-v13-g7-anchor-key-repair-source-v1'
Q = P/'independent-v1'
O = E/'persistent-string-promotion-v13-retry-capture-failure-checkpoint-inventory-v2/repair-source-v1'
anchors = {
    P/'source-manifest.json':'a97111bc8821f427470de9ea5d15200f82cad7bce4e76b5771c6a1f2435af9ea',
    P/'freeze.json':'00835e3ba3a5390e5f70790c322d06e197bc9bd000dd35dcc36b7ec3c582697e',
    Q/'source-manifest.json':'4220995178d12a3b1201ebe2a0c969e5cabcc246f68bad4a3a41999ed1bd0e9d',
    Q/'freeze.json':'b1a40714477360f755303a1ed79c0b08626e57356a818448188d8c1466078c55',
    Q/'final-source-manifest.json':'10a8bcb5e81f97b20ad4e29c0fd600e8605aa649f475c9fa1611df073f4b3ca6',
    Q/'final-freeze.json':'e7ca4b536c1e2186b5fced2250152e4223e33118274a997ccf67bc5d45edb1d8',
}
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
raws = {p:p.read_bytes() for p in anchors}
for p,h in anchors.items():
    assert sha(raws[p]) == h, str(p)
data = {p:json.loads(raw) for p,raw in raws.items()}
parent = [Path(x) for x in data[P/'freeze.json']['own_packet_allowlist']]
old = [Q/x for x in data[Q/'source-manifest.json']['own_packet_allowlist']]
final = [Q/x for x in data[Q/'final-source-manifest.json']['own_packet_allowlist']]
assert len(parent) == len(set(parent)) == 12
assert len(old) == len(set(old)) == 8
assert len(final) == len(set(final)) == 16 and set(old) < set(final)
assert set(parent).isdisjoint(final)
selected = sorted(set(parent+old+final))
assert len(selected) == 28
assert all(p.is_relative_to(P) and '..' not in p.parts for p in selected)
assert P/'build-and-check.failed01.py' in selected and P/'author-first-tool-return.json' in selected
assert all(not p.name.startswith('dependency') and not p.name.startswith('follow-on') and p.name != 'seal-follow-on-plan.py' and p.name != 'seal_dependency.py' for p in selected)
for p in selected:
    if p not in raws:
        raws[p] = p.read_bytes()
    if p.suffix == '.json':
        data[p] = json.loads(raws[p])
claims = {p:[] for p in selected}
for p,h in anchors.items():
    claims[p].append({'authority':'explicit_sealed_anchor','sha256':h})
def descriptor(obj, authority):
    if not isinstance(obj,dict):
        return
    if isinstance(obj.get('path'),str) and isinstance(obj.get('sha256'),str) and re.fullmatch('[0-9a-f]{64}',obj['sha256']):
        p = Path(obj['path'])
        if p in claims:
            c = {'authority':authority,'sha256':obj['sha256']}
            if 'bytes' in obj:
                assert type(obj['bytes']) is int
                c['bytes'] = obj['bytes']
            claims[p].append(c)
for origin,obj in data.items():
    for key in ['checked_files','offline_checked_files','checked_source_metadata']:
        mapping = obj.get(key,{})
        if isinstance(mapping,dict):
            for name,value in mapping.items():
                p = Path(name)
                if p in claims and isinstance(value,str) and re.fullmatch('[0-9a-f]{64}',value):
                    claims[p].append({'authority':str(origin.relative_to(R))+'#'+key,'sha256':value})
                elif p in claims and isinstance(value,dict):
                    descriptor({'path':name,**value},str(origin.relative_to(R))+'#'+key)
    for key,value in obj.items():
        descriptor(value,str(origin.relative_to(R))+'#'+key)
files = {}
count = 0
for p in selected:
    raw = raws[p]
    for c in claims[p]:
        assert sha(raw) == c['sha256'], (str(p),c)
        if 'bytes' in c:
            assert len(raw) == c['bytes'], (str(p),c)
        count += 1
    files[str(p.relative_to(R))] = {'bytes':len(raw),'sha256':sha(raw),'prior_pin_claims':claims[p],
        'pin_status':'prior_pin_confirmed' if claims[p] else 'newly_observed_trailing_control_pin'}
def git(*args):
    return subprocess.run(['git','-C',str(R),*args],stdout=subprocess.PIPE,check=True).stdout
untracked = set(git('ls-files','--others','--exclude-standard','-z','--',str(P.relative_to(R))).decode().strip('\0').split('\0'))
untracked.discard('')
assert set(files) <= untracked
assert not git('ls-files','--others','--ignored','--exclude-standard','-z','--',*files)
extras = sorted(untracked-set(files))
report = {
    'schema':'promotion_v13_g7_repair_checkpoint_inventory_v1',
    'scope':'Parent frozen own12 plus independent old8/final16 additive union; excludes all dependency and follow-on plan artifacts. No external pin target expansion.',
    'git_head_observed':git('rev-parse','HEAD').decode().strip(),
    'selected_count':len(files),'selected_bytes':sum(v['bytes'] for v in files.values()),
    'parent_count':12,'parent_bytes':sum(len(raws[p]) for p in parent),
    'independent_union_count':16,'independent_union_bytes':sum(len(raws[p]) for p in final),
    'prior_pin_claims_confirmed':count,'prior_pin_confirmed_files':sum(bool(claims[p]) for p in selected),
    'newly_observed_pin_files':[str(p.relative_to(R)) for p in selected if not claims[p]],
    'selected_files':files,'all_selected_untracked_at_observation':True,
    'excluded_same_directory_untracked_paths_filename_observation_only':extras,
    'failed01_and_first_failure_return_preserved':True,'old_independent_allowlist_is_subset_of_final':True,
    'selected_sources_imported_or_executed':False,'external_payload_reads':False,
    'git_mutations':False,'actual_jobs_run':False,'repair_semantics_revalidated_here':False,
    'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False,
}
allow = ('\n'.join(files)+'\n').encode()
raw = (json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
for name,content in [('inventory-v1.json',raw),('selected-source-files-allowlist-v1.txt',allow)]:
    with (O/name).open('xb') as f:
        f.write(content)
print(json.dumps({'selected_count':len(files),'selected_bytes':report['selected_bytes'],'parent_bytes':report['parent_bytes'],'independent_union_bytes':report['independent_union_bytes'],'prior_pin_claims_confirmed':count,'newly_observed_pin_count':len(report['newly_observed_pin_files']),'inventory_sha256':sha(raw),'allowlist_sha256':sha(allow),'excluded_same_directory_untracked_count':len(extras),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
