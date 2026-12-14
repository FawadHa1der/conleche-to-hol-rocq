#!/usr/bin/env python3
"""Finite source/checkpoint metadata inventory; never executes selected sources."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
OUT = E / 'persistent-string-promotion-v13-retry-capture-failure-checkpoint-inventory-v1'
O = E / 'persistent-string-promotion-v13-next-selection-source-v1'
P = E / 'persistent-string-promotion-v13-initial-capture-retry-phase-source-v1'
S = E / 'persistent-string-promotion-v13-preparation-actual-verifier-source-v2'
T = E / 'persistent-string-promotion-v13-preparation-actual-verifier-retarget-plan-v2'
D = E / 'persistent-string-promotion-boundary-selection-v11-draft/capture-issuer-root-v1'
F = E / 'persistent-string-promotion-v13-initial-capture-phase-root-v2'
ANCHORS = {
    O/'issuer-retarget-source-v1/manifest.json': '5a5aff480bc3518800dfa51f11d161320aa19e591dc67ee42c3c0e9ae064c6ec',
    O/'issuer-retarget-source-v1/freeze.json': '82352ddb71e6d69c51b771cafae69db61334e02c7aa170ffe71c5be22d192d3d',
    O/'issuer-retarget-independent-v1/source-manifest.json': '550698773af77c3aa3be586c3a1b4d376aa7d3c7b7605ff65239fae5e74e8065',
    O/'issuer-retarget-independent-v1/freeze.json': '5115d546bf4df6b769cb3288356a94f51539ec4e12f77a49766884905914b363',
    S/'manifest.json': '334c2ec3a67ce84bcc886cd0189737f4e47911e3783b35467227ba56cf846d7a',
    S/'freeze.json': '9e3162c0cb95df2ff9294d7907c10c8cb57e8646f1d5db7207e6a632320cf205',
    T/'manifest.json': 'a70c63b33641269771a28a8cd7c4060c83900c689be9f70444eeadecd8c3799a',
    T/'freeze.json': 'd4e8b1792b6c556a7774e87319d8cbac4e9b1b72444c37502eb7651486550ac8',
    P/'final-ledger-v1/manifest.json': 'a6a2ee9d62d60fb87852ff26319db4d100e15956f9c1fb8012e7b5876a7973a9',
    P/'final-ledger-v1/freeze.json': '32f8356604a4bdc7d2b11cbd126313196a4a24efc6a639a3b2a65658479e99bc',
    P/'final-ledger-v1/commit-allowlist.txt': 'fc55ab1d1dda8b83f1f7ff714e2c9d370b67b8b780b06cbd0a7ff982e17a9cd5',
    D/'offline-review.json': '64e1ef0512bac3861521caa1bc16ef29aa44190908c62c03624f8a39956d9f2d',
    D/'directory-contract.json': 'fd15b2d541a91abdcc725e2bcfd70859662662104d6d66c88d53bbe949d1691d',
    F/'source-review.json': '7b33a3bd713a301f8eb0e304c69228104acc046ce8b5ee5ac98e6b2c2d843ae1',
    C/'persistent-string-promotion-v13-capture-issuer-root-source-review-v2.json': '20d0a340f66204ccc07921821db78696e672ec73d8cd82e69fa1a46e79bc4a0b',
    C/'persistent-string-promotion-v13-initial-capture-stage-root-admission-v2.json': '14065fb0051258b331ccbb3597ec0b7afc15e21cd23f71e2ff56b68f791aea96',
}

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

raws = {}
parsed = {}
for path, wanted in ANCHORS.items():
    raw = path.read_bytes()
    assert digest(raw) == wanted, ('anchor mismatch', str(path))
    raws[path] = raw
    if path.suffix == '.json':
        parsed[path] = json.loads(raw)

groups = {}
for group, base, manifest, kind in [
    ('issuer_author', O/'issuer-retarget-source-v1', 'manifest.json', 'basename'),
    ('issuer_peer', O/'issuer-retarget-independent-v1', 'source-manifest.json', 'basename'),
    ('success_verifier_source', S, 'manifest.json', 'repo'),
    ('success_verifier_retarget_plan', T, 'manifest.json', 'repo'),
]:
    entries = parsed[base/manifest]['own_packet_allowlist']
    paths = [base/x if kind == 'basename' else R/x for x in entries]
    assert len(paths) == len(set(paths))
    assert all(p.is_relative_to(base) and '..' not in p.parts for p in paths)
    if group == 'issuer_author':
        paths += [base/'manifest.json', base/'freeze.json', base/'seal-tool-return.json']
    groups[group] = sorted(set(paths))

phase_allow = raws[P/'final-ledger-v1/commit-allowlist.txt'].decode().splitlines()
groups['final_phase_ledger'] = sorted(R/x for x in phase_allow)
assert all(p.is_relative_to(P) and '..' not in p.parts for p in groups['final_phase_ledger'])
groups['associated_issuer_root'] = [D/x for x in ['directory-contract.json','offline-review.json','review-and-place.py','tool-return.json']] + [C/'persistent-string-promotion-v13-capture-issuer-root-source-review-v2.json']
groups['associated_phase_root'] = [F/x for x in ['review.py','source-review.json','tool-return.json']] + [C/'persistent-string-promotion-v13-initial-capture-stage-root-admission-v2.json']
expected_counts = {'issuer_author':43, 'issuer_peer':26, 'success_verifier_source':25, 'success_verifier_retarget_plan':18, 'final_phase_ledger':12, 'associated_issuer_root':5, 'associated_phase_root':4}
assert {k:len(v) for k,v in groups.items()} == expected_counts
selected = sorted(p for values in groups.values() for p in values)
assert len(selected) == len(set(selected)) == 133
selected_set = set(selected)

# Gather prior pin authorities only from finite selected metadata. External
# referenced paths are never selected, opened, statted, or recursively visited.
claims = {p:[] for p in selected}
for p, h in ANCHORS.items():
    assert p in selected_set
    claims[p].append({'authority':'explicit_root_or_sealed_anchor','sha256':h})

for p in selected:
    if p not in raws:
        raws[p] = p.read_bytes()
    if p.suffix == '.json':
        parsed[p] = json.loads(raws[p])

def claim_descriptor(obj, authority):
    if not isinstance(obj, dict):
        return
    path, sha = obj.get('path'), obj.get('sha256')
    if isinstance(path,str) and isinstance(sha,str) and re.fullmatch('[0-9a-f]{64}',sha):
        p = Path(path)
        if p in selected_set:
            item = {'authority':authority,'sha256':sha}
            if 'bytes' in obj:
                assert type(obj['bytes']) is int
                item['bytes'] = obj['bytes']
            claims[p].append(item)

# Only actual current pin maps and immediate explicit descriptor fields are
# authorities. Embedded historical findings/tool-output strings are not parsed.
authority_keys = ('checked_files','offline_checked_files','checked_source_metadata')
for origin, obj in parsed.items():
    for key in authority_keys:
        mapping = obj.get(key, {})
        if not isinstance(mapping,dict):
            continue
        for name, value in mapping.items():
            p = Path(name)
            if p not in selected_set:
                continue
            if isinstance(value,str) and re.fullmatch('[0-9a-f]{64}', value):
                claims[p].append({'authority':str(origin.relative_to(R))+'#'+key,'sha256':value})
            elif isinstance(value,dict):
                claim_descriptor({'path':name, **value},str(origin.relative_to(R))+'#'+key)
    for key, value in obj.items():
        claim_descriptor(value,str(origin.relative_to(R))+'#'+key)
    if isinstance(obj.get('artifacts'),dict):
        for key,value in obj['artifacts'].items():
            claim_descriptor(value,str(origin.relative_to(R))+'#artifacts/'+key)

files = {}
checks = 0
for p in selected:
    raw = raws[p]
    sha = digest(raw)
    for c in claims[p]:
        assert sha == c['sha256'], ('prior pin mismatch',str(p),c)
        if 'bytes' in c:
            assert len(raw) == c['bytes'], ('prior length mismatch',str(p),c)
        checks += 1
    files[str(p.relative_to(R))] = {'sha256':sha,'bytes':len(raw),'prior_pin_claims':claims[p],
        'pin_status':'prior_pin_confirmed' if claims[p] else 'newly_observed_source_or_trailing_control_pin'}

def git(*args):
    return subprocess.run(['git','-C',str(R),*args],check=True,stdout=subprocess.PIPE).stdout

head = git('rev-parse','HEAD').decode().strip()
scopes = [O/'issuer-retarget-source-v1',O/'issuer-retarget-independent-v1',S,T,P,D,F,
    C/'persistent-string-promotion-v13-capture-issuer-root-source-review-v2.json',
    C/'persistent-string-promotion-v13-initial-capture-stage-root-admission-v2.json']
scoperels = [str(p.relative_to(R)) for p in scopes]
untracked = set(git('ls-files','--others','--exclude-standard','-z','--',*scoperels).decode().strip('\0').split('\0'))
untracked.discard('')
assert untracked == set(files), ('scoped untracked discrepancy',sorted(untracked-set(files)),sorted(set(files)-untracked))
assert not git('ls-files','--others','--ignored','--exclude-standard','-z','--',*scoperels)
all_untracked = set(git('ls-files','--others','--exclude-standard','-z','--','verification/cloud').decode().strip('\0').split('\0'))
all_untracked.discard('')
omitted = sorted(all_untracked-set(files))
group_summaries = {k:{'files':len(v),'bytes':sum(len(raws[p]) for p in v)} for k,v in groups.items()}
new_pins = [p for p,v in files.items() if not v['prior_pin_claims']]
result = {
    'schema':'promotion_v13_retry_capture_failure_checkpoint_source_inventory_v1',
    'scope':'Finite source packets and associated issuer/initial-stage root reviews only. Actual failed L11/A11 evidence and active repair/validator work are root-owned and excluded.',
    'git_head_observed':head,'selected_count':len(files),'selected_bytes':sum(v['bytes'] for v in files.values()),
    'groups':group_summaries,'selected_files':files,'prior_pin_claims_confirmed':checks,
    'prior_pin_confirmed_file_count':len(files)-len(new_pins),'new_observed_pin_file_count':len(new_pins),'new_observed_pin_files':new_pins,
    'all_selected_files_untracked_at_observation':True,'scoped_untracked_exactly_equals_selection':True,
    'ignored_scoped_files':[],'missing_or_extra_scoped_untracked_files':[],
    'phase_prior_38_tracked_files_handled_by_independent_inventory':True,
    'external_pin_map_references_not_expanded_or_opened':True,
    'excluded_untracked_paths_filename_observation_only':omitted,
    'excluded_initial_capture_stage_source_v1_reason':'Its two old files are not selected by these manifests or the new phase root current map; naming similarity is not scope authority.',
    'failed_drafts_and_failed_tool_returns_preserved_via_packet_allowlists':True,
    'actual_payload_files_read':False,'actual_capture_or_provider_or_proof_jobs_run':False,
    'selected_source_executed_or_imported':False,'git_mutations':False,
    'proof_acceptance':False,'full_port_complete':False,'runtime_admission':False,
}
allow = ('\n'.join(files)+'\n').encode()
raw = (json.dumps(result,indent=2,sort_keys=True)+'\n').encode()
for name, payload in [('inventory-v1.json',raw),('selected-source-files-allowlist-v1.txt',allow)]:
    with (OUT/name).open('xb') as f:
        f.write(payload)
print(json.dumps({'inventory_sha256':digest(raw),'inventory_bytes':len(raw),'selected_count':len(files),'selected_bytes':result['selected_bytes'],'groups':group_summaries,'prior_pin_claims_confirmed':checks,'new_observed_pin_file_count':len(new_pins),'allowlist_sha256':digest(allow),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
