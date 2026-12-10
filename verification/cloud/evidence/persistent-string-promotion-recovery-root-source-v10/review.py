"""Root finite source review: hashes, conservation and reviewed evidence only."""
import ast
import datetime
import hashlib
import json
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R/'verification/cloud'
E = C/'evidence'
H = E/'persistent-string-promotion-recovery-root-source-v10'
pins = {}

def raw(path, expected=None):
    path = str(path)
    data = Path(path).read_bytes()
    sha = hashlib.sha256(data).hexdigest()
    if expected is not None and sha != expected:
        raise ValueError('source digest differs: '+path)
    if path in pins and pins[path] != sha:
        raise ValueError('source changed: '+path)
    pins[path] = sha
    return data

def doc(path, sha=None):
    return json.loads(raw(path,sha))

def descriptor(value):
    return doc(value['path'],value['sha256'])

def check_map(mapping):
    for p,h in mapping.items(): raw(p,h)

def save(path,value):
    with Path(path).open('x') as stream:
        json.dump(value,stream,indent=2,sort_keys=True);stream.write('\n')

candidate=doc(C/'persistent-string-promotion-recovery-source-candidate-v10.json',
              '99b9e94752290ee7fe5f8044f4d2ccdffc8cf6a03e3cc01ddae33925154c16a2')
peer_path=C/'persistent-string-promotion-recovery-independent-source-review-v10.json'
peer=doc(peer_path,'df2e67d102bf730f53e76e890876e3f04ca5a25381f38ff7aa3bd841a8f66561')
assert peer['schema']=='persistent_string_promotion_recovery_independent_source_review_v10'
assert peer['source_review_passed'] is True and peer['blocking_findings']==[]
for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):
    assert peer[k] is candidate[k] is False
assert peer['verification']['author_history_cases_reproduced_byte_identically']==71
assert peer['verification']['author_migration_cases_reproduced_byte_identically']==128
assert peer['verification']['independent_total']==173
check_map(peer['checked_files'])
manifest=descriptor(candidate['manifest']);check_map(manifest['checked_files'])
freeze=descriptor(candidate['freeze'])
for k in ('guard','outer','plan','helper','materializer_draft','guard_command_template'):
    assert candidate[k]==peer[k]==freeze[k]
    raw(candidate[k]['path'],candidate[k]['sha256'])
plan=descriptor(candidate['plan']);check_map(plan['source_inputs'])
assert plan['ready'] is False and all(v is None for v in plan['actual_anchors'].values())
guard_tree=ast.parse(raw(candidate['guard']['path']))
helpers=next(ast.literal_eval(n.value) for n in guard_tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='HELPERS' for t in n.targets))
check_map({str(C/(n+'.py')):h for n,h in helpers.items()})

def definitions(path):
    tree=ast.parse(raw(path))
    return {n.name:ast.dump(n,include_attributes=False) for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}

comparisons=[
    (E/'launch-persistent-string-promotion-actual-v9.py',Path(candidate['outer']['path']),{'preflight_v7','main_v7'}),
    (E/'run-persistent-string-promotion-guard-v9.py',Path(candidate['guard']['path']),{'v7_source_authority','main_v7'}),
    (E/'persistent-string-promotion-boundary-builder-source-v4/materialize_boundary.py',Path(candidate['materializer_draft']['path']),{'retained_pure_functions','source_closure','prepare'}),
    (E/'persistent-string-promotion-recovery-gate-source-v9/recovery_operational_v9.py',Path(candidate['helper']['path']),{'later_history'}),
]
conservation=[]
for before,after,allowed in comparisons:
    old,new=definitions(before),definitions(after)
    assert set(old)<=set(new)
    changed={n for n in old if old[n]!=new[n]}
    assert changed==allowed,(after,changed)
    conservation.append({'before':str(before),'after':str(after),'changed_existing_definitions':sorted(changed),'unchanged_existing_definitions':len(old)-len(changed),'added_definitions':sorted(set(new)-set(old))})
    compile(raw(after),str(after),'exec',dont_inherit=True,optimize=0)
draft_tree=ast.parse(raw(candidate['materializer_draft']['path']))
sources=next(ast.literal_eval(n.value) for n in draft_tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='SOURCES' for t in n.targets))
assert sources['source_root'][1] is sources['source_peer'][1] is None
assert pins[str(R/'rocq/AguaLArenaPoolCopy0Loop.v')]=='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
details=dict(schema='persistent_string_promotion_recovery_root_source_review_details_v10',issuer='root',
             conservation=conservation,source_review_passed=True,
             direct_root_review=['new full11/null-session preservation branch and complete later_history',
               'exact retained historical source view and complete current694 recipe',
               'changed guard/outer/materializer functions and inert command template contract',
               'independent final source findings and declared fictional-test limits'],
             current_canonical_repaired_source_rehashed=True,actual_prepare_or_materialize_called=False,
             actual_runtime_payload_or_archive_read=False,compiler_executed=False,
             execution_authorization=False,proof_acceptance=False,full_port_complete=False)
save(H/'review-details.json',details);raw(H/'review-details.json');raw(__file__)
review=dict(schema='persistent_string_promotion_recovery_root_source_review_v10',issuer='root',
            recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),source_review_passed=True,
            blocking_findings=[],checked_files=dict(sorted(pins.items())),
            independent_source_review={'path':str(peer_path),'sha256':pins[str(peer_path)]},
            execution_authorization=False,proof_acceptance=False,full_port_complete=False)
out=C/'persistent-string-promotion-recovery-root-source-review-v10.json';save(out,review)
print(json.dumps({'root_review':{'path':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest()},
                  'checked_source_files':len(pins),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
