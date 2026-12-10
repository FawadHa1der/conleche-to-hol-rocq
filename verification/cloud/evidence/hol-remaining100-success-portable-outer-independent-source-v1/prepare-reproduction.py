"""Finite source/metadata rehash and output-only adaptation; no operational execution."""
import ast
import hashlib
import json
import stat
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq')
C=R/'verification/cloud'
E=C/'evidence'
H=E/'hol-remaining100-success-portable-outer-source-v1'
P=E/'hol-remaining100-success-portable-outer-independent-source-v1'

def sha(b):return hashlib.sha256(b).hexdigest()
def checked(p,d):
    p=Path(p);s=p.lstat()
    assert p.is_absolute() and str(p)==str(p.resolve(strict=True))
    assert stat.S_ISREG(s.st_mode) and s.st_size<2*1024*1024
    b=p.read_bytes();assert sha(b)==d,(str(p),sha(b),d)
    return b
def save(name,v):
    with (P/name).open('x') as f:json.dump(v,f,indent=2,sort_keys=True);f.write('\n')

controls={
    str(C/'hol-remaining100-success-portable-outer-source-candidate-v1.json'):'1c5930e197e377722af0360f1f480f7cf85c9b850e81cdb2962bb88fc0e1d0ab',
    str(H/'manifest.json'):'fa93a9abbc625280eee35fc3ea6378913bc9081c032a67d208f42efb5f31777b',
    str(H/'freeze.json'):'8604b1bb5fc82fb6bbd11342253411d85c3be13f7b75d958189065b4a3229c8f',
    str(E/'hol-remaining100-success-portable-outer-source-freeze-collection-v1.json'):'bf50c71c27b057f3777b0a62d2980c7bdfd092b2514ead81550a90c80c7e5df1',
}
retained={p:checked(p,d) for p,d in controls.items()}
manifest=json.loads(retained[str(H/'manifest.json')]);pins=manifest['checked_files']
assert len(pins)==manifest['file_count']==53
assert manifest['actual_decoder_outer_archive_process_resource_or_lock_calls'] is False
assert manifest['proof_acceptance'] is manifest['full_port_complete'] is False
source_prefixes=(
    str(H)+'/',
    str(E/'hol-remaining100-success-portable-source-v1')+'/',
    str(E/'hol-remaining100-success-portable-source-v2')+'/',
    str(E/'hol-remaining100-success-portable-independent-source-v2')+'/',
    str(E/'hol-remaining100-success-preservation-outer-source-v2')+'/',
    str(E/'hol-remaining100-success-preservation-source-v1')+'/',
)
authorized_metadata={str(E/'hol-remaining100-success-portable-binding-v1'/n) for n in (
    'root-bindings.json','root-concrete-recipe.json','root-materialization-observation.json','historical-history.json')}
allowed_singletons={str(C/n) for n in (
    'linux_job.py','hol-remaining100-success-portable-independent-source-review-v2.json',
    'hol-remaining100-success-portable-root-source-review-v2.json','hol-remaining100-success-portable-source-candidate-v2.json')}
allowed_singletons.update(str(E/n) for n in ('guard-hol-remaining100-completed-audit-v3.py',
    'hol-remaining100-success-portable-independent-source-freeze-collection-v2.json'))
for p,d in pins.items():
    assert p in authorized_metadata or p in allowed_singletons or p.startswith(source_prefixes),p
    retained[p]=checked(p,d)
assert sum(len(retained[p]) for p in pins)==manifest['file_bytes']==502460
candidate=json.loads(retained[str(C/'hol-remaining100-success-portable-outer-source-candidate-v1.json')])
freeze=json.loads(retained[str(H/'freeze.json')])
for value in (candidate,freeze):
    assert value['proof_acceptance'] is value['full_port_complete'] is value['execution_authorization'] is False
    assert value['source_test_count']==92
assert candidate['ready'] is False
assert candidate['outer']==freeze['source']=={'path':str(H/'launcher.py'),'sha256':'dfd0c858460f8e733dcf13953a931dbe94e0fb1e6768116646aee34c11dce0f0'}
assert candidate['exact_input_count']==20 and candidate['exact_output_count']==5
assert candidate['historical_leaders']==235 and candidate['historical_controls']==18
assert candidate['historical_record_is_live_absence'] is False
for name in ('independent_source_review','root_source_review','actual_command_request','actual_output_parts','actual_root_activation','actual_session','actual_terminal_collection'):
    assert candidate[name] is None,name

jobs=[
    ('test-history-final-pure.py',"(H/'history-final-pure-results.json')",'history-final-pure-results.json',37),
    ('test-inherited-final-pure.py',"(H.parent/'hol-remaining100-success-portable-outer-source-v1/inherited-final-pure-results.json')",'inherited-final-pure-results.json',35),
    ('test-boundary-final-pure.py',"(H/'boundary-final-pure-results.json')",'boundary-final-pure-results.json',20),
]
adaptations=[]
for name,old,out,count in jobs:
    b=retained[str(H/name)];s=b.decode();new=f"Path({str(P/out)!r})"
    assert s.count(old)==1
    original_tree=ast.parse(s)
    assert isinstance(original_tree,ast.Module)
    adapted=s.replace(old,new)
    assert adapted.replace(new,old)==s
    ast.parse(adapted)
    with (P/name).open('x') as f:f.write(adapted)
    adaptations.append({'source':{'path':str(H/name),'sha256':sha(b)},
        'adapted':{'path':str(P/name),'sha256':sha(adapted.encode())},
        'only_replaced_expression':old,'replacement_expression':new,'replacement_count':1,
        'expected_cases':count,'result_path':str(P/out)})
save('reproduction-adaptations.json',{'schema':'hol_success_portable_outer_peer_reproduction_adaptations_v1',
    'adaptations':adaptations,'source_logic_unchanged':True,'actual_operational_execution':False,
    'proof_acceptance':False,'full_port_complete':False})
allpins={**controls,**pins}
for p,d in allpins.items():checked(p,d)
save('source-whitelist-verification.json',{'schema':'hol_success_portable_outer_peer_source_whitelist_v1',
    'checked_files':allpins,'checked_file_count':len(allpins),'author_whitelist_count':53,
    'runtime_map_dereferences':False,'bounded_source_and_authorized_metadata_only':True,
    'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'rehash_count':len(allpins),'author_whitelist_count':53,'output_only_adaptations':3,
    'operational_execution':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
