"""Read only five finite repository source/metadata files; follow no descriptors."""
import ast
import hashlib
import json
import pathlib
import re
import stat

ROOT=pathlib.Path(__file__).resolve().parents[4]
CLOUD=ROOT/'verification/cloud'
OUT=pathlib.Path(__file__).resolve().parent
PINS={
 'evidence/hol-completed-audit-failed-observation-v1/observation.json':'4add016bf03cfc8b30bd0864ff3e45763800eddb1863fa50d27b18361a3aa921',
 'evidence/hol-completed-audit-failed-observation-v1/inventory.json':'79c63de0d86292bfcf0ac541b624179adf578ca742734ca98e23cf8fdf13760d',
 'evidence/hol-completed-audit-failed-observation-v1/tool-collection.json':'924b76a83360fbad8dd410b6f2aef9c36d6da10bd0f76f3fecb059fec448fb4c',
 'evidence/hol-remaining100-completed-audit-outer-v2/post-terminal-group-absence.json':'f72df05abd98350b520b1966655d4b2abf9ebe42dbd78845c2c33e623193d9ad',
 'evidence/launch-persistent-string-promotion-actual-v6.py':'15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42'}
def strict(raw):
    def obj(pairs):
        out={}
        for k,v in pairs:
            if k in out:raise ValueError('duplicate key')
            out[k]=v
        return out
    def bad(value):raise ValueError('nonfinite JSON')
    return json.loads(raw,object_pairs_hook=obj,parse_constant=bad)
def same(a,b):
    if type(a) is not type(b):return False
    if isinstance(a,dict):return a.keys()==b.keys() and all(same(a[k],b[k]) for k in a)
    if isinstance(a,list):return len(a)==len(b) and all(same(x,y) for x,y in zip(a,b))
    return a==b
raws={}
for rel,digest in PINS.items():
    raw=(CLOUD/rel).read_bytes();assert hashlib.sha256(raw).hexdigest()==digest
    raws[rel]=raw
obs=strict(raws['evidence/hol-completed-audit-failed-observation-v1/observation.json'])
inv=strict(raws['evidence/hol-completed-audit-failed-observation-v1/inventory.json'])
absence=strict(raws['evidence/hol-remaining100-completed-audit-outer-v2/post-terminal-group-absence.json'])
assert obs['session_id']==82422 and type(obs['tool_exit_code']) is int and obs['tool_exit_code']==1
assert obs['new82422_terminal_collected'] is True and obs['original42729_terminal_still_lost'] is True
assert obs['auditor_reached'] is False and obs['accepted_HOL_replay_units_unchanged']==242
assert obs['all_inputs_and_membership_reread_unchanged'] is True
assert obs['declared_input_count']==794 and len(obs['controls'])==len(set(obs['controls']))==795
assert len(obs['roots'])==4 and obs['root_count']==4
assert obs['whole_generation_preservation_complete'] is False
assert obs['usable_as_origin'] is False and obs['proof_acceptance'] is False and obs['full_port_complete'] is False
assert len(inv)==obs['member_count']==819
paths=[r['path'] for r in inv.values()]
assert len(set(paths))==819 and set(obs['controls'])<=set(paths)
assert all(pathlib.PurePosixPath(p).is_absolute() for p in paths)
assert not any(pathlib.PurePosixPath(p).name=='.env' or pathlib.PurePosixPath(p).suffix=='.env' for p in paths)
for label,root in obs['roots'].items():
    assert inv[label]['path']==root and inv[label]['kind']=='directory'
for name,row in inv.items():
    for key in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'):
        assert type(row[key]) is int and row[key]>=0
    if row['kind']=='file':
        assert stat.S_ISREG(row['mode']) and row['nlink']==1 and re.fullmatch('[0-9a-f]{64}',row['sha256'])
    else:assert row['kind']=='directory' and stat.S_ISDIR(row['mode'])
    if name.startswith('controls/'):
        assert name=='controls/'+row['path'].lstrip('/') and row['path'] in obs['controls']
    else:
        label,sep,suffix=name.partition('/')
        assert label in obs['roots'] and row['path']==obs['roots'][label]+('/'+suffix if sep else '')
assert sum(r['kind']=='file' for r in inv.values())==814==obs['file_count']
assert sum(r['size'] for r in inv.values() if r['kind']=='file')==584261704==obs['file_bytes']

# Only these reviewed pure functions are evaluated. scan_groups/main/imports are excluded.
names={'require','integer','parse_proc_stat','validate_leader','validate_absence'}
tree=ast.parse(raws['evidence/launch-persistent-string-promotion-actual-v6.py'])
nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in names]
assert {n.name for n in nodes}==names
namespace={'re':re,'same_json':same}
exec(compile(ast.Module(body=nodes,type_ignores=[]),'reviewed-pure-absence-functions','exec'),namespace)
assert len(absence['leaders'])==len(absence['groups'])==231
assert absence['groups']==sorted({r['pgrp'] for r in absence['leaders']})
assert len({r['pid'] for r in absence['leaders']})==231
namespace['validate_absence'](absence,absence['leaders'],28)
assert set(absence['all_known_launcher_pids']).isdisjoint({r['pid'] for r in absence['observations']})
assert len(absence['all_known_launcher_pids'])==10
assert absence['proof_acceptance'] is False and absence['full_port_complete'] is False
for rel,raw in raws.items():assert (CLOUD/rel).read_bytes()==raw
report={'schema':'failed_audit_preserver_independent_retained_metadata_check_v1',
 'status':'finite_retained_metadata_consistent','source_inputs':PINS,'all_inputs_reread_unchanged':True,
 'member_count':819,'regular_single_link_files':814,'directories':5,'file_bytes':584261704,
 'root_count':4,'declared_inputs':794,'controls':795,'all_controls_represented':True,
 'absence_leader_group_count':231,'raw_observations_reparsed':28,'known_control_pids_absent':10,
 'metadata_no_env_filename_or_suffix':True,'original_descriptors_dereferenced':False,
 'live_process_or_resource_read':False,'actual_preservation_executed':False,
 'whole_generation_preservation_complete':False,'proof_acceptance':False,'full_port_complete':False}
with (OUT/'retained-metadata-results.json').open('x') as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({k:report[k] for k in ('status','member_count','file_bytes','root_count','declared_inputs','controls',
 'absence_leader_group_count','raw_observations_reparsed','known_control_pids_absent','actual_preservation_executed')}))
