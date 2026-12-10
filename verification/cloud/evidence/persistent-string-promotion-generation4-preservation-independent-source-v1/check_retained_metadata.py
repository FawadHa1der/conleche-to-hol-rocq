"""Independent finite failure-metadata census. No payload, archive or live process reads."""
import collections,hashlib,json,re,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent
checked={};observed_bytes=0
def read(path,digest,expected_bytes=None):
    global observed_bytes
    p=Path(path);s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve(strict=True)==p and 0<=s.st_size<=64*2**20
    assert expected_bytes is None or s.st_size==expected_bytes
    raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==digest,str(p);assert p.lstat()==s
    checked[str(p)]=digest;observed_bytes+=len(raw);return raw
def doc(path,digest,expected_bytes=None):return json.loads(read(path,digest,expected_bytes))
root=doc(C/'persistent-string-promotion-v4-failure-root-metadata-disposition-v1.json','2bdb3f82886e4c18636a9c2da751b88e1aa78e24dd35dcde7a1e7e76d86eb318')
census=doc(E/'persistent-string-promotion-generation4-preservation-source-v1/metadata-census.json','81eaf472861597f04e1d1d409d8c3bf207665f84086fbee699251659ab7e8f80')
clar=doc(C/'persistent-string-promotion-v4-failure-root-metadata-clarification-v1.json','fd6562a9e19394f5da1eafb2ca149e58bf8899bd3a64d484db1a556aeb7f1362')
assert root['issuer']==clar['issuer']=='root'and root['proof_acceptance']is clar['proof_acceptance']is False
assert root['full_port_complete']is clar['full_port_complete']is False
retained={p:read(v['path'],v['sha256'],v['bytes'])for p,v in root['retained_copies'].items()}
assert len(retained)==130
receipt_rows=[]
for item in census['commands']:
    original=item['path'];copy=root['retained_copies'][original];assert copy['sha256']==item['sha256']
    value=json.loads(retained[original]);assert value['leader']==item['leader']and value['status']==item['status']and type(value['exit_code'])is int and value['exit_code']==item['exit_code']
    assert value['proof_acceptance']is False and value['full_port_complete']is False
    leader=value['leader'];assert set(leader)==set('pid pgrp ppid rss_bytes start_ticks state'.split())and all(type(leader[k])is int for k in ('pid','pgrp','ppid','rss_bytes','start_ticks'))
    assert leader['pid']==leader['pgrp']and leader['pid']>0 and leader['start_ticks']>0
    receipt_rows.append((original,copy['sha256'],value))
assert len(receipt_rows)==113 and len({p for p,h,v in receipt_rows})==113
counts=collections.Counter(v['status']for p,h,v in receipt_rows)
assert counts=={'command_failed':1,'command_passed_not_proof_accepted':112}
assert sum(v['exit_code']==0 for p,h,v in receipt_rows)==112 and sum(v['exit_code']==1 for p,h,v in receipt_rows)==1
assert {v['leader']['ppid']for p,h,v in receipt_rows}=={81694}
assert [v['leader']for p,h,v in receipt_rows]==census['new_leaders']
markers={}
for p,v in census['observed_metadata'].items():
    if p.startswith('/workspace/.proof-native/linux-persistent-string-promotion-v4/compiled/')and p.endswith('.json'):
        marker=doc(p,v['sha256'],v['bytes']);assert marker['proof_acceptance']is False and marker['full_port_complete']is False
        assert marker['module']==Path(p).stem and marker['module']not in markers;markers[marker['module']]=marker
assert len(markers)==687
marker_counts=collections.Counter(m['kind']for m in markers.values());assert marker_counts=={'compiled':110,'reused_partial_certificate':577}==census['markers']
receipt_map={p:(h,v)for p,h,v in receipt_rows}
for marker in markers.values():
    if marker['kind']=='compiled':
        h,value=receipt_map[marker['receipt']];assert h==marker['receipt_sha256']and value['exit_code']==0
assert len({m['receipt']for m in markers.values()if m['kind']=='compiled'})==110
prior=census['prior_leaders'];new=census['new_leaders'];assert len(prior)==236 and len(new)==113
assert len({(v['pid'],v['start_ticks'])for v in prior+new})==349
canonical=lambda value:json.dumps(value,sort_keys=True,separators=(',',':'))
assert {canonical(v)for v in census['derived_leaders']}=={canonical(v)for v in prior+new}
assert len(census['derived_leaders'])==349
ancestry=census['launcher_observed_ancestry'];assert [x['pid']for x in ancestry]==[81691,81690,81689,81687,599]
for row in ancestry:
    raw=row['raw_stat'];pid,rest=raw.split(' (',1);after=rest.rsplit(') ',1)[1].split()
    assert (int(pid),after[0],int(after[1]),int(after[2]),int(after[19]))==(row['pid'],row['state'],row['ppid'],row['pgrp'],row['start_ticks'])
assert all(a['ppid']==b['pid']for a,b in zip(ancestry,ancestry[1:]))
controls=sorted(set(census['prior_controls'])|{v['pid']for v in ancestry[:-1]}|{81694})
assert len(census['prior_controls'])==20 and len(controls)==25 and controls==clar['required_control_pids']and 599 not in controls
assert clar['required_historical_leader_count']==349 and clar['required_control_count']==25
assert clar['correct_compile_markers']==687 and clar['correct_fresh_compile_markers']==110 and clar['correct_reused_partial_certificate_markers']==577
collection_path=str(E/'persistent-string-promotion-gate-materialization-root-launch-v1/guard-tool-terminal-collection.json')
outcome_path=str(E/'persistent-string-promotion-actual-launch-v4/outer-outcome.json')
collection=json.loads(retained[collection_path]);outcome=json.loads(retained[outcome_path]);calls=[collection['start'],*collection['collections']]
assert len(calls)==4 and collection['session_id']==35992 and type(calls[-1]['tool_result']['exit_code'])is int and calls[-1]['tool_result']['exit_code']==1
assert all(collection[k]==calls[-1][k]for k in ('tool','arguments','tool_result'))
stdout=''.join(x['tool_result']['output']for x in calls);parsed=json.loads(stdout)
order='schema started_utc finished_utc status outer_exit_code producer_exit_code outer_log command_argv expected_request_sha256 root_gate_path root_gate_sha256 proof_acceptance full_port_complete'.split()
assert set(parsed)==set(outcome)==set(order)and parsed==outcome and stdout==json.dumps({k:outcome[k]for k in order},allow_nan=False)+'\n'
assert outcome['status']=='producer_failed'and outcome['outer_exit_code']==outcome['producer_exit_code']==1
assert outcome['root_gate_sha256']=='307a413960ba7deea3921d0dbb7e58af36ca9379bdb27fe5b5578f6dfe6d65a3'
log_ref=clar['preserved_log'];log=read(log_ref['path'],log_ref['sha256'],log_ref['bytes']).decode()
log_lines=[x for x in log.splitlines()if 'reused_partial_certificate' in x or 'compiled' in x]
assert len(log_lines)==687
result={'schema':'persistent_string_promotion_generation4_independent_retained_metadata_census_v1','scope':'Finite actual failure metadata only; not a preservation execution or current absence observation','checked_files':checked,'unique_checked_file_count':len(checked),'bytes_read_including_repeated_descriptors':observed_bytes,'retained_metadata_copy_count':130,'receipt_count':113,'receipt_status_counts':dict(counts),'marker_count':687,'marker_counts':dict(marker_counts),'required_leader_count':349,'required_control_count':25,'required_control_pids':controls,'full_terminal_call_count':4,'actual_terminal_session':35992,'actual_terminal_exit_code':1,'outer_outcome_key_order':order,'provisional23_control_census_preserved':True,'root_zero_reuse_typo_preserved_and_clarified':True,'source_review_passed':False,'whole_failed_generation_archive_created_or_read':False,'original_build_payload_read':False,'live_process_or_resource_scan_performed':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'independent-metadata-observation.json').open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({k:v for k,v in result.items()if k!='checked_files'},sort_keys=True))
