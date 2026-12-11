"""Root verification of independently collected boundary terminal and complete output metadata."""
import argparse,ast,datetime,hashlib,json,math,shlex,stat
p=argparse.ArgumentParser();p.add_argument("--collection-sha256",required=True);p.add_argument("--outcome-sha256",required=True);p.add_argument("--capsule-sha256",required=True);args=p.parse_args()
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-boundary-review-source-v6';O=E/'persistent-string-promotion-final-boundary-review-root-launch-v8';A=E/'persistent-string-promotion-final-boundary-review-v8';checked={}
def raw(p,d=None):
    p=Path(p);assert p.stat().st_size<=(128*2**20 if p == A/'physical-capture.json' else 64*2**20);b=p.read_bytes();s=hashlib.sha256(b).hexdigest();assert d is None or s==d,(str(p),s,d);checked[str(p)]=s;return b
def doc(p,d=None):return json.loads(raw(p,d))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def same(a,b):return json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False)
def save(p,v):
    b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();p.open('xb').write(b);return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
collection=doc(O/'tool-terminal-collection.json',args.collection_sha256)
outcome=doc(A/'outcome.json',args.outcome_sha256)
capsulep=C/'persistent-string-promotion-final-boundary-review-root-capsule-v8.json';capsule=doc(capsulep,args.capsule_sha256)
template=doc(H/'command-template.json','f37be26c1d2402619bf1833cba26ccbfcd380203ca2d4009c055ec3c358b983b');argv=list(template['argv']);assert len(argv)==9 and argv[-1]is None;argv[-1]=checked[str(capsulep)]
post=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py';b=raw(post,'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3');names=set('require canon same strict_json integer utc no_acceptance validate_collection'.split());nodes=[n for n in ast.parse(b).body if isinstance(n,ast.FunctionDef)and n.name in names];assert {n.name for n in nodes}==names
ns={'ROOT':str(R),'json':json,'math':math,'datetime':datetime,'shlex':shlex};exec(compile(ast.Module(body=nodes,type_ignores=[]),str(post),'exec'),ns)
assert collection['schema']=='persistent_string_promotion_final_boundary_review_actual_tool_terminal_collection_v1';adapted=dict(collection);adapted['schema']='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1';ns['validate_collection'](adapted,argv,outcome)
assert same(collection['start'],doc(O/'start.json'))
for n,poll in enumerate(collection['collections'],1):assert same(poll,doc(O/('poll-%03d.json'%n)))
assert same(collection['start']['arguments'],doc(O/'command-request.json')['arguments'])
contract=doc(H/'terminal-collection-contract.json','da2dc3478eee9c217bc03935b623a7c7512bb4204a9fe1cf960e88dd859fed3f');assert set(outcome)==set(contract['successful_outcome_fields'])and set(outcome['files'])==set(contract['successful_file_keys'])
assert outcome['status']==contract['successful_status'] and outcome['error']is None and outcome['traceback']is None and outcome['reviewer']=='v8_materializer_peer'
for k in ('full_production_prepare_replayed','actual_preparation_and_scan_terminals_verified','two_complete_independent_reads','headroom_admitted_for_review_only'):assert outcome[k]is True
for k in ('gate_issued','command_child_spawned','compiler_launch_authorized','proof_acceptance','full_port_complete'):assert outcome[k]is False
assert outcome['capsule']==ref(capsulep) and outcome['source']==capsule['source']
for value in outcome['files'].values():raw(value['path'],value['sha256'])
report=doc(A/'independent-final-boundary-review.json');physical=doc(A/'physical-capture.json');result=doc(A/'review-result.json')
pins={**capsule['input_refs'],str(capsulep):checked[str(capsulep)]}
selection=doc(O/'capsule-metadata-selection.json');assert selection['capsule']==ref(capsulep)
expected_count=selection['input_count_without_capsule_report']+1;expected_bytes=selection['stat_bytes_without_capsule_report']+len(raw(capsulep));assert expected_count==len(pins)
assert len(report)==19 and report['schema']=='persistent_string_promotion_v7_independent_final_boundary_review_v1' and same(report['checked_files'],pins)
assert report['actual_boundary_review_passed']is True and report['blocking_findings']==[] and report['final_root_absence']==capsule['final_absence']
for k in ('all_jobs_since_disposition_listed','all_command_receipts_listed','complete_leader_and_control_union_verified','raw_absence_reparsed','failed_generations_preserved_and_unusable'):assert report[k]is True
for k in ('compiler_launch_authorized','proof_acceptance','full_port_complete'):assert report[k]is False and physical[k]is False and result[k]is False
assert same(physical['input_refs'],pins)and type(physical['file_count'])is int and physical['file_count']==len(pins)==expected_count
assert set(physical['leaf_identities'])==set(physical['first_reads'])==set(physical['second_reads'])==set(pins)
assert physical['two_complete_independently_opened_reads']is True and physical['second_read_bytes_equal_retained_first_read']is True and physical['physical_canonical_identity_observed']is True and physical['archive_decoded']is False
total=0
for path,d in pins.items():
    identity=physical['leaf_identities'][path];assert stat.S_ISREG(identity['mode'])and identity['nlink']==1 and type(identity['size'])is int and identity['size']<=256*2**20;total+=identity['size']
    expected_parents={str(p):physical['parent_identities'][str(p)]for p in Path(path).parents}
    for rows in (physical['first_reads'],physical['second_reads']):
        row=rows[path];assert row['path']==path and row['expected_sha256']==row['observed_sha256']==d and row['completed']is True and row['error']is None and row['cleanup_error']is None
        assert type(row['bytes_observed'])is int and row['bytes_observed']==identity['size']
        for k in ('before_identity','opened_identity','after_fd_identity','after_identity'):assert same(row[k],identity)
        for k in ('parents_before','parents_after'):assert same(row[k],expected_parents)
closure=physical['final_identity_closure'];assert closure['completed']is True and closure['error']is None and same(closure['leaf_identities'],physical['leaf_identities'])and same(closure['parent_identities'],physical['parent_identities'])
assert total==physical['total_bytes']==result['complete_checked_bytes']==expected_bytes and result['complete_checked_file_count']==expected_count
prepared=doc(capsule['original_preparation']['path'],capsule['original_preparation']['sha256'])
for k in ('leaders','required_absent_pids','post_disposition_sessions'):assert same(result[k],prepared[k])
assert report['post_disposition_history']==prepared['history_ref'] and report['root_auditor_disposition']==prepared['history']['root_disposition']
times=[capsule['recorded_utc'],outcome['started_utc'],report['recorded_utc'],outcome['finished_utc'],collection['recorded_utc']];assert all(ns['utc'](a)<=ns['utc'](b)for a,b in zip(times,times[1:]))
raw(Path(__file__))
diagnostic={'schema':'persistent_string_promotion_final_boundary_root_terminal_verification_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':dict(sorted(checked.items())),'actual_tool_session':collection['session_id'],'actual_tool_terminal_exit_code':0,'complete_physical_journals_and_outputs_checked':True,'input_count':len(pins),'input_bytes_per_pass':total,'another_physical_payload_reread_performed_by_root_metadata_helper':False,'proof_acceptance':False,'full_port_complete':False};save(O/'terminal-verification.json',diagnostic)
record={'schema':'persistent_string_promotion_final_boundary_root_terminal_acceptance_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'capsule':ref(capsulep),'independent_boundary_review':ref(A/'independent-final-boundary-review.json'),'tool_terminal_collection':ref(O/'tool-terminal-collection.json'),'actual_tool_terminal_reviewed':True,'actual_boundary_terminal_accepted':True,'proof_acceptance':False,'full_port_complete':False};assert len(record)==10
accepted=save(C/'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v8.json',record)
print(json.dumps({'acceptance':accepted,'independent_review':record['independent_boundary_review'],'input_count':len(pins),'input_bytes_per_pass':total,'actual_session':collection['session_id'],'full_port_complete':False}))
