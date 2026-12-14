"""Source clearance only for the finite failed-capture metadata checker."""
import ast,datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
A=E/'persistent-string-promotion-v13-initial-capture-failure-metadata-source-v1';checked={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.is_file()and not p.is_symlink();b=p.read_bytes();assert len(b)<=32*2**20
 sha=hashlib.sha256(b).hexdigest();assert h is None or h==sha,(str(p),sha,h)
 assert str(p)not in checked or checked[str(p)]==sha;checked[str(p)]=sha;return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
assert sys.flags.isolated and sys.dont_write_bytecode
peer=doc(A/'independent-v1/final-review.json','b1b93c68b24fe64024cfe8fb6fb9f5a1967a5b8713163ee8bc3981bd5aa491b0')
assert peer['source_review_passed']is True and peer['blocking_findings']==[]and peer['check_count']==37 and peer['prior_check_count']==67
assert peer['wholly_fictional_fixture_rows']==15714 and peer['actual_validator_invoked']is False
for k in ['all_other_source_AST_preserved','both_typed_exit_counterexamples_still_reject','eight_issuer_quiet_guard_counterexamples_old_accept_new_reject']:assert peer[k]is True
manifest=doc(A/'manifest.json','7acf769afee83ecc4dd6e99bcb9835b7775cfe6a9522b89c7e8bfae6d2317e43')
for p,h in manifest['files'].items():read(p,h)
doc(A/'freeze.json','ff17946349ddcd01ead7d689843398b54e82961557c50342005ec4df6528d34b')
for p,h in peer['checked_files'].items():read(p,h)
source=read(A/'validate_failure.draft03.py','4c449c03102a5d74ded4f2a7425dfe36f120fef8b5ada5e772b3acf1857eb0ac').decode();ast.parse(source)
inputs=doc(A/'INPUTS.json','1c59012d30c89c4378b044d3b3f4d108e968e5b4eebd631d49e69cfb8be0255e')
assert len(inputs['refs'])==25 and sum(v['bytes']for v in inputs['refs'].values())==41556304
assert all(Path(v['path']).is_relative_to(C)and v['bytes']<=16*2**20 and Path(v['path']).suffix in ['.py','.json','.jsonl']for v in inputs['refs'].values())
assert inputs['expected_session']==47763 and inputs['expected_exit_code']==1 and inputs['expected_input_count']==15714 and inputs['expected_input_bytes']==1879111469
assert len(inputs['absent_output_paths'])==4
assert 'text.replace(needle,"result[\'exit_code\'] == 1")'in source
assert "issuer_args['cmd']==shlex.join(expected_issuer_argv)"in source
assert "quiet['root_control_file_writes_only_during_capture']is True"in source
assert "type(receipt['result']['exit_code'])is int"in source
assert "for key in FALSE_KEYS:need(quiet[key]is False"in source
assert "'actual_full_preparation_accepted':False"in source and "'current_physical_identity_accepted':False"in source
assert "'physical_payload_reread_performed':False"in source
read(Path(__file__))
record={'schema':'promotion_v13_initial_capture_failure_validator_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':dict(sorted(checked.items())),'source':ref(A/'validate_failure.draft03.py'),'independent_source_review':ref(A/'independent-v1/final-review.json'),'source_review_passed':True,'blocking_findings':[],'finite_metadata_files':25,'finite_metadata_bytes':41556304,'only_terminal_exit_predicate_changed_in_eight_fixed_collection_helpers':True,'failure_only_no_preparation_or_current_identity_acceptance':True,'actual_validator_invoked_by_this_source_review':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=C/'persistent-string-promotion-v13-initial-capture-failure-validator-root-source-review-v1.json'
with p.open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'root_source_review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checked_files':len(checked),'full_port_complete':False},sort_keys=True))
