"""Root finite source-only review; never import or execute the request issuer."""
import ast,datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=E/'persistent-string-promotion-gate-materialization-root-launch-v6';H=E/'persistent-string-promotion-gate-materialization-root-post-source-v6/issuer-v6';checked={}
def read(p,d=None):
 p=Path(p);assert p.stat().st_size<=16*2**20;raw=p.read_bytes();s=hashlib.sha256(raw).hexdigest();assert d is None or s==d,(str(p),d,s);assert str(p)not in checked or checked[str(p)]==s;checked[str(p)]=s;return raw
def doc(p,d=None):return json.loads(read(p,d))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
m=doc(H/'source-manifest.json','1a1de0ba3e4bb653237526340e67b37cc5dd117a877adcbade568a3d2f6f91c8');assert len(m['files'])==19
for p,d in m['files'].items():read(p,d)
f=doc(H/'source-freeze.json','a2f007ee498450ffa7bbe94b5f4c43a2b4e8744a48f7dec9c57b07e0420649ae');assert f['source_manifest']==ref(H/'source-manifest.json')and f['author_source_check_count']==79
peerp=C/'persistent-string-promotion-gate-materialization-issuer-independent-source-review-v6.json';peer=doc(peerp,'5f9bc38bb1a6d53cf8e9607851877f93118676076e621dc7ace7909bf939f644');assert peer['source_review_passed']is True and peer['blocking_findings']==[] and peer['independent_checks_passed']==80
for p,d in peer['checked_files'].items():read(p,d)
con=doc(O/'issue-source-conservation.json');old=read(E/'persistent-string-promotion-gate-materialization-root-launch-v5/issue-request.py','c2384ce7f9d089351aa90503365e0379d8b6215d34fcbf40ce1f97ec8918daba').decode();new=read(O/'issue-request.py','e854952a3bd9a894094eae69a5564e8bce5d011faf04e7701aeb9a3bf4ad0baf').decode()
rules=con['literal_substitutions'];assert len(rules)==14 and sum(x['count']for x in rules)==15
expected=old
for row in rules:
 assert set(row)=={'old','new','count'} and type(row['count'])is int and expected.count(row['old'])==row['count']
 assert type(row['old'])is type(row['new'])is str and row['old']!=row['new']
 expected=expected.replace(row['old'],row['new'])
assert ast.dump(ast.parse(expected),include_attributes=False)==ast.dump(ast.parse(new),include_attributes=False)
def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
assert defs(old)==defs(new) and set(defs(new))=={'doc','save','ref'}
def numerics(s):return [(type(n.value).__name__,n.value)for n in ast.walk(ast.parse(s))if isinstance(n,ast.Constant)and type(n.value)in(int,float,bool,type(None))]
assert numerics(old)==numerics(new)
assert [n for n in rules if n['old']=='3361ae194c096e688605d21829079f1056d663134830f6be52885636fb7b9cb1']==[{'old':'3361ae194c096e688605d21829079f1056d663134830f6be52885636fb7b9cb1','new':'b0855bf10f00e5787264921cbf4f040e18da320ae973ebc09008d8621c3b449a','count':1}]
for value in con['source_descriptors'].values():read(value['path'],value['sha256'])
accepted=doc(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json','b0855bf10f00e5787264921cbf4f040e18da320ae973ebc09008d8621c3b449a');assert accepted['actual_full_preparation_accepted']is True and type(accepted['actual_tool_terminal_exit_code'])is int and accepted['actual_tool_terminal_exit_code']==0
writer=doc(C/'persistent-string-promotion-gate-materialization-root-source-review-v3.json','8ade21c4ce0a0ca1e388a380dfdfb094e5630a64fcfe6acd125deddac2117157');assert writer['source_review_passed']is True and writer['blocking_findings']==[]
for value in(peer,accepted,writer):assert value['proof_acceptance']is value['full_port_complete']is False
read(Path(__file__).resolve())
record={'schema':'persistent_string_promotion_gate_materialization_issuer_root_source_review_v6','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':ref(O/'issue-request.py'),'checked_files':dict(sorted(checked.items())),'independent_review':ref(peerp),'three_definitions_byte_identical':True,'exact14_literal_rules_and15_occurrences_verified':True,'remaining_ast_and_numeric_limits_unchanged':True,'source_review_passed':True,'blocking_findings':[],'actual_writer_request_issued':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
raw=(json.dumps(record,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();out=C/'persistent-string-promotion-gate-materialization-issuer-root-source-review-v6.json';out.open('xb').write(raw);print(json.dumps({'root_review':{'path':str(out),'sha256':hashlib.sha256(raw).hexdigest()},'checked_files':len(checked),'source_review_passed':True,'full_port_complete':False}))
