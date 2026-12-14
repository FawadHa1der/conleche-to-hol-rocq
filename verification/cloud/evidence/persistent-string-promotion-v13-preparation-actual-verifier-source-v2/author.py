"""Finite source-only literal retarget; no verifier or capture invocation."""
import ast,copy,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=Path(__file__).parent
P=E/'persistent-string-promotion-v13-preparation-actual-verifier-retarget-plan-v2'
OLD=E/'persistent-string-promotion-v13-preparation-actual-verifier-source-v1'
checks=[];pins={}
def check(label,value):
 if not value:raise AssertionError(label)
 checks.append(label)
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p,h):
 b=p.read_bytes();check('authenticated '+str(p),sha(b)==h);pins[str(p)]=h;return b
def enc(x):return (json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def write(p,b):
 with p.open('xb')as f:f.write(b)
old=read(OLD/'verifier.draft02.py','fd55952c5cadab0c17c5a2a07a3cb162dbab505f56fca0394684a2e95c28e10d')
inv=json.loads(read(P/'independent-inventory-v1/inventory.json','89b136d7acde127118833bc524d579306ad16d10b02ec43e5e57f268b4c20448'))
read(P/'plan.json','03bda158576fb026dfb1d090d0ebabc2778135c42cc5d4c87739dca7765d4fd4')
issuerpath=C/'persistent-string-promotion-v13-capture-issuer-root-source-review-v2.json'
issuerhash='20d0a340f66204ccc07921821db78696e672ec73d8cd82e69fa1a46e79bc4a0b'
issuer=json.loads(read(issuerpath,issuerhash))
check('actual issuer root source-only',issuer['issuer']=='root' and issuer['source_review_passed']is True and issuer['blocking_findings']==[] and all(issuer[k]is False for k in ['execution_authorization','proof_acceptance','full_port_complete','actual_capture_performed','actual_request_issued','final_phase_budget_admitted']))
peer=issuer['independent_source_review'];peerobj=json.loads(read(Path(peer['path']),peer['sha256']))
check('issuer independent source review passes',peerobj['source_review_passed']is True and peerobj['blocking_findings']==[])
changes={};expected={};rows=copy.deepcopy(inv['fixed_pin_changes'])
for row in rows:
 if row['new']['path']is None:row['new']={'path':str(issuerpath),'sha256':issuerhash}
 for k in ['path','sha256']:
  a,b=row['old'][k],row['new'][k]
  check('consistent literal replacement '+a,a not in changes or changes[a]==b);changes[a]=b
for row in inv['non_FIXED_relative_path_literal_changes']:
 changes[row['old']]=row['new'];expected[row['old']]=row['AST_literal_count']
for row in inv['numeric_literal_changes']:
 changes[row['old']]=row['new'];expected[row['old']]=row['AST_literal_count']
changes.update({'complete15714 census':'complete15721 census','journal exact15714 rows':'journal exact15721 rows','complete15715 map adds exact history':'complete15722 map adds exact history','proposed_runtime_checked_files':'checked_files'})
for label in ['complete15714 census','journal exact15714 rows','complete15715 map adds exact history','proposed_runtime_checked_files']:expected[label]=1
tree=ast.parse(old);fixednode=next(n.value for n in tree.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='FIXED'for t in n.targets));oldfixed=ast.literal_eval(fixednode)
newfixed={changes.get(p,p):changes.get(h,h)for p,h in oldfixed.items()}
check('exact eighteen current FIXED leaves',len(oldfixed)==len(newfixed)==18)
check('exact five unchanged FIXED pairs',sum(newfixed.get(p)==h for p,h in oldfixed.items())==5)
for p,h in newfixed.items():read(Path(p),h)
check('issuer source joined',issuer['source']=={'path':str(E/'persistent-string-promotion-boundary-preparation-root-launch-v11/issue-request.py'),'sha256':'5cac0fe823ab1345f7a27df315d1d77719a7ab2b76edba64ae4de7a5d92eb93b'})
check('issuer root fixed source pins join',all(newfixed.get(p)==h for p,h in issuer['checked_files'].items())and len(issuer['checked_files'])==5)
check('capture root joins actual fixed pin',issuer['capture_root_source_review']=={'path':str(C/'persistent-string-promotion-boundary-preparation-root-source-review-v10.json'),'sha256':'be96850c3850a5c91b6bf8fa8e3a14902fa175f8cd78e0134679fde1de6ef5df'})
lines=old.splitlines(keepends=True);offsets=[0]
for line in lines:offsets.append(offsets[-1]+len(line))
edits=[];seen={}
for n in ast.walk(tree):
 if isinstance(n,ast.Constant)and type(n.value)in (str,int)and n.value in changes:
  a=offsets[n.lineno-1]+n.col_offset;b=offsets[n.end_lineno-1]+n.end_col_offset
  value=changes[n.value];replacement=repr(value).encode();edits.append((a,b,replacement,n.value,value));seen[n.value]=seen.get(n.value,0)+1
check('exact fifty-four literal edits',len(edits)==54)
for k,v in expected.items():check('expected occurrence count '+repr(k),seen.get(k)==v)
check('all replacements used',set(seen)==set(changes))
new=old
for a,b,replacement,_,_ in sorted(edits,reverse=True):new=new[:a]+replacement+new[b:]
expectedtree=copy.deepcopy(tree)
for n in ast.walk(expectedtree):
 if isinstance(n,ast.Constant)and type(n.value)in (str,int)and n.value in changes:n.value=changes[n.value]
check('AST exactly listed literal transformation',ast.dump(ast.parse(new))==ast.dump(expectedtree))
chunks=[];position=0
for a,b,replacement,_,_ in sorted(edits):chunks.extend([old[position:a],replacement]);position=b
chunks.append(old[position:]);check('every nonliteral source byte conserved',new==b''.join(chunks))
check('actual new fixed map exact',ast.literal_eval(next(n.value for n in ast.parse(new).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='FIXED'for t in n.targets)))==newfixed)
oldfunctions={n.name:ast.get_source_segment(old.decode(),n)for n in tree.body if isinstance(n,ast.FunctionDef)}
newfunctions={n.name:ast.get_source_segment(new.decode(),n)for n in ast.parse(new).body if isinstance(n,ast.FunctionDef)}
for name in ['descriptor','validate_parameters','metadata_domain']:check('unchanged function bytes '+name,oldfunctions[name]==newfunctions[name])
check('five function names conserved',set(oldfunctions)==set(newfunctions)and len(newfunctions)==5)
source=O/'verifier.draft01.py';write(source,new)
report={'schema':'promotion_v13_actual_verifier_retry_literal_conservation_v1','source':{'path':str(source),'sha256':sha(new),'bytes':len(new)},'old_source':{'path':str(OLD/'verifier.draft02.py'),'sha256':sha(old)},'literal_edits':[{'old':a,'new':b,'byte_start':x,'byte_end':y}for x,y,_,a,b in sorted(edits)],'literal_edit_count':len(edits),'all_other_source_bytes_unchanged':True,'exact_AST_delta_only':True,'checked_source_metadata':dict(sorted(pins.items())),'current_fixed_pins':newfixed,'check_count':len(checks),'checks':checks,'historical_plan_preserved':True,'actual_issuer_source_and_confirmer_copy_observed':True,'six_future_anchor_hashes_still_pending':True,'four_observed_lengths_still_pending':True,'future_sessions_polls_outcomes_not_invented':True,'filesystem_reader_implemented':False,'verifier_or_reader_or_consumer_executed':False,'actual_capture_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
write(O/'conservation.json',enc(report));print(json.dumps({'source_sha256':sha(new),'source_bytes':len(new),'conservation_sha256':sha(enc(report)),'literal_edits':len(edits),'checks':len(checks),'metadata_pins':len(pins),'filesystem_reader_implemented':False,'full_port_complete':False},sort_keys=True))
