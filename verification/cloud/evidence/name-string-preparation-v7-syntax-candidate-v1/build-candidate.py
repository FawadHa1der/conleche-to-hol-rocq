"""Emit a one-character proof-script syntax candidate; no Rocq execution."""
from pathlib import Path
import difflib,hashlib,json
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'name-string-preparation-v7-syntax-candidate-v1'
S=R/'rocq/AguaLArenaNameStringPromotionPreparation.v';N=Path('/workspace/.proof-native/linux-persistent-string-promotion-v7/AguaLArenaNameStringPromotionPreparation.v');L=N.parent/'evidence/20261211T065155-52d073415e364464aa95e3f3012abf8b/command.log'
sha=lambda b:hashlib.sha256(b).hexdigest()
source=S.read_bytes();native=N.read_bytes();log=L.read_bytes()
assert sha(source)==sha(native)=='a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e'
assert sha(log)=='80f0e8e653fe5fd4125b8e30ad168991090eb2a559b751404f1511223125c980'
lines=source.splitlines(keepends=True);old=lines[120]
assert old==b'   as[Locals[fuel[ready[saved[values[after[Fuel[Path[Bracket[Parent[Length[Values Memory]]]]]]]]]]].\n'
assert old.count(b'[')==12 and old.count(b']')==11
offset=sum(map(len,lines[:120]))+old.index(b'.')
assert source[offset:offset+2]==b'.\n'
candidate=source[:offset]+b']'+source[offset:]
assert len(candidate)==len(source)+1 and candidate[:offset]==source[:offset]and candidate[offset+1:]==source[offset:]
new=candidate.splitlines(keepends=True)[120]
assert new.count(b'[')==new.count(b']')==12
depth=0
for ch in new:
 if ch==ord('['):depth+=1
 elif ch==ord(']'):depth-=1
 assert depth>=0
assert depth==0
assert new.translate(None,b'[]')==old.translate(None,b'[]')
assert candidate[:source.index(b'Proof.\n intros Lookup Copy Alloc Pool Query Slices Stores Run.')] == source[:source.index(b'Proof.\n intros Lookup Copy Alloc Pool Query Slices Stores Run.')]
assert candidate.count(b'Proof.')==source.count(b'Proof.')and candidate.count(b'Qed.')==source.count(b'Qed.')
def save(name,b):
 with(H/name).open('xb')as f:f.write(b)
 return {'path':str(H/name),'sha256':sha(b),'bytes':len(b)}
refs={'before':save('before.v',source),'candidate':save('AguaLArenaNameStringPromotionPreparation.v',candidate),'failed_log':save('failed-command.log',log)}
diff=''.join(difflib.unified_diff(source.decode().splitlines(keepends=True),candidate.decode().splitlines(keepends=True),fromfile='before/AguaLArenaNameStringPromotionPreparation.v',tofile='candidate/AguaLArenaNameStringPromotionPreparation.v'))
refs['diff']=save('candidate.diff',diff.encode())
report={'schema':'name_string_preparation_v7_syntax_candidate_conservation_v1','source':{'path':str(S),'sha256':sha(source)},'failed_native_source':{'path':str(N),'sha256':sha(native)},'failed_log_source':{'path':str(L),'sha256':sha(log)},'outputs':refs,'change':{'line':121,'insertion_byte_offset':offset,'inserted_ascii':']','net_bytes':1,'old_open_brackets':12,'old_close_brackets':11,'new_open_brackets':12,'new_close_brackets':12,'all_other_bytes_identical':True},'conservation':{'imports_unchanged':True,'definitions_unchanged':True,'theorem_statements_unchanged':True,'other_proofs_unchanged':True,'all_identifier_tokens_unchanged':True,'print_assumptions_unchanged':True,'proof_terminators_unchanged':True},'limitation':'Static one-character bracket correction only. No Rocq parser/compiler/kernel execution. It addresses the observed syntax token; later proof obligations have not been checked by this candidate task.','canonical_modified':False,'native_failed_generation_modified':False,'failed_compiled_objects_reused':False,'proof_tools_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
ref=save('conservation.json',(json.dumps(report,sort_keys=True,indent=2)+'\n').encode())
print(json.dumps({'candidate':refs['candidate'],'diff':refs['diff'],'conservation':ref,'full_port_complete':False},sort_keys=True))
