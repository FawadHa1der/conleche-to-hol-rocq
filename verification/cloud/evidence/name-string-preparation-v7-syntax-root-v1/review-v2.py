import datetime,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';A=E/'name-string-preparation-v7-syntax-candidate-v1';I=E/'name-string-preparation-v7-syntax-independent-v1';checked={};HERE=Path(__file__).resolve().parent
def raw(p,h=None):
 p=Path(p);s=p.lstat();assert p.resolve()==p and stat.S_ISREG(s.st_mode) and s.st_nlink==1 and s.st_size<16*2**20
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or h==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
peer=doc(I/'observations.json','cfa62f8bf61fdc790813f612e8c1dc7f9dda532aebcdfab57daf8269058f1f43');assert peer['source_only_review_passed'] is True and peer['compiler_checked'] is peer['proof_acceptance'] is peer['full_port_complete'] is False and len(peer['findings'])==4 and all(type(x) is str for x in peer['findings']) and peer['checks']['count']==51
for path,h in [(A/'manifest.json','54053daebb9f00f1f95520428278de0fa5bc97970978784cce8cc5935a68a8b5'),(I/'manifest.json','0543cad0db44d96764c013933c61afb940aad08b707498a494d611dab1c7ac6a')]:
 m=doc(path,h)
 for p,row in m['files'].items():assert len(raw(p,row['sha256']))==row['bytes']
raw(A/'freeze.json','f8f4e89bf5feb503fe58c9a2230005dd04c4bda571a1d1df9a4f1747bd7f1f3c');raw(I/'freeze.json','36a2d1ef29230a4810821bbbd501a62f8843c9beaffbfc3f4cc2f83f7c68d109')
p=R/'rocq/AguaLArenaNameStringPromotionPreparation.v';before=raw(p,'a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e');candidate=raw(A/p.name,'ce2fa82a44048cf90fb3a6ce463321bcea5db737f8f5c8d7e570c7a67afae4d7')
assert len(before)==7414 and len(candidate)==7415 and candidate==before[:6334]+b']'+before[6334:] and before[6334:6335]==b'.'
assert before[:6334].count(b'\n')==120 and before.rfind(b'Proof.',0,6334)>before.rfind(b'Qed.',0,6334)
assert candidate.splitlines()[120].count(b'[')==candidate.splitlines()[120].count(b']')==12
raw(HERE/'review.py');raw(HERE/'attempt01-tool-return.json');raw(HERE/'derivation-v2.json');raw(Path(__file__).resolve());v={'schema':'name_string_preparation_v7_syntax_root_source_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':checked,'candidate':{'path':str(A/p.name),'sha256':checked[str(A/p.name)]},'independent_review':{'path':str(I/'observations.json'),'sha256':checked[str(I/'observations.json')]},'exact_one_closing_bracket_inserted':True,'insertion_byte_offset':6334,'source_line':121,'every_other_byte_unchanged':True,'canonical_modified':False,'compiler_checked':False,'promotion_requires_preserved_failed_generation_and_fresh_replay':True,'proof_acceptance':False,'full_port_complete':False}
out=C/'name-string-preparation-v7-syntax-root-source-review-v1.json';b=(json.dumps(v,sort_keys=True,indent=2)+'\n').encode();out.open('xb').write(b);print(json.dumps({'review':str(out),'sha256':hashlib.sha256(b).hexdigest(),'checked_files':len(checked),'full_port_complete':False}))
