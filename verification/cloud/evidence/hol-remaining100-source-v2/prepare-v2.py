"""Additive V2 correction; preserve every frozen V1 byte and peer diagnosis."""
import hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[4];C=ROOT/'verification/cloud';HERE=Path(__file__).parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
freeze=json.loads((C/'evidence/hol-remaining100-source-v1/freeze.json').read_text())
oldpins={**freeze['pins'],
 'verification/cloud/hol-remaining100-independent-source-review-v1.json':'f2aa686526eb29f921e4ee152678ad919e4f389470a9c7bb5a7ce15a009c56f1',
 'verification/cloud/evidence/hol-remaining100-independent-source-v1/manifest.json':'d6f3153b934d15b0ecb97199c585b229689f4cc7036ce90a70dbaa04af4e67c0'}
for name,digest in oldpins.items():assert sha(ROOT/name)==digest
for stem in ['hol_remaining100_snapshot','hol_remaining100_evidence','rebuild_hol_remaining100','review_hol_remaining100','test_hol_remaining100']:
 text=(C/(stem+'_v1.py')).read_text()
 for module in ['hol_remaining100_snapshot','hol_remaining100_evidence','rebuild_hol_remaining100','review_hol_remaining100','test_hol_remaining100']:
  text=text.replace(module+'_v1',module+'_v2')
 text=text.replace('remaining100-linux-plan-v1.json','remaining100-linux-plan-v2.json')
 with (C/(stem+'_v2.py')).open('x')as f:f.write(text)
with (HERE/'preserved-v1-pins.json').open('x')as f:json.dump(oldpins,f,indent=2,sort_keys=True);f.write('\n')
