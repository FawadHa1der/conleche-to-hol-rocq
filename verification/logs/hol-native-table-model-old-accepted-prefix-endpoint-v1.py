"""Read-only exact20636 accepted artifact/queue binding; old61 annotation historical only.
The current13-native/48-terminal preservation gate is separately mandatory.
No FIFO contents, compiler, proof or parent actions.
"""
from pathlib import Path
import hashlib,json,subprocess,sys
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
assert len(sys.argv)==1
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
review=L/'hol-native-fresh-table-inputs-endpoint-review-v1.py';checkpoint=L/'hol-native-fresh-table-inputs-proof-attempt1-checkpoint.json'
assert sha(review)=='50cf0cfcbe7bb8e480f935a665ede233f63b8627205994759fa8bc82ae415004' and sha(checkpoint)=='2570e9c9b30e9c4f100504758f45327d30db04b8ffb44c0d7d8546091bfc231e'
r=subprocess.run([sys.executable,str(review),'--checkpoint',str(checkpoint),'--checkpoint-sha256',sha(checkpoint)],check=True,capture_output=True,text=True,timeout=240)
e=json.loads(r.stdout);accepted=L/'hol-native-fresh-table-inputs-endpoint-review-v1.json'
assert e==json.loads(accepted.read_text())
c=json.loads(checkpoint.read_text());current=Path(c['new_session_log']).read_bytes()
assert len(current)>=c['new_session_log_bytes'] and hashlib.sha256(current[:c['new_session_log_bytes']]).hexdigest()==c['new_session_log_sha256']
# The appended table proof request is checked independently against its actual receipt.
assert e['idle']['new_parent']==c['new_parent_identity'] and e['baseline_units']==434 and e['source_axioms']==3
historical=e.pop('retention')
e['historical_retention_annotation_not_reissued']=historical
e['retention']='Original61 observation is historical. Current gate authenticates13 exact native live/idle identities and preserves48 terminal Linux identities, separately reviewed after incident015c4c83.'
e['accepted_parent_birth_log_prefix_unchanged']=True
print(json.dumps(e,indent=2))
