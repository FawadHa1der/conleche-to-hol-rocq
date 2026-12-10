"""Correct only the supporting leader-list order from pinned receipt metadata."""
import copy, hashlib, json
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v5')
def read(path, sha):
    p=Path(path);assert p.name.endswith('.json')
    b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==sha
    return json.loads(b)
def save(name, value):
    b=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode();p=H/name
    with p.open('xb') as f:f.write(b)
    return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
binding=read(H/'boundary-bindings.draft.json','6d61028a536f0d37b55debaeea0c9010c6ee31fc03ab6e63940eca89ee80db58')
before=read(H/'history-selection.json','0bad1dcb4b6252a54688ba1bd6d2e1ef072e559c277a61c0cb7cf0b5750dce91')
summary=read(H/'selection-summary.json','7e9ee351b78b7e9711cc255f5aba75b9bbdc8f3c1a3b724a98d8de2def2ff9d9')
old=read(H.parent/'persistent-string-promotion-boundary-bindings-v9/preparation-result.json','d3e4a7386f7720d3cf6364558a5a5d69b215256290472f9dbcf0b4d362db849d')
assert len(old['leaders'])==236 and before['leaders'][:236]==old['leaders']
leaders=copy.deepcopy(old['leaders']);ordered_receipts=[]
for job in binding['post_disposition_jobs'][2:]:
    for ref in job['receipt_refs']:
        assert ref['path'].startswith('/workspace/.proof-native/') and Path(ref['path']).name=='receipt.json'
        receipt=read(ref['path'],ref['sha256']);leaders.append(receipt['leader']);ordered_receipts.append(ref)
assert len(ordered_receipts)==115 and len(leaders)==351
assert sorted(json.dumps(x,sort_keys=True)for x in leaders)==sorted(json.dumps(x,sort_keys=True)for x in before['leaders'])
changed=[i for i,(a,b)in enumerate(zip(before['leaders'],leaders))if a!=b]
assert changed==[236,237,295,296,342,343]
after=copy.deepcopy(before);after['leaders']=leaders
history=save('history-selection-v2.json',after)
summary2=copy.deepcopy(summary);summary2['history_selection']=history
summary_ref=save('selection-summary-v2.json',summary2)
correction=save('history-order-correction.json',{'schema':'persistent_string_promotion_v5_history_order_correction_v1',
 'preserved_predecessor':summary['history_selection'],'corrected_history':history,'corrected_summary':summary_ref,
 'binding_unchanged':summary['binding'],'stat_census_unchanged':summary['stat_census'],'changed_positions':changed,
 'cause':'The original builder sorted receipt references but used the pre-sort receipt list for the supporting leader array.',
 'correction':'Use accepted baseline236 leaders followed by binding-ordered115 new receipt leaders.',
 'full_leader_identity_set_unchanged':True,'all_other_history_fields_unchanged':True,'new_receipt_metadata_reverified':115,
 'payload_contents_read':False,'actual_prepare_executed':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'history':history,'summary':summary_ref,'correction':correction,'binding_unchanged':True,'changed_positions':changed},indent=2))
