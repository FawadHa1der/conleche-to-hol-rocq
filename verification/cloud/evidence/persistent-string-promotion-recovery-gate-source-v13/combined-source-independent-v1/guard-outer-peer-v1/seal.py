#!/usr/bin/env python3
"""Seal only this finite source-review component metadata, without runtime reads."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).parent
names = ['check.py','check-tool-request.json','check-tool-return.json','review.json','seal.py']
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def write(name,value):
    with (HERE/name).open('x') as f:
        json.dump(value,f,indent=2,sort_keys=True,allow_nan=False)
        f.write('\n')
returned=json.loads((HERE/'check-tool-return.json').read_text())
assert returned['exit_code']==0 and returned['chunk_id']=='830e58'
stdout=json.loads(returned['output'])
assert stdout['review_sha256']==sha(HERE/'review.json')
review=json.loads((HERE/'review.json').read_text())
assert review['check_script_sha256']==sha(HERE/'check.py')
assert stdout['source_component_review_passed'] is review['source_component_review_passed'] is True
manifest={'schema':'persistent_string_promotion_v13_guard_outer_peer_manifest_v1',
          'files':{str(HERE/n):{'bytes':(HERE/n).stat().st_size,'sha256':sha(HERE/n)} for n in names},
          'scope':'Owned finite guard/outer source-review evidence only; no runtime source-map dereference.',
          'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
write('manifest.json',manifest)
freeze={'schema':'persistent_string_promotion_v13_guard_outer_peer_freeze_v1',
        'manifest':{'path':str(HERE/'manifest.json'),'sha256':sha(HERE/'manifest.json')},
        'review':{'path':str(HERE/'review.json'),'sha256':sha(HERE/'review.json')},
        'source_component_review_passed':True,'blocking_findings':[],
        'execution_authorization':False,'compiler_launch_authorized':False,
        'proof_acceptance':False,'full_port_complete':False}
write('freeze.json',freeze)
print(json.dumps({'manifest_sha256':sha(HERE/'manifest.json'),'freeze_sha256':sha(HERE/'freeze.json'),'review_sha256':sha(HERE/'review.json'),'files':len(names),'full_port_complete':False},sort_keys=True))
