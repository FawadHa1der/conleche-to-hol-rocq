"""Use the same root metadata checks for the actual null-session failure."""
import hashlib
from pathlib import Path
source=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-generation4-preservation-root-dispositions-v1/issue.py')
raw=source.read_bytes()
scope={'__name__':'_root_preservation_metadata_disposition','__file__':str(source)}
exec(compile(raw,str(source),'exec',dont_inherit=True,optimize=0),scope)
result=scope['issue'](scope['C']/'persistent-string-promotion-generation4-preservation-attempt01-independent-actual-review-v1.json',
                      '63bbf88429f0f4a960e3e08a2957397d566f928b50fea61b9bd1236b4795d64c',None,
                      'persistent-string-promotion-generation4-preservation-attempt01-root-preserved-disposition-v1.json')
print(scope['json'].dumps({'disposition':result,'root_metadata_checker_sha256':hashlib.sha256(raw).hexdigest(),
                          'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
