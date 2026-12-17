"""Reject overlap with the current diagnostic and joint kernel evidence."""
import json
from hashlib import sha256
from pathlib import Path

here = Path(__file__).resolve().parent
raw=(here/'manifest.json').read_bytes()
if sha256(raw).hexdigest() != '540e613f1838f73787b056998726e35edeb50b9df378080df002dc7afcda36b5':
    raise ValueError('wrong manifest')
paths={row['path'] for row in json.loads(raw)['files']}
folders={str(Path(name).parent.name) for name in paths}
protected={
    'agua-pending-erec-suffix-v4','agua-elf-request-rows-v1','agua-output-report-v1',
    'agua-worker-call-audit-v1','agua-worker-nstr-entry-v5','x64-rom-eq-return-v3',
    'agua-worker-pins-build-v3','agua-worker-eq-audit-v1',
}
if folders & protected or any(n.startswith(('agua-worker-presize-', 'x64-reply-', 'agua-worker-first-miss-')) for n in folders):
    raise ValueError('active directory overlap')
print('Verified current plan, compact archive base and compiler exclusions')
for name in ['agua-worker-first-miss-build-v5','agua-worker-presize-audit-v3',
             'agua-worker-presize-audit-v2','x64-reply-trace-v4']:
    directory = Path('/workspace/.proof-native')/name
    files = [directory/f for f in ['identity.json','source-plan.json','result.json','source-pins.json']]
    files.extend(sorted(directory.glob('evidence/*/receipt.json')))
    for f in files:
        doc=json.loads(f.read_bytes())
        involved=set(doc.get('inputs',{}))|set(doc.get('outputs',{}))|set(doc.get('origin_metadata_and_artifact_hashes',{}))
        if involved & paths or any(str(here.parents[3]/p) in involved for p in paths):
            raise ValueError('direct evidence overlap '+str(f))
    print(name,len(files),'documents, no direct overlap')
print('Historical inspection may require rollback')
print('proof_acceptance=false full_port_complete=false')
