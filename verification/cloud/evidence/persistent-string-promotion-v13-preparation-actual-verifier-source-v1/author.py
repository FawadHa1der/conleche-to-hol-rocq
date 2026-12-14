"""Author a pure retained-metadata successor; never run an actual verifier."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=Path(__file__).parent
H=E/'persistent-string-promotion-boundary-preparation-source-v9';L=E/'persistent-string-promotion-boundary-preparation-root-launch-v10';S=E/'persistent-string-promotion-boundary-selection-v10-draft'
old=E/'persistent-string-promotion-boundary-preparation-independent-actual-v7/review-v2.py';b=old.read_bytes();assert hashlib.sha256(b).hexdigest()=='b69a8a1748987488118a82d26dd1a2a346e9c45a0c130ce4775d5f0182682718'
root=C/'persistent-string-promotion-boundary-preparation-root-source-review-v9.json';j=json.loads(root.read_bytes());assert hashlib.sha256(root.read_bytes()).hexdigest()=='5d7683c660f93f8f42856ea53bc4082c1e47d9e521030b118529e2e750ff9d8b'
fixed=dict(j['checked_files']);fixed.update(j['separate_required_runtime_data_inputs']);fixed[str(root)]=hashlib.sha256(root.read_bytes()).hexdigest()
for p in [L/'confirm-preparation.py',L/'issue-request.py',C/'persistent-string-promotion-v13-capture-issuer-root-source-review-v1.json',S/'capture-concrete-independent-v1/review.json',E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py']:
 fixed[str(p)]=hashlib.sha256(p.read_bytes()).hexdigest()
text=b.decode();segments={}
for name,start,end in [('strict','def strict(raw):','def ident(s):'),('inventory','IDENTITY=set(',"prepared=doc(D/'preparation-result.json')"),('bootstrap',"sourceargs=doc(A/'source-arguments.json')","check('capture request/provenance/terminal chronology'")]:
 segment=text[text.index(start):text.index(end)]
 for old,new in [('13200','15714'),('1930776005','1879111469')]:segment=segment.replace(old,new)
 segments[name]=segment
with(O/'fixed-pins.json').open('x')as f:json.dump(fixed,f,indent=2,sort_keys=True);f.write('\n')
for name,segment in segments.items():
 with(O/(name+'.fragment.py')).open('x')as f:f.write(segment)
print(json.dumps({'fixed_source_metadata_files':len(fixed),'fragments':{n:hashlib.sha256(t.encode()).hexdigest()for n,t in segments.items()},'source_only':True,'full_port_complete':False},sort_keys=True))
