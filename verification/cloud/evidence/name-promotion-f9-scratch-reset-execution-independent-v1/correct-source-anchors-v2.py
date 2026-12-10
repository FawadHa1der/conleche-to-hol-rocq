"""Correct reviewer line-number offsets; preserve the first anchor collection."""
from pathlib import Path
import hashlib,json,re
ROOT=Path('/workspace/conleche-to-hol-rocq');HERE=ROOT/'verification/cloud/evidence/name-promotion-f9-scratch-reset-execution-independent-v1'
old=json.loads((HERE/'source-anchors.json').read_bytes());rows=[];changes=[]
for row in old['anchors']:
    p=ROOT/row['path'];raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==row['source_sha256']
    matches=[i for i,line in enumerate(raw.decode().splitlines(),1)
             if re.match(r'(?:Definition|Fixpoint|Lemma|Theorem)\s+'+re.escape(row['declaration'])+r'\b',line)]
    assert len(matches)==1
    corrected={**row,'line':matches[0]};rows.append(corrected)
    if corrected['line']!=row['line']:changes.append({'path':row['path'],'declaration':row['declaration'],'old_line':row['line'],'line':corrected['line']})
value={'schema':'f9_independent_source_anchors_v2','anchors':rows,'corrected_rows':changes,
       'reason':'The first reviewer anchor pass mixed comment-stripped byte offsets with original byte offsets; corrected direct line enumeration. Source hashes and all semantic/source fixtures are unchanged.',
       'prior_preserved_path':str((HERE/'source-anchors.json').relative_to(ROOT)),
       'prior_sha256':hashlib.sha256((HERE/'source-anchors.json').read_bytes()).hexdigest(),
       'compiler_or_kernel_executed':False,'proof_acceptance':False,'full_port_complete':False}
with(HERE/'source-anchors-v2.json').open('x')as f:json.dump(value,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'anchors':len(rows),'corrected_lines':len(changes),'source_proof_bytes_changed':False}))
