"""Assemble a source-only gate writer once exact V4 source clearance is supplied."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-gate-materialization-source-v1'
BASE=E/'persistent-string-promotion-boundary-preparation-source-v2/prepare.py'
BASE_SHA='abe2a23f09e92eaec8ee745ecf2c07c2040fde81b517ea5c5b389df86595149e'
HELPERS='need exact ref digest encode envelope utc utc_time strict_json descriptor identity ancestors inspect_leaf check_identity CaptureFailure read_leaf write_bytes save journal absent source_review'.split()
def sha(raw):return hashlib.sha256(raw).hexdigest()
def write(p,raw):
 with p.open('xb')as f:f.write(raw)
raw=BASE.read_bytes();assert sha(raw)==BASE_SHA;old=ast.parse(raw);text=raw.decode()
selected=[n for n in old.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in HELPERS];assert len(selected)==len(HELPERS)
pins=json.loads((H/'v4-source-pins.json').read_bytes());assert set(pins)=={'materializer','materializer_root_source_review'}
for value in pins.values():
 assert set(value)=={'path','sha256'}and sha(Path(value['path']).read_bytes())==value['sha256']
assert pins['materializer']['path']==str(E/'persistent-string-promotion-boundary-builder-source-v4/materialize_boundary.py')
assert pins['materializer']['sha256']=='b8613cf43381e69ba0f5823055a0fdcdca0e9d2831ac9e7a1fd205c6c032bcd5'
assert pins['materializer_root_source_review']['path']==str(C/'persistent-string-promotion-boundary-builder-root-source-review-v4.json')
header='''"""Root-authorized finite gate materialization; never dispatches a compiler."""
import datetime,hashlib,json,math,os,re,stat,sys,traceback
from pathlib import Path
ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence'
SELF=E/'persistent-string-promotion-gate-materialization-source-v1/materialize.py'
ATTEMPT=E/'persistent-string-promotion-gate-materialization-v1'
REQUEST=C/'persistent-string-promotion-gate-materialization-root-request-v1.json'
ROOT_REVIEW=C/'persistent-string-promotion-gate-materialization-root-source-review-v1.json'
CAPSULE=C/'persistent-string-promotion-final-boundary-review-root-capsule-v2.json'
REPORT=E/'persistent-string-promotion-final-boundary-review-v1/independent-final-boundary-review.json'
PREPARATION_ACCEPTANCE=C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v2.json'
BOUNDARY_ACCEPTANCE=C/'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v1.json'
BOUNDARY_COLLECTION=E/'persistent-string-promotion-final-boundary-review-root-launch-v1/tool-terminal-collection.json'
DEST=E/'persistent-string-promotion-boundary-bindings-v9'
HISTORY=DEST/'post-disposition-history.json';GATE=DEST/'root-one-shot-gate.json'
PYTHON='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
PYTHON_SHA='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
MAX_FILES=8192;MAX_LEAF=256*2**20;MAX_TOTAL=2*2**30
IDENTITY_KEYS=('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')
'''
header+='MATERIALIZER=Path('+repr(pins['materializer']['path'])+');MATERIALIZER_SHA='+repr(pins['materializer']['sha256'])+'\n'
header+='MATERIALIZER_REVIEW=Path('+repr(pins['materializer_root_source_review']['path'])+');MATERIALIZER_REVIEW_SHA='+repr(pins['materializer_root_source_review']['sha256'])+'\n'
result=(header+'\n\n'.join(ast.get_source_segment(text,n)for n in selected)+'\n\n'+(H/'writer_additions.py').read_text()).encode()
tree=ast.parse(result);new={n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
for n in selected:assert ast.dump(n,include_attributes=False)==ast.dump(new[n.name],include_attributes=False)
write(H/'materialize.py',result)
conservation={'schema':'persistent_string_promotion_gate_writer_reader_conservation_v1','base':{'path':str(BASE),'sha256':BASE_SHA},'conserved_definitions':HELPERS,'source':{'path':str(H/'materialize.py'),'sha256':sha(result)},'complete_definition_AST_conservation':True,'actual_capture_or_gate_issued':False,'proof_acceptance':False,'full_port_complete':False}
write(H/'reader-conservation.json',(json.dumps(conservation,sort_keys=True,indent=2)+'\n').encode())
print(json.dumps(conservation,sort_keys=True))
