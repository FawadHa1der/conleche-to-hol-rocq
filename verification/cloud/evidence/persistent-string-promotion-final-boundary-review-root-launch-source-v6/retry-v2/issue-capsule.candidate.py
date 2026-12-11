"""Root finite capsule issuance; metadata reads and stat census, no actual peer capture."""
import datetime,hashlib,json,os,shlex,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-boundary-review-source-v4';O=E/'persistent-string-promotion-final-boundary-review-root-launch-v6'
pins={};reads={}
def add(p,d):
    p=str(p);assert p not in pins or pins[p]==d,(p,pins.get(p),d);pins[p]=d
def read(p,d=None):
    p=Path(p);assert p.is_absolute() and p.stat().st_size<=64*2**20
    raw=p.read_bytes();s=hashlib.sha256(raw).hexdigest();assert d is None or s==d,(str(p),s,d);add(p,s);reads[str(p)]=s;return raw
def doc(p,d=None):return json.loads(read(p,d))
def ref(p):return {'path':str(p),'sha256':pins[str(p)]}
def include_review(p,d):
    v=doc(p,d)
    for path,digest in v['checked_files'].items():add(path,digest)
    return v
def save(p,v):
    raw=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with p.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
    return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
binding_path=E/'persistent-string-promotion-boundary-selection-v8-draft/boundary-bindings.draft.json'
binding=doc(binding_path,'901088aa25be4a5260e53135d94b3afce3f78208e9354c1b53ae51fff488e5ac')
for p,d in binding['input_refs'].items():add(p,d)
prepared_path=E/'persistent-string-promotion-boundary-bindings-v6/preparation-result.json'
prepared=doc(prepared_path,'2ddfd6407c5295ea7f1a729f906b8ca6d0e6dc5d4b54f374ac92f8ae480c412d')
for p,d in prepared['complete_input_refs'].items():add(p,d)
accepted=include_review(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json','b0855bf10f00e5787264921cbf4f040e18da320ae973ebc09008d8621c3b449a')
scan=include_review(C/'persistent-string-promotion-final-absence-root-actual-terminal-review-v3.json','69bbd7496a05e1644683f9c495f072702bb69c8ad77a8d526a084ab9085feab5')
reviewp=C/'persistent-string-promotion-final-boundary-review-root-source-review-v4.json'
review=include_review(reviewp,'eed9a421ee30230263612a81de0dedb7300349686ae2c82ec4eb16318ce4a3ec')
for p,d in [(C/'persistent-string-promotion-boundary-preparation-root-source-review-v7.json','491593abd5fd53c7ac7ef9af634e86a679de2d11883a7059304e22a513c29c83'),(C/'persistent-string-promotion-final-absence-root-source-review-v5.json','f290e12958238a7338126ba2ed887b47edc79e0861d41fa8268ec7db4e098206'),(C/'persistent-string-promotion-gate-materialization-root-source-review-v3.json','8ade21c4ce0a0ca1e388a380dfdfb094e5630a64fcfe6acd125deddac2117157')]:
    v=include_review(p,d);assert v['source_review_passed']is True and v['blocking_findings']==[]
for folder in (E/'persistent-string-promotion-boundary-preparation-root-launch-v8',E/'persistent-string-promotion-final-absence-root-launch-v6'):
    children=sorted(folder.iterdir());assert len(children)<=32
    for p in children:assert p.is_file()and not p.is_symlink();read(p)
assert accepted['actual_full_preparation_accepted']is True and scan['full_actual_collection_verified']is True
assert review['source_review_passed']is True and review['blocking_findings']==[]
template=doc(H/'capsule-template.json','d66e9a85f84109e8f0651d0e69d0be1d315135de94e5d7f2fa16c4022fd38073')
command=doc(H/'command-template.json','3f98f44a22340dda3c3ba0eb4fb4b78561a8313939509e9bca1b95b595920589')
for k in ('source','root_source_review','original_binding','original_preparation','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence'):
    v=template[k];raw=read(v['path'],v['sha256']);template[k]=ref(v['path'])
assert template['root_source_review']==ref(reviewp) and template['original_preparation']==accepted['preparation_result']
assert template['preparation_collection']==accepted['tool_terminal_collection'] and template['scan_collection']==scan['tool_terminal_collection'] and template['final_absence']==scan['final_absence']
for path in [C/'persistent-string-promotion-final-boundary-review-root-capsule-v6.json',E/'persistent-string-promotion-final-boundary-review-v6',E/'persistent-string-promotion-boundary-bindings-v6/root-one-shot-gate.json']:
    assert not path.exists() and not path.is_symlink(),str(path)
excluded=[str(C/'persistent-string-promotion-final-boundary-review-root-capsule-v6.json'),str(E/'persistent-string-promotion-final-boundary-review-v6'),str(E/'persistent-string-promotion-gate-materialization-v6'),str(C/'persistent-string-promotion-gate-materialization-root-request-v6.json'),str(C/'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v6.json'),str(E/'persistent-string-promotion-boundary-bindings-v6/root-one-shot-gate.json')]
assert not any(p==q or p.startswith(q+'/')for p in pins for q in excluded)
total=0;sizes={}
for p,d in sorted(pins.items()):
    q=Path(p);s=q.lstat();assert str(q)==p and q.resolve(strict=True)==q and stat.S_ISREG(s.st_mode)and s.st_nlink==1
    assert p.startswith(str(R)+'/')or p.startswith('/workspace/.proof-native/')or p.startswith('/workspace/.proof-linux/')or(p=='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'and d=='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7')
    assert s.st_size<=256*2**20;sizes[p]=s.st_size;total+=s.st_size
assert len(pins)+2<=8192 and total<2*2**30
template['input_refs']=dict(sorted(pins.items()));template['recorded_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
for k in ('all_relevant_controls_listed','no_intervening_command_jobs','actual_review_authorized'):template[k]=True
assert len(template)==20 and template['proof_acceptance']is False and template['full_port_complete']is False
capsule=save(C/'persistent-string-promotion-final-boundary-review-root-capsule-v6.json',template)
argv=list(command['argv']);assert len(argv)==9 and argv[-1]is None and argv[5]==template['source']['path'] and argv[6]==argv[7]==template['source']['sha256'];argv[-1]=capsule['sha256']
arguments={'cmd':shlex.join(argv),'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':12000}
save(O/'command-request.json',{'tool':'exec_command','arguments':arguments,'root_capsule':capsule,'proof_acceptance':False,'full_port_complete':False})
save(O/'capsule-metadata-selection.json',{'schema':'persistent_string_promotion_final_boundary_root_capsule_selection_v1','capsule':capsule,'input_count_without_capsule_report':len(pins),'stat_bytes_without_capsule_report':total,'sizes':sizes,'metadata_hashes_read':reads,'full_actual_inputs_independently_captured':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'capsule':capsule,'input_count_without_capsule_report':len(pins),'stat_bytes_without_capsule_report':total,'arguments':arguments},sort_keys=True))
