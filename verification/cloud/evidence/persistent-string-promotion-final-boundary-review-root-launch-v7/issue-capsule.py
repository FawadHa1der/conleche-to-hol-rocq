"""Root finite capsule issuance; metadata reads and stat census, no actual peer capture."""
import datetime,hashlib,json,os,shlex,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-boundary-review-source-v5';O=E/'persistent-string-promotion-final-boundary-review-root-launch-v7'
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
binding_path=E/'persistent-string-promotion-boundary-selection-v9-draft/boundary-bindings.draft.json'
binding=doc(binding_path,'d875bcbf2c147a3a46d56ae32d0adefe74420822318807b63e8406d0728c1448')
for p,d in binding['input_refs'].items():add(p,d)
prepared_path=E/'persistent-string-promotion-boundary-bindings-v7/preparation-result.json'
prepared=doc(prepared_path,'17c55c7691eb3e40f272f3ddd073c0bb3cecabbc3250f527e3c1d10c7a74dc09')
for p,d in prepared['complete_input_refs'].items():add(p,d)
accepted=include_review(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json','a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1')
scan=include_review(C/'persistent-string-promotion-final-absence-root-actual-terminal-review-v4.json','8a6372795924708bfe7b502ed7a10bf32b8b77f4610a204cd25e159128908702')
reviewp=C/'persistent-string-promotion-final-boundary-review-root-source-review-v5.json'
review=include_review(reviewp,'bf893f0cba4bb9c543a09aad1a6bd65b81c3b385f11bbb86108f6da974a2aeb6')
for p,d in [(C/'persistent-string-promotion-boundary-preparation-root-source-review-v8.json','0027b415ac4bdb6e5ae9067019616e281df4fc5e51118fd730590f96b5eb81b3'),(C/'persistent-string-promotion-final-absence-root-source-review-v6.json','898cc35d82679aaffcc5a79a75dbc7ce1c89eb5143f41a9f50362ed14689fc3a'),(C/'persistent-string-promotion-gate-materialization-root-source-review-v4.json','77fa577f7faf91b25215a5a897f5cc7dd82e15392caf75a16920d437c177d8fa')]:
    v=include_review(p,d);assert v['source_review_passed']is True and v['blocking_findings']==[]
for folder in (E/'persistent-string-promotion-boundary-preparation-root-launch-v9',E/'persistent-string-promotion-final-absence-root-launch-v7'):
    children=sorted(folder.iterdir());assert len(children)<=32
    for p in children:assert p.is_file()and not p.is_symlink();read(p)
assert accepted['actual_full_preparation_accepted']is True and scan['full_actual_collection_verified']is True
assert review['source_review_passed']is True and review['blocking_findings']==[]
template=doc(H/'capsule-template.json','5f40e425283b21aba3b769d7b59c16584e56ebaa03ab05cdc5ef9cddccb7199d')
command=doc(H/'command-template.json','550fe929f6e9a5a6fe21b22eb0903a84408afe5be48d2986eea8744a81b509d8')
for k in ('source','root_source_review','original_binding','original_preparation','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence'):
    v=template[k];raw=read(v['path'],v['sha256']);template[k]=ref(v['path'])
assert template['root_source_review']==ref(reviewp) and template['original_preparation']==accepted['preparation_result']
assert template['preparation_collection']==accepted['tool_terminal_collection'] and template['scan_collection']==scan['tool_terminal_collection'] and template['final_absence']==scan['final_absence']
for path in [C/'persistent-string-promotion-final-boundary-review-root-capsule-v7.json',E/'persistent-string-promotion-final-boundary-review-v7',E/'persistent-string-promotion-boundary-bindings-v7/root-one-shot-gate.json']:
    assert not path.exists() and not path.is_symlink(),str(path)
excluded=[str(C/'persistent-string-promotion-final-boundary-review-root-capsule-v7.json'),str(E/'persistent-string-promotion-final-boundary-review-v7'),str(E/'persistent-string-promotion-gate-materialization-v7'),str(C/'persistent-string-promotion-gate-materialization-root-request-v7.json'),str(C/'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v7.json'),str(E/'persistent-string-promotion-boundary-bindings-v7/root-one-shot-gate.json')]
assert not any(p==q or p.startswith(q+'/')for p in pins for q in excluded)
total=0;sizes={}
for p,d in sorted(pins.items()):
    q=Path(p);s=q.lstat();assert str(q)==p and q.resolve(strict=True)==q and stat.S_ISREG(s.st_mode)and s.st_nlink==1
    assert p.startswith(str(R)+'/')or p.startswith('/workspace/.proof-native/')or p.startswith('/workspace/.proof-linux/')or(p=='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'and d=='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7')
    assert s.st_size<=256*2**20;sizes[p]=s.st_size;total+=s.st_size
assert len(pins)+2<=16384 and total<2*2**30
template['input_refs']=dict(sorted(pins.items()));template['recorded_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
for k in ('all_relevant_controls_listed','no_intervening_command_jobs','actual_review_authorized'):template[k]=True
assert len(template)==20 and template['proof_acceptance']is False and template['full_port_complete']is False
capsule=save(C/'persistent-string-promotion-final-boundary-review-root-capsule-v7.json',template)
argv=list(command['argv']);assert len(argv)==9 and argv[-1]is None and argv[5]==template['source']['path'] and argv[6]==argv[7]==template['source']['sha256'];argv[-1]=capsule['sha256']
arguments={'cmd':shlex.join(argv),'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':12000}
save(O/'command-request.json',{'tool':'exec_command','arguments':arguments,'root_capsule':capsule,'proof_acceptance':False,'full_port_complete':False})
save(O/'capsule-metadata-selection.json',{'schema':'persistent_string_promotion_final_boundary_root_capsule_selection_v1','capsule':capsule,'input_count_without_capsule_report':len(pins),'stat_bytes_without_capsule_report':total,'sizes':sizes,'metadata_hashes_read':reads,'full_actual_inputs_independently_captured':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'capsule':capsule,'input_count_without_capsule_report':len(pins),'stat_bytes_without_capsule_report':total,'arguments':arguments},sort_keys=True))
