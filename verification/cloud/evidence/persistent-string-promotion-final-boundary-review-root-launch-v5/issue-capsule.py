"""Root finite capsule issuance; metadata reads and stat census, no actual peer capture."""
import datetime,hashlib,json,os,shlex,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-boundary-review-source-v3';O=E/'persistent-string-promotion-final-boundary-review-root-launch-v5'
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
binding_path=E/'persistent-string-promotion-boundary-selection-v6/boundary-bindings.draft.json'
binding=doc(binding_path,'6dda92aceb32de000ba451828f85c5744c78afa5d6139f29a8d7d01ac59617ad')
for p,d in binding['input_refs'].items():add(p,d)
prepared_path=E/'persistent-string-promotion-boundary-bindings-v5/preparation-result.json'
prepared=doc(prepared_path,'c7bbfc09fd9b42119ba50161554c7cafafac150a2997e9f8f58f4064170e33b6')
for p,d in prepared['complete_input_refs'].items():add(p,d)
accepted=include_review(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json','3361ae194c096e688605d21829079f1056d663134830f6be52885636fb7b9cb1')
scan=include_review(C/'persistent-string-promotion-final-absence-root-actual-terminal-review-v2.json','cfb1dc98f7420623448142b40095578802046702599060e8fef287b65beb5893')
reviewp=C/'persistent-string-promotion-final-boundary-review-root-source-review-v3.json'
review=include_review(reviewp,'2293062c9cdaf1e7fad20e1110b94a1240a5634fda5342e988e84ed74f0189a6')
for p,d in [(C/'persistent-string-promotion-boundary-preparation-root-source-review-v5.json','6e63b1402efe838ff14d8384d0c51415a94acecf4f5a7b8aa125d3ffa8052c9c'),(C/'persistent-string-promotion-final-absence-root-source-review-v4.json','a2cf62fd5dadaf73c48ac9b6a4c4cb46ad64558281b1760bfec17669304ae221'),(C/'persistent-string-promotion-gate-materialization-root-source-review-v2.json','cc105cb21b3ac1ab9aede6864c14bc55d49b52e44f229b99ed7681cfb3a7142d')]:
    v=include_review(p,d);assert v['source_review_passed']is True and v['blocking_findings']==[]
for folder in (E/'persistent-string-promotion-boundary-preparation-root-launch-v6',E/'persistent-string-promotion-final-absence-root-launch-v5'):
    children=sorted(folder.iterdir());assert len(children)<=32
    for p in children:assert p.is_file()and not p.is_symlink();read(p)
assert accepted['actual_full_preparation_accepted']is True and scan['full_actual_collection_verified']is True
assert review['source_review_passed']is True and review['blocking_findings']==[]
template=doc(H/'capsule-template.json','b4a2227fabfcaaa901a1daff503a9d010cfb2cdfd312b2ed64b9e9ee2664bbf0')
command=doc(H/'command-template.json','f49d25be030981982a98265c47107474c3cf8e6001ebb02a122486aea3938f31')
for k in ('source','root_source_review','original_binding','original_preparation','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence'):
    v=template[k];raw=read(v['path'],v['sha256']);template[k]=ref(v['path'])
assert template['root_source_review']==ref(reviewp) and template['original_preparation']==accepted['preparation_result']
assert template['preparation_collection']==accepted['tool_terminal_collection'] and template['scan_collection']==scan['tool_terminal_collection'] and template['final_absence']==scan['final_absence']
for path in [C/'persistent-string-promotion-final-boundary-review-root-capsule-v5.json',E/'persistent-string-promotion-final-boundary-review-v5',E/'persistent-string-promotion-boundary-bindings-v5/root-one-shot-gate.json']:
    assert not path.exists() and not path.is_symlink(),str(path)
excluded=[str(C/'persistent-string-promotion-final-boundary-review-root-capsule-v5.json'),str(E/'persistent-string-promotion-final-boundary-review-v5'),str(E/'persistent-string-promotion-gate-materialization-v5'),str(C/'persistent-string-promotion-gate-materialization-root-request-v5.json'),str(C/'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v5.json'),str(E/'persistent-string-promotion-boundary-bindings-v5/root-one-shot-gate.json')]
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
capsule=save(C/'persistent-string-promotion-final-boundary-review-root-capsule-v5.json',template)
argv=list(command['argv']);assert len(argv)==9 and argv[-1]is None and argv[5]==template['source']['path'] and argv[6]==argv[7]==template['source']['sha256'];argv[-1]=capsule['sha256']
arguments={'cmd':shlex.join(argv),'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':12000}
save(O/'command-request.json',{'tool':'exec_command','arguments':arguments,'root_capsule':capsule,'proof_acceptance':False,'full_port_complete':False})
save(O/'capsule-metadata-selection.json',{'schema':'persistent_string_promotion_final_boundary_root_capsule_selection_v1','capsule':capsule,'input_count_without_capsule_report':len(pins),'stat_bytes_without_capsule_report':total,'sizes':sizes,'metadata_hashes_read':reads,'full_actual_inputs_independently_captured':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'capsule':capsule,'input_count_without_capsule_report':len(pins),'stat_bytes_without_capsule_report':total,'arguments':arguments},sort_keys=True))
