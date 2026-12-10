"""Root finite capsule issuance; metadata reads and stat census, no actual peer capture."""
import datetime,hashlib,json,os,shlex,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-boundary-review-source-v2';O=E/'persistent-string-promotion-final-boundary-review-root-launch-v1'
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
binding_path=E/'persistent-string-promotion-boundary-selection-v4/boundary-bindings.draft.json'
binding=doc(binding_path,'f77f22a5a8704e08cb94147db6ff266827e0956edeef939d654d55c0e98dd284')
for p,d in binding['input_refs'].items():add(p,d)
prepared_path=E/'persistent-string-promotion-boundary-bindings-v9/preparation-result.json'
prepared=doc(prepared_path,'d3e4a7386f7720d3cf6364558a5a5d69b215256290472f9dbcf0b4d362db849d')
for p,d in prepared['complete_input_refs'].items():add(p,d)
accepted=include_review(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v2.json','d36fbb63a31709af030d360445ae97bb01e61577d34812f7ac08d97768859e43')
scan=include_review(C/'persistent-string-promotion-final-absence-root-actual-terminal-review-v1.json','e50428d8b11c9de674fd2112f9142cb4fb0f9ee6ba84a518806c711bcb967ce3')
reviewp=C/'persistent-string-promotion-final-boundary-review-root-source-review-v2.json'
review=include_review(reviewp,'e8fe7c4d5fad1eb2dbb0caed06e94987b3bc4f07b20f23f29700d2a8126d2cce')
for p,d in [(C/'persistent-string-promotion-boundary-preparation-root-source-review-v3.json','14bfa5cb5956df7b4c29a4278b3bb261054038d57153974d06c5a1791cc85d54'),(C/'persistent-string-promotion-final-absence-root-source-review-v3.json','5a9b2aa7f464d79128a2d0b7310e96b2bd1cbf6b571e33994423dd5b32a5dd3c'),(C/'persistent-string-promotion-gate-materialization-root-source-review-v1.json','d0f572f4c52d6a9e52a7a7ec79ee8bcfb2c81725ed55dadd5aaa758152c5e89f')]:
    v=include_review(p,d);assert v['source_review_passed']is True and v['blocking_findings']==[]
for folder in (E/'persistent-string-promotion-boundary-preparation-root-launch-v3',E/'persistent-string-promotion-final-absence-root-launch-v2'):
    children=sorted(folder.iterdir());assert len(children)<=32
    for p in children:assert p.is_file()and not p.is_symlink();read(p)
assert accepted['actual_full_preparation_accepted']is True and scan['full_actual_collection_verified']is True
assert review['source_review_passed']is True and review['blocking_findings']==[]
template=doc(H/'capsule-template.json','7bd91acd066a0170e6065b907f20be6ee108d0b510839631b9eff444825dad29')
command=doc(H/'command-template.json','869b8ba5a6887f81282be861cbc4d118d1b17e8d219a6515adcefaf0e87c74dd')
for k in ('source','root_source_review','original_binding','original_preparation','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence'):
    v=template[k];raw=read(v['path'],v['sha256']);template[k]=ref(v['path'])
assert template['root_source_review']==ref(reviewp) and template['original_preparation']==accepted['preparation_result']
assert template['preparation_collection']==accepted['tool_terminal_collection'] and template['scan_collection']==scan['tool_terminal_collection'] and template['final_absence']==scan['final_absence']
for path in [C/'persistent-string-promotion-final-boundary-review-root-capsule-v2.json',E/'persistent-string-promotion-final-boundary-review-v1',E/'persistent-string-promotion-boundary-bindings-v9/root-one-shot-gate.json']:
    assert not path.exists() and not path.is_symlink(),str(path)
excluded=[str(C/'persistent-string-promotion-final-boundary-review-root-capsule-v2.json'),str(E/'persistent-string-promotion-final-boundary-review-v1'),str(E/'persistent-string-promotion-gate-materialization-v1'),str(C/'persistent-string-promotion-gate-materialization-root-request-v1.json'),str(C/'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v1.json'),str(E/'persistent-string-promotion-boundary-bindings-v9/root-one-shot-gate.json')]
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
capsule=save(C/'persistent-string-promotion-final-boundary-review-root-capsule-v2.json',template)
argv=list(command['argv']);assert len(argv)==9 and argv[-1]is None;argv[-1]=capsule['sha256']
arguments={'cmd':shlex.join(argv),'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':12000}
save(O/'command-request.json',{'tool':'exec_command','arguments':arguments,'root_capsule':capsule,'proof_acceptance':False,'full_port_complete':False})
save(O/'capsule-metadata-selection.json',{'schema':'persistent_string_promotion_final_boundary_root_capsule_selection_v1','capsule':capsule,'input_count_without_capsule_report':len(pins),'stat_bytes_without_capsule_report':total,'sizes':sizes,'metadata_hashes_read':reads,'full_actual_inputs_independently_captured':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'capsule':capsule,'input_count_without_capsule_report':len(pins),'stat_bytes_without_capsule_report':total,'arguments':arguments},sort_keys=True))
