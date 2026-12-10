"""Root metadata/source review; no complete payload capture or production prepare."""
import ast, datetime, hashlib, json, os, stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'
H=E/'persistent-string-promotion-boundary-preparation-source-v3'
S=E/'persistent-string-promotion-boundary-selection-v4'
checked={}
def raw(p,d=None):
    p=Path(p); assert p.stat().st_size<=64*2**20,str(p)
    b=p.read_bytes(); actual=hashlib.sha256(b).hexdigest()
    assert d is None or actual==d,(str(p),actual,d)
    if str(p) in checked: assert checked[str(p)]==actual
    checked[str(p)]=actual; return b
def doc(p,d=None): return json.loads(raw(p,d))
def desc(p): return {'path':str(p),'sha256':checked[str(p)]}
def pins(m):
    for p,d in m.items():raw(p,d)
def save(p,v):
    b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
oldp=E/'persistent-string-promotion-boundary-selection-v3/boundary-bindings.draft.json'
old=doc(oldp,'da391aa7efbc0951cfa1f022ed60fa5fda9884b92cf782917e6b97352a5e3655')
new=doc(S/'boundary-bindings.draft.json','f77f22a5a8704e08cb94147db6ff266827e0956edeef939d654d55c0e98dd284')
manifest=doc(S/'manifest.json','49740c087c2bb56023caa4f2e1ffda5e30fcb111bef47a2dfc902b22abab371d');pins(manifest['checked_files'])
doc(S/'freeze.json','48598b0a86dadaa7fc65d877ad99bcede8e130a089a2ecfd1b2fa7c2034497a0')
doc(E/'persistent-string-promotion-boundary-selection-v4-freeze-collection-v1.json','21ad69abe3e086142c8d833b1e4469722bbbe03fb8338258cdaa09fb62bb3974')
closure=doc(S/'source-control-closure.json','89f38c9c57930351c953a88cf02d4579af174f31aef27c8fa6591d17955a43e6')
census=doc(S/'leaf-size-metadata-final.json','0b006580c6fcf9225fe8e23d12d90e4f53aed0c4085728dc6985d6abe2866cf5')
assert len(old)==len(new)==17 and set(old)==set(new)
assert all(old[k]==new[k] for k in old if k not in ('recorded_utc','input_refs'))
assert len(old['input_refs'])==2833 and all(new['input_refs'].get(p)==d for p,d in old['input_refs'].items())
assert new['input_refs']=={**old['input_refs'],**closure['required_pins']}
added={p:d for p,d in new['input_refs'].items() if p not in old['input_refs']}
assert len(added)==155; pins(added)
assert len(new['input_refs'])==2988 and set(census['leaves'])==set(new['input_refs'])
assert sum(v['size'] for v in census['leaves'].values())==1343321300
for p,v in census['leaves'].items():
    q=Path(p); st=q.lstat()
    assert q.is_absolute() and str(q)==p and q.resolve(strict=True)==q
    assert stat.S_ISREG(st.st_mode) and st.st_nlink==1 and st.st_size==v['size']<256*2**20
assert '/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3' not in new['input_refs']
assert len(new['post_disposition_jobs'])==2 and len(new['all_known_control_pids'])==20
for p,d,n in [(C/'persistent-string-promotion-recovery-root-source-review-v9.json','4b4fbed3d5112f7c5b28fb9c6124b870a65fb4f5a8ce51a25eefea6c56f5cd37',101),(C/'persistent-string-promotion-boundary-builder-root-source-review-v4.json','d657df551550ef62c3e70bd04081f4b465ae93f7394028297e53042bd76f3fec',71)]:
    x=doc(p,d); assert len(x['checked_files'])==n
    assert new['input_refs'].get(str(p))==d and all(new['input_refs'].get(k)==v for k,v in x['checked_files'].items())
    assert datetime.datetime.fromisoformat(x['recorded_utc'])<=datetime.datetime.fromisoformat(new['recorded_utc'])
assert len(closure['source_descriptors'])==23
assert all(new['input_refs'].get(v['path'])==v['sha256'] for v in closure['source_descriptors'].values())
selection_map=dict(checked)
selection={'schema':'persistent_string_promotion_boundary_selection_root_draft_review_v3','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'finite_V9_selection_metadata_reviewed_pending_actual_full_capture','binding':desc(S/'boundary-bindings.draft.json'),'checked_files':selection_map,'input_count':2988,'total_input_bytes_stat_only':1343321300,'added_input_count':155,'original_2833_pins_unchanged':True,'complete_declared_source_maps_covered':True,'post_disposition_command_jobs':2,'declared_control_pids':20,'all_original_payloads_reread':False,'actual_complete_closure_verified':False,'actual_full_preparation_accepted':False,'gate_issued':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
peerp=C/'persistent-string-promotion-boundary-preparation-independent-source-review-v3.json'
peer=doc(peerp,'43fa151b93d2a376cda14420646d682c654cb21385bdafee770fd582d1810bb5')
assert peer['source_review_passed'] is True and peer['blocking_findings']==[]
assert peer['independent_case_count']==33 and peer['reproduced_conservation_case_count']==55 and peer['reproduced_fictional_case_count']==45
pins(peer['checked_files'])
for k in ('independent_manifest','independent_freeze','source_candidate','source_manifest','source_freeze'):
    v=peer[k];doc(v['path'],v['sha256'])
doc(E/'persistent-string-promotion-boundary-preparation-independent-source-freeze-collection-v3.json','35a4a92c76dc655b9ea13c257b050384e8948ea5b699f6660b342ecb27a7cc9e')
doc(E/'persistent-string-promotion-boundary-preparation-source-freeze-collection-v3.json','a40dd675d4672ae36e660aa025dde5aae586059327a6cc35cb151a3f3f14b7ad')
source=raw(H/'prepare.py','b12244a4741754dbd3a8951d2af63b61f8b56832c55fb5428c16041f1ebc5046')
baseline=raw(E/'persistent-string-promotion-boundary-preparation-source-v2/prepare.py','abe2a23f09e92eaec8ee745ecf2c07c2040fde81b517ea5c5b389df86595149e')
changes={'SELF','ATTEMPT','DEST','REQUEST','RUNNER_REVIEW','BINDING','BINDING_SHA','MATERIALIZER','MATERIALIZER_SHA','MATERIALIZER_REVIEW','MATERIALIZER_REVIEW_SHA','EXPECTED_FILES','EXPECTED_BYTES'}
a=ast.parse(baseline);b=ast.parse(source)
def conserved(tree):
    return ast.dump(ast.Module(body=[n for n in tree.body if not(isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id in changes for t in n.targets))],type_ignores=[]),include_attributes=False)
assert conserved(a)==conserved(b)
defs=lambda t:{n.name:ast.dump(n,include_attributes=False) for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
assert defs(a)==defs(b) and len(defs(a))==25
raw(H/'CONTRACT.md','da23586c5150ead8447c9a4d6d73f1850490aeb5510a55ecf86aed394c077f7b')
candidate=doc(C/'persistent-string-promotion-boundary-preparation-source-candidate-v3.json','246b7f6f856b71e401ae178b40fd757915ace986e0638d6aac10aad7c613b9df')
for k in ('command_template','root_request_template','terminal_collection_contract','materializer','materializer_root_source_review'):
    v=candidate[k];raw(v['path'],v['sha256'])
template=doc(H/'command-template.json'); request=doc(H/'root-request-template.json'); terminal=doc(H/'terminal-collection-contract.json')
assert len(template['argv'])==9 and template['argv'][-1] is None and len(request)==10 and len(terminal['collection_fields'])==11
assert template['argv'][4]==raw(H/'exact-source-dispatch-guard.py.txt').decode()
assert template['argv'][5:8]==[str(H/'prepare.py'),hashlib.sha256(source).hexdigest(),hashlib.sha256(source).hexdigest()]
assert request['binding']==desc(S/'boundary-bindings.draft.json')
for p in [E/'persistent-string-promotion-boundary-preparation-v3',E/'persistent-string-promotion-boundary-bindings-v9',C/'persistent-string-promotion-boundary-preparation-root-disposition-v3.json']:
    assert not p.exists() and not p.is_symlink(),str(p)
selection_ref=save(C/'persistent-string-promotion-boundary-selection-root-draft-review-v3.json',selection)
checked[selection_ref['path']]=selection_ref['sha256']
review={'schema':'persistent_string_promotion_boundary_preparation_root_source_review_v3','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':desc(H/'prepare.py'),'independent_source_review':desc(peerp),'checked_files':checked,'source_review_passed':True,'blocking_findings':[],'changed_module_assignments':sorted(changes),'unchanged_function_class_count':25,'root_read_full_source_and_complete_successor_delta':True,'author_checks_reproduced_by_peer':100,'independent_successor_checks':33,'scope':'Source clearance and separate finite selection metadata only. Exact full V4 prepare, both complete physical input passes and final identities remain required. No actual capture, absence, gate or compiler authority.','execution_authorization':False,'actual_full_preparation_accepted':False,'gate_issued':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
review_ref=save(C/'persistent-string-promotion-boundary-preparation-root-source-review-v3.json',review)
print(json.dumps({'selection':selection_ref,'selection_checked_files':len(selection_map),'source_review':review_ref,'source_checked_files':len(checked),'actual_full_capture':False,'full_port_complete':False},sort_keys=True))
