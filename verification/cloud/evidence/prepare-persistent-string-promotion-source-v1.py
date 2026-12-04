"""Source-only freeze of persistent string promotion; no proof/native process."""
from pathlib import Path
import datetime, hashlib, json, re, sys

sys.dont_write_bytecode=True
ROOT=Path('/workspace/conleche-to-hol-rocq');CLOUD=ROOT/'verification/cloud'
DEST=CLOUD/'evidence/persistent-string-promotion-source-v1'
NAMES=['AguaLArenaTypedNamePersistentOps','AguaLArenaTypedNamePersistentWF',
       'AguaLArenaPersistentStringPoolFrame','AguaLArenaPersistentStringPromotion']
EXPECTED_PROOFS=[23,2,5,1]
def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def read(path):return json.loads(Path(path).read_bytes())
def write(path,value):
    with Path(path).open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
def ref(path):return {'path':str(Path(path)),'sha256':sha(path)}
def main():
    controls={
      'rocq_dependencies.py':'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c',
      'NAME_STRING_PERSISTENT_PROMOTION_DESIGN_V1.md':'0184b4929850c01c1cdba78840308bfe19711aad0472cee73391add7fd193cef',
      'name-string-persistent-promotion-design-v1.json':'c9e4f889a35aa14be402289fcc3cdbc884a955cbaf73eea392ea578070ee6a81',
      'name-string-persistent-promotion-independent-design-review-v1.json':'ea24a737dc1992173e565511ae252c8a2bad5119df3f645bcf0ab3c02c779937',
      'name-string-persistent-promotion-root-design-review-v1.json':'4108e94c5daa71b00b5f4188299ef000c8603c9ce432947e7b62e59e5ab10c38',
      'name-physical-reflag-linux-dependencies-v2.json':'3634487922c10dde4324cc64e185cbd77136ff55a301393474d7de34ff98dee4',
      'name-physical-reflag-linux-source-pins-v2.json':'8145e657f18f48ad2c55dd696ed5218d9d39b7babd3bd064a8d4c20dfc0ec7ba',
    }
    for name,digest in controls.items():assert sha(CLOUD/name)==digest,name
    sys.path.insert(0,str(CLOUD));import rocq_dependencies as deps
    sys.path.insert(0,str(ROOT/'verification'));import check_rocq_tokens as scanner
    old=read(CLOUD/'name-physical-reflag-linux-dependencies-v2.json')
    plan=deps.plan(old['targets']+NAMES,extra_roots=[Path('/workspace/.proof-native/linux-generated')])
    assert plan['module_count']==len(plan['order'])==len(plan['modules'])==694
    assert sum(len(r['imports'])for r in plan['modules'].values())==6675
    assert plan['order'][:628]==old['order']
    assert all(plan['modules'][name]==row for name,row in old['modules'].items())
    old_source=read(CLOUD/'evidence/name-string-persistent-promotion-design-v1/preserved-prior-inputs.json')['sha256']
    allowed={str(ROOT/'rocq'/(n+'.v'))for n in ['AguaLArenaPoolCopy0Loop','AguaLArenaPoolCopy0Memory','AguaLArenaPoolCopy0']}
    differences=[]
    for path,digest in old_source.items():
        current=sha(path)
        if current!=digest:
            assert path in allowed,path
            assert old['modules'][Path(path).stem]['sha256']==current
            differences.append({'path':path,'old_design_sha256':digest,'current_v2_sha256':current})
    assert {r['path']for r in differences}==allowed
    before={};seen=set()
    for name in plan['order']:
        row=plan['modules'][name];p=(ROOT/row['path']).resolve(strict=True)
        assert p.is_relative_to(ROOT/'rocq') or p.is_relative_to(ROOT/'verification/x64/generated') or p.is_relative_to('/workspace/.proof-native/linux-generated')
        assert sha(p)==row['sha256'] and deps.imports(p)==row['imports']
        assert set(row['imports'])<=seen;seen.add(name);before[str(p)]=sha(p)
    sources={}
    for name,count in zip(NAMES,EXPECTED_PROOFS):
        p=ROOT/'rocq'/(name+'.v');text=p.read_text();lexical=deps.uncomment(text)
        assert not scanner.forbidden_tokens(text),name
        assert lexical.count('Proof.')==lexical.count('Qed.')==count
        stack=[]
        for token in lexical:
            if token in '([{':stack.append(token)
            elif token in ')]}':assert stack.pop()=='([{'[')]}'.index(token)],name
        assert not stack,name
        headers=re.findall(r'(?m)^((?:Theorem|Lemma)\s+(\w+)\b.*?)(?=\nProof\.)',text,re.S)
        assert len(headers)==count
        sources[name]={'path':str(p),'sha256':sha(p),'lines':len(text.splitlines()),'proof_qed_pairs':count,
          'statements':{n:{'text':h,'sha256':hashlib.sha256(h.encode()).hexdigest()}for h,n in headers},
          'direct_imports':deps.imports(p)}
    assert not DEST.exists();DEST.mkdir()
    files=[Path(__file__),CLOUD/'PERSISTENT_STRING_PROMOTION_SOURCE_SCOPE_V1.md']
    for name in NAMES:
        p=ROOT/'rocq'/(name+'.v');snap=DEST/p.name;snap.write_bytes(p.read_bytes());files.append(snap)
        sources[name]['snapshot']=str(snap)
    pp=CLOUD/'persistent-string-promotion-linux-dependencies-v1.json'
    sp=CLOUD/'persistent-string-promotion-linux-source-pins-v1.json'
    write(pp,plan);write(sp,{name:r['sha256']for name,r in plan['modules'].items()});files.extend([pp,sp])
    write(DEST/'closure-source-before.json',before);files.append(DEST/'closure-source-before.json')
    after={path:sha(path)for path in before};assert before==after
    write(DEST/'closure-source-after.json',after);files.append(DEST/'closure-source-after.json')
    for name,digest in controls.items():assert sha(CLOUD/name)==digest
    write(DEST/'design-current-source-delta.json',{
      'schema':'persistent_promotion_contemporaneous_pool_source_delta_v1',
      'scope':'Only separately authorized Pool628 v2 syntax/type qualifications since frozen design; historical design inputs unchanged.',
      'old_design_preserved_paths':len(old_source),'source_differences':differences,
      'base_v2_plan':ref(CLOUD/'name-physical-reflag-linux-dependencies-v2.json'),
      'base_v2_pins':ref(CLOUD/'name-physical-reflag-linux-source-pins-v2.json'),
      'proof_acceptance':False,'full_port_complete':False})
    files.append(DEST/'design-current-source-delta.json')
    report={'schema':'persistent_string_promotion_source_preparation_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
      'status':'additive_source_frozen_pending_independent_review_and_actual_compilation',
      'source_modules':sources,'total_new_lines':sum(v['lines']for v in sources.values()),'total_new_proof_scripts':sum(EXPECTED_PROOFS),
      'plan':dict(ref(pp),source_modules=694,local_import_edges=6675,base628_rows_and_order_unchanged=True,
                  added_modules=sorted(set(plan['modules'])-set(old['modules'])),new_authored_modules=NAMES),
      'pins':ref(sp),'frozen_controls':{str(CLOUD/n):h for n,h in controls.items()},
      'scanner_source':ref(ROOT/'verification/check_rocq_tokens.py'),
      'scope_document':ref(CLOUD/'PERSISTENT_STRING_PROMOTION_SOURCE_SCOPE_V1.md'),
      'old_design_current_source_delta':ref(DEST/'design-current-source-delta.json'),
      'source_closure_before_after_equal':True,'actual_coqdep_executed':False,'compiler_or_kernel_executed':False,
      'actual_output_or_prefix_read':False,'proof_lock_acquired':False,'launch_created':False,
      'ready':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    rp=CLOUD/'persistent-string-promotion-source-preparation-v1.json';write(rp,report);files.append(rp)
    write(DEST/'manifest.json',{'schema':'persistent_string_promotion_source_freeze_v1',
      'files':{str(p):sha(p)for p in files},'ready':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
    print(json.dumps({'sources':{n:r['sha256']for n,r in sources.items()},'plan':ref(pp),'pins':ref(sp),
      'preparation':ref(rp),'manifest':ref(DEST/'manifest.json')},indent=2,sort_keys=True))
if __name__=='__main__':main()
