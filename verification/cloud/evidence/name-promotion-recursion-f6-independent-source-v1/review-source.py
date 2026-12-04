"""Independent finite-path F6 source audit; no compiler, build or runtime reads."""
import copy
import datetime
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT/'verification/cloud'
AUTHOR = CLOUD/'evidence/name-promotion-recursion-f6-source-v1'
HERE = CLOUD/'evidence/name-promotion-recursion-f6-independent-source-v1'
GENERATED = Path('/workspace/.proof-native/linux-generated')
UPSTREAM = Path('/workspace/upstream-con-agua')
checked = {}
raws = {}
checks = []


def read(path, expected=None):
    path = Path(path)
    if not path.is_absolute():
        path = ROOT/path
    assert '..' not in path.parts
    assert (path.is_relative_to(ROOT) and path.suffix in {'.v','.json','.md','.py','.lean'}) or \
           (path.is_relative_to(UPSTREAM) and path.suffix == '.lean') or \
           (path.parent == GENERATED and path.suffix == '.v'), path
    raw = path.read_bytes()
    actual = hashlib.sha256(raw).hexdigest()
    if expected is not None:
        assert actual == expected, (path, expected, actual)
    assert str(path) not in checked or checked[str(path)] == actual, path
    checked[str(path)] = actual
    raws[str(path)] = raw
    return raw


def js(path, expected=None):
    return json.loads(read(path, expected))


def check(name, value):
    assert value, name
    checks.append(name)


def uncomment(s):
    # Separate scanner: preserve strings as blanks and all non-comment source,
    # handling Rocq's nested comments and doubled string quote convention.
    out=[]; i=0; depth=0; quoted=False
    while i<len(s):
        pair=s[i:i+2]
        if depth:
            if pair=='(*': depth+=1; i+=2
            elif pair=='*)': depth-=1; i+=2
            else: i+=1
            out.append(' ')
        elif quoted:
            if pair=='""': i+=2
            else:
                if s[i]=='"': quoted=False
                i+=1
            out.append(' ')
        elif pair=='(*': depth=1; i+=2; out.append(' ')
        elif s[i]=='"': quoted=True; i+=1; out.append(' ')
        else: out.append(s[i]); i+=1
    assert not depth and not quoted
    return ''.join(out)


def imports(s):
    clean=uncomment(s)
    pattern=r'\bFrom\s+(ConLeche|Stdlib|Coq)\s+Require\s+(Import|Export)\s+([A-Za-z0-9_.\s]+?)\.(?=\s|$)'
    found=[]
    for m in re.finditer(pattern,clean):
        if m[1]=='ConLeche':
            names=m[3].split(); assert all('.' not in n for n in names)
            found+=names
    remaining=re.sub(pattern,'',clean)
    assert not re.search(r'(?:^|\.(?=\s|$))\s*(?:From\s+\S+\s+)?(?:Require|Load)\s+',remaining)
    return sorted(set(found))


prep=js(CLOUD/'name-promotion-recursion-f6-source-preparation-v1.json',
        '33a202a51ed296eaca4155438b8e6764b72be0067ff506da6e1a8be96a9d1fee')
manifest=js(AUTHOR/'manifest.json','2f25d2efaf485eb5fd6c449816e7540e1127edb6d471d7aa91e036d7f350ded3')
for name, expected in manifest['files'].items(): read(name,expected)
root_review=js(CLOUD/'name-promotion-reader-f5-root-source-review-v1.json',
               '2d81efb6456493f9ed67c33df69f7e011d43e868ce21944e63307082295aa6ac')
controls=js(AUTHOR/'bound-controls-before.json')
check('1071 bound source/control inputs unchanged before and after author preparation',
      len(controls)==1071 and controls==js(AUTHOR/'bound-controls-after.json'))
check('all 1063 inherited F5 root inputs retained exactly',len(root_review['checked_files'])==1063 and
      all(controls.get(p)==h for p,h in root_review['checked_files'].items()))
for path, expected in controls.items(): read(path,expected)
check('F5 authorization is F6 source only, F7-F9 and proof tools remain gated',
      root_review['next_source_authorization']['F7_through_F9_authorized'] is False and
      root_review['next_source_authorization']['proof_tools_authorized'] is False and
      'F6 typed name-only checked recursion' in root_review['next_source_authorization']['scope'])
plan=js(prep['plan']['path'],prep['plan']['sha256'])
pins=js(prep['source_pins']['path'],prep['source_pins']['sha256'])
base=js(prep['successor861_plan']['path'],prep['successor861_plan']['sha256'])
basepins=js(prep['successor861_pins']['path'],prep['successor861_pins']['sha256'])
old861=js(CLOUD/'name-promotion-reader-f5-linux-dependencies-v1.json')
deltas=js(prep['historical_current_deltas']['path'],prep['historical_current_deltas']['sha256'])
for name,row in deltas['repairs'].items():
    old=read(row['historical']['path'],row['historical']['sha256']).decode()
    current=read(row['current']['path'],row['current']['sha256']).decode()
    replacement=row['single_exact_replacement']
    check('single exact approved historical replacement: '+name,
          old.count(replacement['before'])==1 and old.replace(replacement['before'],replacement['after'])==current)
expected=copy.deepcopy(old861)
expected['modules']['AguaLArenaTypedNamePersistentOps']['sha256']=deltas['repairs']['AguaLArenaTypedNamePersistentOps']['current']['sha256']
check('861 successor changes only the explicit PersistentOps proof-step hash',base==expected)
check('861 successor pins exactly match rows',basepins=={n:r['sha256']for n,r in base['modules'].items()})
historical=[]
for path in controls:
    if '-linux-dependencies-' not in path: continue
    old=js(path)
    if old['module_count'] not in (694,696,739,751,855,861): continue
    changed=[]
    check('historical prefix order and targets retained: '+Path(path).name,
          base['order'][:old['module_count']]==old['order'] and base['targets'][:len(old['targets'])]==old['targets'])
    for name,row in old['modules'].items():
        want=copy.deepcopy(row)
        if name in deltas['repairs']:
            repair=deltas['repairs'][name]
            assert row['sha256'] in (repair['historical']['sha256'],repair['current']['sha256'])
            want['sha256']=repair['current']['sha256']
        assert base['modules'][name]==want,(path,name)
        if row!=want:changed.append(name)
    historical.append({'path':path,'modules':old['module_count'],'approved_hash_deltas':changed})
names=['AguaLArenaTypedNamePromotionMeaning','AguaLArenaTypedNamePromotionExtension',
       'AguaLArenaTypedNamePromotionChecked','AguaLArenaTypedNamePromotionSuccess']
check('865 plan is exact corrected861 prefix plus four named targets in order',
      plan['module_count']==len(plan['modules'])==len(plan['order'])==865 and
      plan['order']==base['order']+names and plan['targets']==base['targets']+names and
      all(plan['modules'][n]==r for n,r in base['modules'].items()) and
      set(plan['modules'])==set(base['modules'])|set(names))
check('865 pins exactly match all source rows',pins=={n:r['sha256']for n,r in plan['modules'].items()})
check('exact 8505 local import edges',sum(len(r['imports'])for r in plan['modules'].values())==8505)
closure={}; seen=set()
for name in plan['order']:
    row=plan['modules'][name];path=Path(row['path'])
    if not path.is_absolute():path=ROOT/path
    text=read(path,row['sha256']).decode()
    assert path.suffix=='.v' and path.stem==name
    assert imports(text)==row['imports'],name
    assert set(row['imports'])<=seen,name
    closure[str(path)]=row['sha256'];seen.add(name)
visited=set();reconstructed=[]
def visit(name):
    if name in visited:return
    visited.add(name)
    for dependency in plan['modules'][name]['imports']:visit(dependency)
    reconstructed.append(name)
for target in plan['targets']:visit(target)
check('source imports topological and exact target closure DFS order',reconstructed==plan['order'])
check('all865 source files equal before/after maps without any directory walk',
      closure==js(AUTHOR/'closure-source-before.json')==js(AUTHOR/'closure-source-after.json'))
declarations={};total_lines=total_scripts=0
for name in names:
    text=read(ROOT/'rocq'/(name+'.v'),prep['sources'][name]['sha256']).decode()
    check('canonical/frozen source bytes identical: '+name,
          read(AUTHOR/'sources'/(name+'.v'))==text.encode())
    clean=uncomment(text)
    assert not re.search(r'\b(?:Axiom|Axioms|Parameter|Parameters|Admitted|admit|Abort|Conjecture|native_cast_no_check|vm_cast_no_check|exact_no_check)\b',clean)
    rows=re.findall(r'(?m)^((?:Theorem|Lemma)\s+(\w+)\b.*?)(?=\nProof\.)',text,re.S)
    targets=re.findall(r'(?m)^Print Assumptions ([\w.]+)\.$',text)
    assert clean.count('Proof.')==clean.count('Qed.')==len(rows)
    assert set(targets)=={name+'.'+n for statement,n in rows} and len(targets)==len(rows)
    assert prep['sources'][name]['statements']=={n:{'text':statement,'sha256':hashlib.sha256(statement.encode()).hexdigest()}for statement,n in rows}
    declarations[name]=[n for statement,n in rows]
    total_lines+=len(text.splitlines());total_scripts+=len(rows)
check('482 lines and22 proposed proofs with exact22 Print Assumptions statements',total_lines==482 and total_scripts==22)
audit=js(prep['anchored_source_audit']['path'],prep['anchored_source_audit']['sha256'])
upstream=read(audit['upstream']['path'],audit['upstream']['sha256']).decode()
check('exact ConRon source passage and first line bound to pinned upstream bytes',
      audit['upstream']['text'] in upstream and
      upstream[:upstream.index(audit['upstream']['text'])].count('\n')+1==audit['upstream']['first_line']==88)
model=read(ROOT/'rocq/AguaLArenaTypedNamePromotionChecked.v').decode()
check('entire audited evaluator and finish definitions occur exactly once',
      model.count(audit['model']['text'])==1 and model.count(audit['checked_finish']['text'])==1)
for key in ('upstream','model','checked_finish'):
    check('audited text digest: '+key,hashlib.sha256(audit[key]['text'].encode()).hexdigest()==audit[key]['text_sha256'])
ordered=[('| 0, _ =>','|O=>None'),('if h.isPersistent','if persistent h'),('match m.nM[h]?','match memo h'),
         ('| some r =>','|Some result=>'),('match ← viewN h','|None=>match nStoreView st h'),
         ('| .anonymous =>','|Some NAnonymous=>'),('| .str p s =>','|Some(NString parent payload)=>'),
         ('| .num p n =>','|Some(NNumber parent number)=>')]
up_positions=[audit['upstream']['text'].index(up)for up,coq in ordered]
model_positions=[audit['model']['text'].index(coq)for up,coq in ordered]
check('independent exact zero/persistent/memo/view/constructor branch ordering',
      up_positions==sorted(up_positions) and model_positions==sorted(model_positions))
check('only two predecessor-fuel child calls, no anonymous child call',
      audit['model']['text'].count('nPromoteChecked hashes rest memo st parent')==2 and
      audit['upstream']['text'].count('let (m, p) ← promoteN m fuel p')==2 and
      '|Some NAnonymous=>nPromoteFinish hashes memo st h NAnonymous' in model)
check('recursive memo/store threaded into exact string and number rebuild finish',
      all(s in model for s in ('nPromoteFinish hashes nextMemo middle h(NString promoted payload)',
                              'nPromoteFinish hashes nextMemo middle h(NNumber promoted number)',
                              'Some(namePromotionMemoBind memo original result,result,after)')))
success=read(ROOT/'rocq/AguaLArenaTypedNamePromotionSuccess.v').decode()
public=prep['sources']['AguaLArenaTypedNamePromotionSuccess']['statements']['n_promote_checked_success']['text']
check('public premise is initial WF/overlays/soundness/live input and concrete result only',
      public=='''Theorem n_promote_checked_success hashes fuel :
 forall memo st rank h nextMemo result after,
 NPromotionWFAt hashes st rank -> NStoreNumbersFit st -> NStoreStringsValid st ->
 NamePromotionMemoSound st memo -> NLive st h ->
 nPromoteChecked hashes fuel memo st h=Some(nextMemo,result,after) ->
 exists afterRank,NPromotionPost hashes st rank h nextMemo result after afterRank.''')
check('two child IH applications construct parent postconditions',
      success.count('destruct(IH memo st rank parent middleMemo promoted middle WF Fits Strings Sound ParentLive ChildRun)')==2 and
      'induction fuel as[|fuel IH]' in success)
check('meaning proofs use after-step parent transport and all constructor helpers',
      success.count('assert(FinalParentMeaning:nDenote after promoted=nDenote st parent).')==2 and
      all('n_promotion_rebuilt_'+c in success for c in ('anon','string','number')))
check('three finishing branches preserve memo then override with derived entry',
      success.count('apply name_memo_sound_bind;[|exact Entry].')==3 and
      success.count('exact(name_memo_sound_checked')==3)
wf=uncomment(read(ROOT/'rocq/AguaLArenaTypedNamePromotionWF.v').decode())
wf_record=wf[wf.index('Record NPromotionWFAt '):wf.index('\n}.',wf.index('Record NPromotionWFAt '))]
clauses=re.findall(r'(?m)^ (n_promotion_\w+):',wf_record)
check('original eleven promotion-WF fields retained including cons_s and scratch_off',
      len(clauses)==11 and 'n_promotion_cons_s' in clauses and 'n_promotion_scratch_off' in clauses)
for key in ('execution_authorization','ready','proof_acceptance','full_port_complete'):
    check('preparation false flag: '+key,prep[key] is False)
before=dict(checked)
for path, expected in before.items():read(path,expected)
report={'schema':'name_promotion_recursion_f6_independent_source_audit_v1',
        'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'status':'source_audit_passed_not_compiler_or_kernel_acceptance','checks':checks,
        'check_count':len(checks),'checked_files':checked,'checked_file_count':len(checked),
        'all_checked_inputs_before_after_equal':before==checked,'source_modules':865,'local_import_edges':8505,
        'new_source_lines':482,'new_proof_scripts':22,'new_modules_in_order':names,
        'declarations':declarations,'promotion_wf_clauses':clauses,'historical_plan_comparisons':historical,
        'author_preparation_or_auditor_executed':False,'repository_source_directory_walk_performed':False,
        'only_external_reads':'Exact named .lean source and pinned generated .v source paths from frozen input maps.',
        'actual_dependency_compiler_kernel_or_native_checks':False,'live_build_objects_prefix_or_process_read':False,
        'proof_lock_acquired':False,'archive_created':False,'commit_created':False,
        'execution_authorization':False,'ready':False,'proof_acceptance':False,'full_port_complete':False}
with (HERE/'source-audit.json').open('x')as stream:
    json.dump(report,stream,indent=2,sort_keys=True);stream.write('\n')
print(json.dumps({k:report[k]for k in ('status','check_count','checked_file_count','source_modules','local_import_edges','new_source_lines','new_proof_scripts')},sort_keys=True))
