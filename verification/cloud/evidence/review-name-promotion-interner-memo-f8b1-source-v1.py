"""Independent finite source-map and B1 statement review; no proof tools."""
import copy
import hashlib
import json
from pathlib import Path
import re

R=Path('/workspace/conleche-to-hol-rocq')
C=R/'verification/cloud'
E=C/'evidence/name-promotion-interner-memo-f8b1-source-v1'
O=C/'evidence/name-promotion-interner-memo-f8b1-independent-source-v1'
NEW='AguaLArenaNamePromotionInternerMemo'
READS={}

def require(ok,msg):
    if not ok:raise ValueError(msg)

def sha(b):return hashlib.sha256(b).hexdigest()

def read(p,expected=None):
    require(p.is_relative_to(R) and p.resolve()==p,'retained repository source only')
    def identity():
        s=p.stat();return [s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
    before=identity();raw=p.read_bytes()
    require(identity()==before and before[3]==1,'snapshot identity changed')
    row=dict(sha256=sha(raw),bytes=len(raw),identity=before)
    require(expected is None or row['sha256']==expected,'hash '+str(p))
    require(str(p) not in READS or READS[str(p)]==row,'input changed')
    READS[str(p)]=row
    return raw

def obj(p,expected=None):return json.loads(read(p,expected))

def mask(s):
    # Independently written position-preserving nested comment/string scanner.
    chars=list(s);i=0;depth=0;quoted=False
    while i<len(s):
        if depth:
            if s.startswith('(*',i):depth+=1;chars[i:i+2]='  ';i+=2
            elif s.startswith('*)',i):depth-=1;chars[i:i+2]='  ';i+=2
            else:
                if s[i]!='\n':chars[i]=' '
                i+=1
        elif quoted:
            if s.startswith('""',i):chars[i:i+2]='  ';i+=2
            else:
                if s[i]=='"':quoted=False
                if s[i]!='\n':chars[i]=' '
                i+=1
        elif s.startswith('(*',i):depth=1;chars[i:i+2]='  ';i+=2
        elif s[i]=='"':quoted=True;chars[i]=' ';i+=1
        else:i+=1
    require(not depth and not quoted,'unclosed comment/string')
    return ''.join(chars)

def imports(s):
    result=set()
    for command in re.split(r'\.(?=\s|$)',mask(s)):
        words=command.split()
        if not words:continue
        if words[0]=='From':
            require(len(words)>=5 and words[1] in ('ConLeche','Stdlib','Coq') and
                words[2]=='Require' and words[3] in ('Import','Export'),'unsupported From directive')
            require(all(re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*',w) for w in words[4:]),'module token')
            if words[1]=='ConLeche':
                require(all('.' not in w for w in words[4:]),'qualified local module')
                result.update(words[4:])
        elif words[0] in ('Require','Load'):
            raise ValueError('unsupported dependency directive')
    return sorted(result)

def validate_plan(plan,pins,base,repair,sources):
    rows=plan['modules'];order=plan['order']
    require(plan['module_count']==len(rows)==len(order)==872,'module count')
    require(len(set(order))==len(order) and set(order)==set(rows),'order bijection')
    require(order==base['order']+[NEW] and plan['targets']==base['targets']+[NEW],'conservative order/targets')
    require(pins=={n:r['sha256'] for n,r in rows.items()},'complete pins')
    require(set(rows)==set(base['modules'])|{NEW},'sole added module')
    for n,r in base['modules'].items():
        wanted=copy.deepcopy(r)
        if n=='AguaLArenaTypedNamePersistentOps':
            require(wanted['sha256']==repair['before_sha256'],'historical old source')
            wanted['sha256']=repair['after_sha256']
        require(rows[n]==wanted,'unauthorized old row change '+n)
    for k in set(plan)-{'module_count','modules','order','targets'}:
        require(plan[k]==base[k],'other plan field')
    seen=set()
    for n in order:
        r=rows[n];raw=sources[n]
        require(sha(raw)==r['sha256'],'source pin '+n)
        require(imports(raw.decode())==r['imports'],'independent imports '+n)
        require(set(r['imports'])<=seen,'topology '+n);seen.add(n)
    reached=set();pending=list(plan['targets'])
    while pending:
        n=pending.pop()
        if n not in reached:reached.add(n);pending+=rows[n]['imports']
    require(reached==set(rows),'exact target prerequisite closure')

def main():
    read(Path(__file__).resolve())
    root=obj(C/'name-promotion-actual-f8-root-design-review-v1.json','360d29624c6ca837f31958b660e0f5683292cd6be93f58a95a5399eca437271f')
    peer=obj(C/'name-promotion-actual-f8-independent-design-review-v1.json','e15a1bc08691e358094ac8108cd1ee2abe10e2b0cf28a64237b2b3c5eaa08fc2')
    manifest=obj(E/'manifest.json','ac211055e7e1f41844e72604e63e6b58c2e5de540dc3130c97279805c8f2f9cb')
    for p,h in manifest['files'].items():read(Path(p),h)
    before=obj(E/'controls-before.json');after=obj(E/'controls-after.json');require(before==after,'control inventories')
    for p,h in before.items():read(Path(p),h)
    provenance=obj(E/'generated-source-provenance.json')
    for p,h in root['checked_files'].items():
        q=Path(p)
        if not q.is_relative_to(R):
            require(p in provenance,'unapproved external label')
            q=Path(provenance[p]['repository_snapshot'])
        read(q,h)
    preparation=obj(C/'name-promotion-interner-memo-f8b1-source-preparation-v1.json')
    plan=obj(C/'name-promotion-interner-memo-f8b1-linux-dependencies-v1.json','26dd4db435d8b8d0ad7fe9e009ca40a8311ef4748bca0fb366bc7ac75cb2fe64')
    pins=obj(C/'name-promotion-interner-memo-f8b1-linux-source-pins-v1.json','95bbd61f0869dff6eb7afd0fc621dc239bc735734283e69c55257706f22c3090')
    base=obj(C/'name-promotion-control-f7-linux-dependencies-v1.json')
    basepins=obj(C/'name-promotion-control-f7-linux-source-pins-v1.json')
    require(basepins=={n:r['sha256'] for n,r in base['modules'].items()},'old pins')
    repair=obj(C/'name-persistent-append-proof-repair-root-v1.json','e20044671cd2777da64d5a5949f243adb52a672b57d082af0df5d6435cad829a')
    sources={};resolved={}
    for n,r in plan['modules'].items():
        q=Path(r['path']);q=q if q.is_absolute() else R/q
        if not q.is_relative_to(R):
            require(str(q) in provenance,'unapproved source label')
            old=str(q);q=Path(provenance[old]['repository_snapshot'])
            require(provenance[old]['expected_sha256']==r['sha256'],'generated pin')
        sources[n]=read(q,r['sha256']);resolved[str(q)]=r['sha256']
    validate_plan(plan,pins,base,repair,sources)
    require(obj(E/'source-before.json')==obj(E/'source-after.json')==resolved,'author source inventories')
    cases=[]
    for title,fn,negative in [
        ('nested_comments',lambda: require(imports('(* From ConLeche Require Import Bad. (* nested *) *) From ConLeche Require Export A B.')==['A','B'],'nested'),False),
        ('quoted_directive',lambda: require(imports('Definition s := "From ConLeche Require Import Bad.". From ConLeche Require Import A.')==['A'],'quoted'),False),
        ('standard_qualified_import',lambda:require(imports('From Stdlib Require Import Lists.List. From ConLeche Require Import A.')==['A'],'stdlib'),False),
        ('open_comment',lambda:imports('(*'),True),('open_string',lambda:imports('Definition s := "x'),True),
        ('qualified_local',lambda:imports('From ConLeche Require Import A.B.'),True),
        ('bare_Require',lambda:imports('Require Import A.'),True),('Load',lambda:imports('Load "x".'),True)]:
        try:fn()
        except ValueError:require(negative,'unexpected refusal');cases.append([title,'rejected'])
        else:require(not negative,'missed refusal');cases.append([title,'passed'])
    for title,mutate in [
        ('missing_pin',lambda p,pi:pi.pop(NEW)),
        ('old_row_hash',lambda p,pi:p['modules']['X64Words'].__setitem__('sha256','0'*64)),
        ('stale_PersistentOps',lambda p,pi:p['modules']['AguaLArenaTypedNamePersistentOps'].__setitem__('sha256',repair['before_sha256'])),
        ('drop_target',lambda p,pi:p['targets'].pop()),
        ('reorder_old_modules',lambda p,pi:p['order'].reverse()),
        ('new_import_omitted',lambda p,pi:p['modules'][NEW]['imports'].pop())]:
        changed=copy.deepcopy(plan);changedpins=copy.deepcopy(pins);mutate(changed,changedpins)
        try:validate_plan(changed,changedpins,base,repair,sources)
        except ValueError:cases.append([title,'rejected'])
        else:raise ValueError('mutated map accepted '+title)
    raw=sources[NEW];text=raw.decode();clean=mask(text)
    require(len(text.splitlines())==184,'source line count')
    require(len(re.findall(r'\bProof\.',clean))==len(re.findall(r'\bQed\.',clean))==3,'three closed scripts')
    require(not re.search(r'\b(?:Admitted|Axiom|Parameter|Conjecture|admit)\b',clean),'forbidden new assumption')
    declarations={}
    for m in re.finditer(r'(?m)^Theorem (\w+)\b',text):
        s=text[m.start():text.index('Proof.',m.end())].strip()
        declarations[m[1]]=dict(text=s,sha256=sha(s.encode()))
    require(declarations==obj(E/'declaration-statements.json'),'three frozen statements')
    for n,r in declarations.items():
        premise=r['text'].split('exists h',1)[0]
        require('NamePromotionMemoPhysical(heap state)memo ->' in premise,'initial representation explicit')
        require('MemoFrame' not in premise and 'PersistentStringPromotion' not in premise and
            'PersistentAnonPromotion' not in premise and 'PersistentNumberPromotion' not in premise,'no endpoint/frame input')
        require('invoke p(exec p totalFuel)' in premise,'actual success premise')
    require(sum(len(r['imports']) for r in plan['modules'].values())==8601,'edge count')
    for p,r in list(READS.items()):read(Path(p),r['sha256'])
    O.mkdir(exist_ok=False)
    report=dict(schema='name_promotion_interner_memo_f8b1_independent_source_checks_v1',
        checked_inputs=READS,checked_file_count=len(READS),root_design_input_count=len(root['checked_files']),
        module_count=872,local_edges=8601,targets=37,old_unchanged_rows=870,old_repaired_rows=1,new_rows=1,
        exact_target_closure_and_topology_reconstructed=True,independent_import_parser=True,
        parser_and_plan_cases=cases,generated_sources=provenance,actual_generated_source_reads=False,
        source_lines=184,proof_scripts=3,frozen_statements=declarations,
        old_maps_unchanged=True,all_inputs_unchanged=True,authoritative_coqdep=False,
        actual_proof_tools_or_runtime_artifacts_or_process_or_locks=False,
        proof_acceptance=False,execution_authorization=False,full_port_complete=False)
    b=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode();(O/'checks.json').write_bytes(b)
    print(json.dumps(dict(checked_files=len(READS),modules=872,edges=8601,cases=len(cases),checks_sha256=sha(b))))

if __name__=='__main__':main()
