#!/usr/bin/env python3
"""Independent repository-only source/maps review; no proof/runtime tools."""
import ast, copy, hashlib, json, os, re, sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud'
OUT=C/'evidence/name-promotion-actual-post-events-f8-independent-v1'
assert OUT.is_dir() and (OUT/'harness-attempt01-failure.json').is_file()
FLAGS={'actual_proof_execution':False,'actual_coqdep_compiler_kernel_native_process_or_lock':False,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
blocked=[]
def guard(event,args):
    if event in ('open','os.listdir','os.scandir')and isinstance(args[0],(str,bytes,os.PathLike)):
        p=Path(os.fsdecode(args[0]));
        if not p.is_absolute()or not p.is_relative_to(R)or p.suffix in ('.gz','.tar','.vo','.vos','.vok','.so','.a'):
            blocked.append((event,str(p)));raise RuntimeError('source-only path restriction')
    if event.startswith(('subprocess.','fcntl.','socket.'))or event in ('os.system','os.fork','os.exec','os.posix_spawn','os.kill','os.killpg'):
        blocked.append((event,'blocked'));raise RuntimeError('actual process/tool/lock forbidden')
sys.addaudithook(guard)
checked={}
def bytes_of(path):
    p=Path(path);assert p.is_absolute()and p.is_relative_to(R)
    data=p.read_bytes();checked[str(p)]=hashlib.sha256(data).hexdigest();return data
def read(path):return json.loads(bytes_of(path))
def save(name,value):
    with(OUT/name).open('x')as f:json.dump(value,f,sort_keys=True,indent=2);f.write('\n')
def pinned(path,digest):
    data=bytes_of(path);assert hashlib.sha256(data).hexdigest()==digest,str(path);return data
def clean(text):
    # Preserve offsets/newlines while removing nested comments and strings.
    result=list(text);depth=0;quoted=False;i=0
    while i<len(text):
        pair=text[i:i+2]
        if quoted:
            result[i]='\n'if text[i]=='\n'else' '
            if pair=='""':result[i+1]=' ';i+=2;continue
            if text[i]=='"':quoted=False
            i+=1;continue
        if text[i]=='"':quoted=True;result[i]=' ';i+=1;continue
        if pair=='(*':depth+=1;result[i:i+2]=[' ',' '];i+=2;continue
        if pair=='*)':
            assert depth>0,'unmatched comment close';depth-=1;result[i:i+2]=[' ',' '];i+=2;continue
        if depth:result[i]='\n'if text[i]=='\n'else' '
        i+=1
    assert not depth and not quoted,'unterminated comment/string'
    return ''.join(result)
def imports(text):
    stripped=clean(text);pattern=r'\bFrom\s+(ConLeche|Stdlib|Coq)\s+Require\s+(?:Import|Export)\s+([\w.\s]+?)\.(?=\s|$)'
    result=[]
    for match in re.finditer(pattern,stripped):
        if match[1]=='ConLeche':
            for name in match[2].split():assert '.'not in name;result.append(name)
    remaining=re.sub(pattern,'',stripped)
    assert not re.search(r'(?:^|\.(?=\s|$))\s*(?:From\s+\S+\s+)?(?:Require|Load)\s+',remaining)
    return sorted(set(result))
def delimiters(text):
    stack=[];pairs={')':'(',']':'[','}':'{'}
    for value in clean(text):
        if value in '([{':stack.append(value)
        if value in ')]}':assert stack and stack.pop()==pairs[value],'unbalanced delimiters'
    assert not stack,'unclosed delimiter'
def validate_graph(plan,pins):
    rows=plan['modules'];order=plan['order'];assert len(rows)==len(order)==plan['module_count']and len(set(order))==len(order)
    assert set(order)==set(rows)and pins=={name:row['sha256']for name,row in rows.items()}
    seen=set()
    for name in order:
        assert rows[name]['imports']==sorted(set(rows[name]['imports']))and set(rows[name]['imports'])<=seen
        seen.add(name)
    reached=set()
    def visit(name):
        if name in reached:return
        reached.add(name)
        for dep in rows[name]['imports']:visit(dep)
    for name in plan['targets']:visit(name)
    assert reached==set(rows)
    assert plan['proof_acceptance']is False and plan['full_port_complete']is False
def extension(before,after,name):
    assert after['module_count']==before['module_count']+1
    assert after['order']==before['order']+[name]and after['targets']==before['targets']+[name]
    assert {k:v for k,v in after['modules'].items()if k!=name}==before['modules']
    assert set(after)-{'module_count','modules','order','targets'}==set(before)-{'module_count','modules','order','targets'}
    for key in set(before)-{'module_count','modules','order','targets'}:assert before[key]==after[key]

manifests=[('name-promotion-actual-post-f8-source-v1','ac5231fa7931f6329fe92a330b003194e5ba68d2dcfda2ecbe947f755cc462d0'),
           ('name-promotion-actual-events-f8-source-v1','c1a3550f1d51da6441b1084828b253b50332d2dc594d40237575da6feb08ce7d')]
for dirname,digest in manifests:
    path=C/'evidence'/dirname/'manifest.json';manifest=json.loads(pinned(path,digest))
    for path,sha in manifest['files'].items():pinned(path,sha)
    for label in ['source','controls']:
        before=read(C/'evidence'/dirname/(label+'-before.json'));after=read(C/'evidence'/dirname/(label+'-after.json'))
        assert before==after
        for path,digest in before.items():pinned(path,digest)
basepath=C/'name-promotion-actual-context-f8b4-linux-dependencies-v1.json'
base=json.loads(pinned(basepath,'51b8c3c1fcc2de11d5bffa876712aba4b9698b0b8850217b4807149086d75fe8'))
post=read(C/'name-promotion-actual-post-f8-linux-dependencies-v1.json')
events=read(C/'name-promotion-actual-events-f8-linux-dependencies-v1.json')
for tag,plan in [('actual-context-f8b4',base),('actual-post-f8',post),('actual-events-f8',events)]:
    validate_graph(plan,read(C/('name-promotion-'+tag+'-linux-source-pins-v1.json')))
extension(base,post,'AguaLArenaNamePromotionActualPost');extension(post,events,'AguaLArenaNamePromotionActualEvents')
assert (base['module_count'],post['module_count'],events['module_count'])==(875,876,877)
assert events['modules']['AguaLArenaTypedNamePersistentOps']['sha256']=='7c53986f3a8f471ec65aa63705cbcbf99858dfd045bfdc79306bc3c738f44349'
resolved={};generated=[]
for name,row in events['modules'].items():
    p=Path(row['path']);p=p if p.is_absolute()else R/p
    if not p.is_relative_to(R):
        assert p.parent==Path('/workspace/.proof-native/linux-generated')
        actual=C/'evidence/name-promotion-control-f7-independent-source-v2/generated-source-snapshots'/p.name
        generated.append({'original_unopened':str(p),'retained_snapshot':str(actual),'sha256':row['sha256']})
    else:actual=p
    data=pinned(actual,row['sha256']);assert imports(data.decode())==row['imports'],name
    resolved[name]={'path':str(actual),'sha256':row['sha256']}
assert len(generated)==4
assert sum(len(row['imports'])for row in post['modules'].values())==8723
assert sum(len(row['imports'])for row in events['modules'].values())==8743

names=['AguaLArenaNamePromotionActualPost','AguaLArenaNamePromotionActualEvents'];spans={}
for name in names:
    p=R/'rocq'/(name+'.v');text=bytes_of(p).decode();stripped=clean(text);delimiters(text)
    assert not re.search(r'\b(?:Admitted|Axiom|Parameter|admit|Abort|functional_extensionality|FunctionalExtensionality)\b',stripped)
    declarations=[]
    for m in re.finditer(r'(?m)^(Lemma|Theorem)\s+(\w+)\b',stripped):
        proof=stripped.index('Proof.',m.end());end=stripped.index('Qed.',proof)+4
        declarations.append(m[2]);spans[m[2]]={'path':str(p),'first_line':text.count('\n',0,m.start())+1,
            'statement_end_line':text.count('\n',0,proof)+1,'last_line':text.count('\n',0,end)+1,
            'statement_sha256':hashlib.sha256(text[m.start():proof].strip().encode()).hexdigest(),
            'proof_sha256':hashlib.sha256(text[proof:end].encode()).hexdigest(),'statement':text[m.start():proof].strip(),'proof':text[proof:end]}
    audits=re.findall(r'(?m)^Print Assumptions '+name+r'\.(\w+)\.',stripped)
    assert audits==declarations
    assert len(declarations)==(8 if name.endswith('Post')else 4)
    assert len(re.findall(r'\bProof\.',stripped))==len(re.findall(r'\bQed\.',stripped))==len(declarations)
    assert len(text.splitlines())==(162 if name.endswith('Post')else 122)
posttext=bytes_of(R/'rocq/AguaLArenaNamePromotionActualPost.v').decode()
expected=[
 'values=[encode result]','locals final=locals state',
 'NPromotionPost hashes st rank h nextMemo result after afterRank',
 'NameStores(nStoreGraph after)(heap final)','NameStringSlices(heap final)','PoolOK(heap final)',
 'NamePromotionMemoPhysical(heap final)nextMemo','PoolSlKeep(heap state)(heap final)',
 'scratchFlag(heap final)=scratchFlag(heap state)']
body=re.search(r'Record PNActualPost\b.*?\{(.*?)\}\.',posttext,re.S)[1]
assert [row.split(':',1)[1].strip()for row in body.strip().split(';')]==expected
assert len(re.findall(r'^ pn_physical_\w+:',posttext,re.M))==6
diagnostic=C/'evidence/name-promotion-actual-post-f8-source-v1/development-delimiter-diagnostic-v1.json'
diag=read(diagnostic);assert diag['actual_compiler_or_kernel']is False and '11opens12closes'in diag['observed']
with(OUT/'preserved-development-delimiter-diagnostic-v1.json').open('xb')as f:f.write(bytes_of(diagnostic))

fixtures=[]
def reject(label,fn):
    try:fn()
    except (AssertionError,ValueError,KeyError):fixtures.append({'case':label,'rejected':True});return
    raise AssertionError('negative fixture accepted: '+label)
for text in ['(* unfinished','"unfinished','*)','([)]','[[]]]']:
    reject('malformed-lexical-'+text,lambda text=text:delimiters(text))
delimiters('(* nested (* inner *) "quoted *) text" *) [ "literal ]" ].')
fixtures.append({'case':'nested-comments-strings-preserve-real-delimiters','accepted':True})
small={'module_count':2,'order':['A','B'],'modules':{'A':{'sha256':'a','imports':[]},'B':{'sha256':'b','imports':['A']}},'targets':['B'],'proof_acceptance':False,'full_port_complete':False}
validate_graph(small,{'A':'a','B':'b'});fixtures.append({'case':'exact-small-DAG','accepted':True})
for label,mutate in [('duplicate-order',lambda p:p['order'].append('A')),
 ('missing-row',lambda p:p['modules'].pop('A')),('reverse-edge-order',lambda p:p['order'].reverse()),
 ('duplicate-import',lambda p:p['modules']['B']['imports'].append('A')),('self-edge',lambda p:p['modules']['A']['imports'].append('A')),
 ('unreachable-extra',lambda p:p['targets'].clear()),('proof-claim',lambda p:p.update(proof_acceptance=True))]:
    p=copy.deepcopy(small);mutate(p);reject(label,lambda p=p:validate_graph(p,{'A':'a','B':'b'}))
reject('wrong-pin',lambda:validate_graph(small,{'A':'x','B':'b'}))
changed=copy.deepcopy(post);changed['modules']['AguaLArenaTypedNamePersistentOps']['sha256']='805e-old'
reject('old-PersistentOps-reintroduced',lambda:extension(base,changed,'AguaLArenaNamePromotionActualPost'))
changed=copy.deepcopy(events);changed['targets']=changed['targets'][-1:]
reject('dropped-old-targets',lambda:extension(post,changed,'AguaLArenaNamePromotionActualEvents'))
badpost=posttext.replace('as[found[slot[steps[Shape[Found[Middle[Model[Values[Locals[After[Effect Frame]]]]]]]]]]].',
    'as[found[slot[steps[Shape[Found[Middle[Model[Values[Locals[After[Effect Frame]]]]]]]]]]]].')
assert badpost!=posttext;reject('reconstructed-extra-bracket-diagnostic',lambda:delimiters(badpost))
assert not blocked
save('statement-and-proof-spans.json',spans)
save('map-and-lexical-checks.json',{'schema':'name_promotion_actual_post_events_f8_independent_pure_checks_v1',
 'module_counts':[875,876,877],'edge_counts':[sum(len(r['imports'])for r in base['modules'].values()),8723,8743],
 'old_rows_order_targets_preserved':True,'full_target_closures_and_topological_orders_checked':True,
 'current_PersistentOps_sha256':events['modules']['AguaLArenaTypedNamePersistentOps']['sha256'],
 'resolved_source_files':resolved,'generated_sources_resolved_only_to_repository_snapshots':generated,
 'PNActualPost_fields':expected,'proof_script_count':12,'Print_Assumptions_declarations':12,
 'fixture_results':fixtures,'positive':sum(row.get('accepted',False)for row in fixtures),
 'negative':sum(row.get('rejected',False)for row in fixtures),'prohibited_access_attempts':blocked,**FLAGS})
save('checked-inputs.json',checked)
print(json.dumps({'modules':877,'edges':8743,'proof_scripts':12,'checked_inputs':len(checked),
 'positive':sum(row.get('accepted',False)for row in fixtures),'negative':sum(row.get('rejected',False)for row in fixtures),'blocked':blocked}))
