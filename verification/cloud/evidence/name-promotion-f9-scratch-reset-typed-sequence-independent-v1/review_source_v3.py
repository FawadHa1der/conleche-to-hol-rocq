"""Independent retained-source review of typed reset and promotion/reset composition; no actual artifacts."""
from pathlib import Path
import ast
import hashlib
import json
import re
import stat

R=Path('/workspace/conleche-to-hol-rocq');C='verification/cloud/'
A=C+'evidence/name-promotion-f9-scratch-reset-typed-sequence-source-v1/'
D=C+'evidence/name-promotion-f9-scratch-reset-typed-sequence-independent-v1/'
PINS={}
def read(path,sha=None,size=None):
    assert (path.startswith(('rocq/',C))or path=='verification/check_rocq_tokens.py')and str(Path(path))==path and '..'not in Path(path).parts
    assert Path(path).name!='.env'and Path(path).suffix!='.env'
    p=R/path;assert p.resolve()==p
    identity=lambda s:(s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
    s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1
    b=p.read_bytes();assert identity(p.lstat())==identity(s)
    row={'path':path,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
    if sha is not None:assert row['sha256']==sha,path
    if size is not None:assert len(b)==size,path
    if path in PINS:assert PINS[path]==row
    PINS[path]=row;return b
def doc(path,sha=None):return json.loads(read(path,sha))
def write(name,value):
    with(R/(D+name)).open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')

manifest=doc(A+'manifest.json','97e68ddaf487a923df7f941b9852b1697e97d165bb0c35a9b8a6ed4a03954469')
doc(A+'freeze.json','0ac9f1a131d7c74ac44c64d2be7b48735ddbcb9b666c88ef34c8d16cb7de2261')
terminal=doc(C+'evidence/name-promotion-f9-scratch-reset-typed-sequence-source-terminal-v1.json',
    'a025c64560be7a27064f3212a87951781555ab0a2cbca2ef3ebda4defba3bb87')
assert terminal['tool_result']['exit_code']==0 and len(manifest['files'])==17
for path,row in manifest['files'].items():read(path,row['sha256'],row['bytes'])
inputs=doc(A+'input-pins.json','0e96c84a463168a2dcd93308a938f62487c9180ac3aec910248ad3b4c3f66909')
assert len(inputs['files'])==1042
for path,row in inputs['files'].items():read(path,row['sha256'],row['bytes'])
helper=read(C+'evidence/name-promotion-f9-scratch-reset-physical-laws-independent-v1/review_source.py',
    '38d968096c6f787bdf4dd73ca2d777f092e7e43689f32bc5a5431be3d4daef70')
defs=[n for n in ast.parse(helper).body if isinstance(n,ast.FunctionDef)and n.name=='mask'];assert len(defs)==1
ns={};exec(compile(ast.Module(body=defs,type_ignores=[]),'retained pure source mask','exec'),ns);mask=ns['mask']
closure=doc(A+'dependencies.json','99047a062ff4bea4740e67f7267a351cdefbfd7467d0f4993b19f5793faa7f83')
targets=['AguaLArenaScratchResetTyped','AguaLArenaNamePromotionReset']
assert closure['targets']==targets and closure['module_count']==len(closure['modules'])==899
pattern=re.compile(r'\bFrom\s+(ConLeche|Stdlib|Coq)\s+Require\s+(?:Import|Export)\s+([\w.\s]+?)\.(?=\s|$)')
generated_base=C+'evidence/name-promotion-control-f7-independent-source-v2/generated-source-snapshots/'
generated={
 'AguaCheckerSourceData':'1a277005e04ca398437fa3caada056f75e3ec4e7b28ba939df5af27481c4b335',
 'AguaCheckerSourcePart040':'718e738513c726d4e6960f9c14d9a1034e0074b37a1b068a73cdf7555d44be8d',
 'AguaCheckerSourcePart041':'9d0b9861f395ab48ac7342f0a442c700a31249a1396a62524ab90a7136c36044',
 'AguaCheckerSourcePart042':'5e5d8b83f67e63e0eae90f65279ec35266a5abd2a0cce60ff6df6fd6b2e11226'}
graph={};snapshots=[]
for module,row in closure['modules'].items():
    expected_path=generated_base+module+'.v' if module in generated else 'rocq/'+module+'.v'
    assert row['path']==expected_path
    assert row['retained_generated_source_snapshot'] is (module in generated)
    if module in generated:
        assert row['sha256']==generated[module];snapshots.append(row['path'])
    text=mask(read(row['path'],row['sha256'],row['bytes']).decode());deps=[];standard=[]
    for match in pattern.finditer(text):
        if match[1]=='ConLeche':deps.extend(match[2].split())
        else:standard.extend(match[1]+'.'+x for x in match[2].split())
    assert not re.search(r'(?:^|\.(?=\s|$))\s*(?:From\s+\S+\s+)?(?:Require|Load)\s+',pattern.sub('',text))
    graph[module]=sorted(set(deps));assert graph[module]==row['imports']
    assert sorted(set(standard))==row['standard_imports_unresolved']
assert len(snapshots)==4
assert sum(map(len,graph.values()))==closure['edge_count']==9082
visited,active=set(),set()
def visit(module):
    assert module not in active
    if module in visited:return
    active.add(module)
    for dep in graph[module]:visit(dep)
    active.remove(module);visited.add(module)
for target in targets:visit(target)
assert visited==set(graph)
seen=set()
for module in closure['order']:
    assert module not in seen and set(graph[module])<=seen;seen.add(module)
assert seen==visited
proofs=0;anchors=[]
for target in targets:
    path='rocq/'+target+'.v';raw=read(path);text=mask(raw.decode());lines=raw.splitlines(keepends=True)
    assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Parameter|Parameters|Abort|Conjecture)\b',text)
    declarations=list(re.finditer(r'\b(?:Definition|Lemma|Theorem|Record)\s+(\w+)',text))
    for i,m in enumerate(declarations):
        ending=declarations[i+1].start()if i+1<len(declarations)else text.index('End '+target+'.')
        lo,hi=text[:m.start()].count('\n')+1,text[:ending].count('\n')
        anchors.append({'path':path,'declaration':m[1],'first_line':lo,'last_line':hi,
            'span_sha256':hashlib.sha256(b''.join(lines[lo-1:hi])).hexdigest()})
    count=len(re.findall(r'\bProof\.',text));assert count==len(re.findall(r'\bQed\.',text));proofs+=count
assert proofs==2 and len(anchors)==3
prior_count=0
for name in ['execution','physical-laws','physical-slots','pool-composition','name-stores']:
    old=doc(C+'name-promotion-f9-scratch-reset-'+name+'-source-v1.json')
    for path,row in old['source_files'].items():read(path,row['sha256'],row['bytes']);prior_count+=1
assert prior_count==18
drafts=doc(A+'initial-drafts/manifest.json');assert len(drafts['files'])==2
for name,row in drafts['files'].items():read(A+'initial-drafts/'+name,row['sha256'],row['bytes'])

# Check the preserved history without executing either freezer.
failed=read(A+'checker-failure-v1/freeze_source.py');fixed=read(A+'freeze_source.py')
assert doc(A+'checker-failure-v1/collection.json')['tool_result']['exit_code']==1
assert doc(A+'source-history.json')['failed_source_path_lookup']['tool_result']['exit_code']==2
expected_fixed=failed
changes=[
 (b'sequence = uncomment(read("rocq/AguaLArenaNamePromotionReset.v").decode()).split("Proof.")[0]',
  b'sequence_raw = read("rocq/AguaLArenaNamePromotionReset.v").decode().split("Proof.")[0]\n    sequence = uncomment(sequence_raw)'),
 (b'check(required in sequence,',b'check(required in sequence_raw,'),
 (b'BASE + "/source-history.json"):',b'BASE + "/source-history.json",\n                 BASE + "/checker-failure-v1/freeze_source.py", BASE + "/checker-failure-v1/collection.json"):'),
 (b'"source_checker_failures_before_freeze": 0',b'"source_checker_failures_before_freeze": 1')]
for old,new in changes:
    assert expected_fixed.count(old)==1
    expected_fixed=expected_fixed.replace(old,new)
assert expected_fixed==fixed
for row in doc(A+'source-anchors.json')['anchors']:
    raw=read(row['path'],row['source_sha256'])
    span=b''.join(raw.splitlines(keepends=True)[row['start_line']-1:row['end_line_inclusive']])
    assert span.decode()==row['text'] and hashlib.sha256(span).hexdigest()==row['span_sha256']
assert len(doc(A+'source-anchors.json')['anchors'])==23
wf=read('rocq/AguaLArenaTypedNameWF.v').decode().split('Record NWFAt',1)[1].split('}.',1)[0]
transient=read('rocq/AguaLArenaTypedNamePromotionWF.v').decode().split('Record NPromotionWFAt',1)[1].split('}.',1)[0]
wf_fields=re.findall(r'^ n_wf_(\w+):',wf,re.M);transient_fields=re.findall(r'^ n_promotion_(\w+):',transient,re.M)
assert len(wf_fields)==12 and len(transient_fields)==11 and [x for x in wf_fields if x!='fresh']==transient_fields
sequence=read('rocq/AguaLArenaNamePromotionReset.v').decode().split('Theorem promote_n_then_reset_success',1)[1].split('Proof.',1)[0]
for required in ['exec p promotionFuel','exec p resetFuel','Z.to_nat(U f)','NLive st old -> persistent old=true',
    'PNCode p growth -> PNContext','lookup p "scratch_reset"=Some exactScratchReset',
    'PNActualPost hashes st rank h state promotionValues middle','ScratchResetTypedPost hashes after afterRank middle final',
    '(Datatypes.S(nNodeCount st))','(Datatypes.S(nNodeCount(nDropScratch after)))']:
    assert required in sequence,required
assert sequence.index('exists nextMemo')<sequence.index('PNActualPost')
assert len(re.findall(r'\bPNContext\b',sequence))==1

for path,row in list(PINS.items()):read(path,row['sha256'],row['bytes'])
write('source-check-results-v1.json',{'schema':'f9_typed_sequence_independent_source_checks_v1',
    'input_pins':1042,'author_manifest_members':17,'provisional_modules':899,'provisional_edges':9082,
    'independent_lexical_dependency_census_complete':True,'new_uncompiled_proof_scripts':2,
    'new_declaration_anchors':3,'all_eighteen_prior_modules_unchanged':True,'initial_drafts_preserved':2,
    'statement_level_source_blocker_identified':False,'retained_generated_snapshots_only':snapshots,'owner_anchors_rechecked':23,'full_invariant_clauses':12,'transient_invariant_clauses':11,'preserved_author_checker_failures':1,'preserved_author_source_lookup_failures':1,
    'source_only':True,'compiler_kernel_or_original_access':False,'proof_acceptance':False,'full_port_complete':False})
write('source-anchors-v1.json',{'schema':'f9_typed_sequence_independent_source_anchors_v1','anchors':anchors,'source_only':True,'full_port_complete':False})
write('retained-input-pins-v1.json',{'schema':'f9_typed_sequence_independent_retained_pins_v1','files':[PINS[p]for p in sorted(PINS)],'all_rehashed_unchanged':True,'full_port_complete':False})
print(json.dumps({'modules':899,'edges':9082,'input_pins':1042,'uncompiled_scripts':2,
    'all_eighteen_prior_modules_unchanged':True,'uncompiled_tactic_status_remains_open':True,'source_only':True,'full_port_complete':False}))
