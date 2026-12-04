#!/usr/bin/env python3
"""Independent source/text-only F4 audit. No proof-tool imports or executions."""
import datetime,hashlib,json,pathlib,re
R=pathlib.Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'
OUT=C/'evidence/name-promotion-memo-f4-independent-source-v1';OUT.mkdir(exist_ok=True)
def digest(b):return hashlib.sha256(b).hexdigest()
def read(p):return pathlib.Path(p).read_bytes()
def obj(p):return json.loads(read(p))
def write(name,v):(OUT/name).write_text(json.dumps(v,indent=2,sort_keys=True)+'\n')
def strip_comments(s):
 out=[];depth=0;i=0;quoted=False
 while i<len(s):
  pair=s[i:i+2]
  if not quoted and pair=='(*':depth+=1;out.append('  ');i+=2
  elif depth and pair=='*)':depth-=1;out.append('  ');i+=2
  elif depth:out.append('\n' if s[i]=='\n' else ' ');i+=1
  else:
   if s[i]=='"':
    if quoted and pair=='""':out.append(pair);i+=2;continue
    quoted=not quoted
   out.append(s[i]);i+=1
 assert depth==0
 return ''.join(out)
def imports(s):
 s=strip_comments(s); result=set()
 for m in re.finditer(r'\b(?:From\s+(\S+)\s+)?Require\s+(?:Import\s+|Export\s+)?([^.;]+)\.',s):
  prefix=m.group(1)
  if prefix not in (None,'ConLeche'):continue
  for token in m.group(2).split():result.add(token.removeprefix('ConLeche.'))
 return sorted(result)
anchors={
 'persistent-anon-f3-root-source-review-v1.json':'02bb10cf710767ef089c0d622aac0d7a3bc7f2b6000dd6c61fda27619d32eb70',
 'recursive-name-promotion-root-design-review-v1.json':'eb8bfc6d93f6b40ac569368af6dbca663f40dabe7ada56d0b843eeb3c50e5ab7',
 'name-promotion-memo-f4-source-preparation-v1.json':'7c11465781c14c72f450da7fa50e96b8222a767167137433c1b3534e0c7b7717',
 'evidence/name-promotion-memo-f4-source-v1/manifest.json':'4735c1b568b58e7d01a16ce4ce2aef6205b2458a49da278492364886ad8275be',
 'name-promotion-memo-f4-linux-dependencies-v1.json':'8afbaf4a54929c7f9b24d43b98fbbdc2a5b481586347f7ce417c7d43cbbac7d5',
 'name-promotion-memo-f4-linux-source-pins-v1.json':'a33d56e0cd8809794767d550cbab8674e8c24c55f98cd77569248690fa1c91f3'}
root=obj(C/'persistent-anon-f3-root-source-review-v1.json');plan=obj(C/'name-promotion-memo-f4-linux-dependencies-v1.json');pins=obj(C/'name-promotion-memo-f4-linux-source-pins-v1.json');manifest=obj(C/'evidence/name-promotion-memo-f4-source-v1/manifest.json');declarations=obj(C/'evidence/name-promotion-memo-f4-source-v1/declaration-statements.json')
expected=dict(root['checked_files']);assert len(expected)==root['checked_inputs']==898
for p,h in anchors.items():expected[str(C/p)]=h
for p,h in manifest['files'].items():expected[str(R/p)]=h
for name,row in plan['modules'].items():
 p=pathlib.Path(row['path']);p=p if p.is_absolute() else R/p
 expected[str(p)]=row['sha256']
for p in ['evidence/name-promotion-memo-f4-preparation-attempt01.json','evidence/name-promotion-memo-f4-preparation-attempt01.py']:
 expected[str(C/p)]=digest(read(C/p))
for p in expected:
 path=pathlib.Path(p)
 assert path.suffix in {'.v','.json','.py','.md','.lean'},p
 assert path.is_relative_to(R) or (path.parent==pathlib.Path('/workspace/.proof-native/linux-generated') and path.suffix=='.v') or (path.is_relative_to('/workspace/upstream-con-agua') and path.suffix=='.lean'),p
before={p:digest(read(p)) for p in expected};write('checked-inputs-before.json',before)
assert before==expected,[(p,h,before[p]) for p,h in expected.items() if before[p]!=h]
# Preserve exact baseline source before independently managed root correction.
old=R/'rocq/AguaLArenaNameLiveSliceFrame.v';(OUT/'AguaLArenaNameLiveSliceFrame.review-baseline.v').write_bytes(read(old))
assert digest(read(old))=='bccf4d56c8ac60dd1d999ee49ec982baf29b27998cc66a7008d47a109c21dc94'
mods=plan['modules'];assert len(mods)==len(plan['order'])==plan['module_count']==855
assert set(pins)==set(mods)==set(plan['order']);assert len(set(plan['order']))==855
parsed={};source_text={}
for name,row in mods.items():
 p=pathlib.Path(row['path']);p=p if p.is_absolute() else R/p
 source_text[name]=read(p).decode();parsed[name]=imports(source_text[name])
 assert row['sha256']==pins[name]
 assert parsed[name]==row['imports'],(name,parsed[name],row['imports'])
 assert all(n in mods for n in parsed[name]),name
assert sum(map(len,parsed.values()))==8369
position={n:i for i,n in enumerate(plan['order'])}
assert all(position[d]<position[n] for n,ds in parsed.items() for d in ds)
seen=set()
def close(n):
 if n in seen:return
 seen.add(n)
 for d in parsed[n]:close(d)
for t in plan['targets']:close(t)
assert seen==set(mods)
oldplans={}
for tag,n in [('persistent-anon-f3',751),('persistent-number-f2',739),('persistent-name-f1',696),('persistent-string-promotion',694)]:
 d=obj(C/(tag+'-linux-dependencies-v1.json'));assert len(d['modules'])==n
 assert all(mods[k]==v for k,v in d['modules'].items())
 assert plan['order'][:n]==d['order'];assert plan['targets'][:len(d['targets'])]==d['targets']
 oldplans[tag]={'module_count':n,'rows_order_targets_exactly_preserved':True}
new_names=set(declarations);assert len(new_names)==5;assert set(plan['targets'][-5:])==new_names
newstats={}
for name,d in declarations.items():
 s=source_text[name];plain=strip_comments(s)
 statements={m.group(2):m.group(0).split('Proof.')[0].strip() for m in re.finditer(r'\b(Lemma|Theorem|Corollary)\s+(\w+)\b(?:(?!\b(?:Lemma|Theorem|Corollary)\b).)*?\bProof\.',plain,re.S)}
 assert set(statements)==set(d['statements']),(name,set(statements)^set(d['statements']))
 for declaration,stmt in d['statements'].items():assert statements[declaration]==stmt['text'] and digest(stmt['text'].encode())==stmt['sha256'],declaration
 prints=re.findall(r'\bPrint\s+Assumptions\s+([\w.]+)\s*\.',plain)
 assert prints==d['print_assumptions_targets'];assert set(prints)=={name+'.'+n for n in statements}
 assert not re.search(r'\b(Admitted|admit|Axiom|Axioms|Parameter|Parameters|Abort|native_cast_no_check|functional_extensionality|FunctionalExtensionality|ClassicalEpsilon)\b',plain),name
 count=len(re.findall(r'\bProof\.',plain));qed=len(re.findall(r'\bQed\.',plain));assert count==qed==d['proof_qed_pairs']==len(prints)
 assert len(s.splitlines())==d['line_count'];assert digest(s.encode())==d['sha256'];assert parsed[name]==d['direct_imports']
 newstats[name]={'lines':len(s.splitlines()),'proof_qed_scripts':count,'print_assumptions_commands':len(prints),'sha256':d['sha256']}
assert sum(x['lines'] for x in newstats.values())==698;assert sum(x['proof_qed_scripts'] for x in newstats.values())==58
failure=obj(C/'evidence/name-promotion-memo-f4-preparation-attempt01.json');assert failure['actual_proof_failure'] is False and failure['source_output_directory_created'] is False and failure['proof_tools_executed'] is False
assert digest(read(R/failure['script']))==failure['script_sha256']
after={p:digest(read(p)) for p in expected};write('checked-inputs-after.json',after);assert before==after
write('audit.json',{'schema':'name_promotion_memo_f4_independent_source_audit_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':len(expected),'inherited_f3_checked_files':898,'source_modules':855,'local_import_edges':8369,'new_sources':newstats,'oldplans':oldplans,'closure_matches_targets':True,'topological_order_valid':True,'before_after_equal':True,'declarations_and_print_assumptions_text_checked':True,'source_admission_and_extensionality_scan_clear':True,'preserved_preparation_typeerror_not_proof_failure':True,'proof_tools_executed':False,'actual_dependency_comparison_performed':False,'actual_job_started':False,'proof_acceptance':False,'execution_authorization':False,'full_port_complete':False})
print(json.dumps({'checked_files':len(expected),'source_modules':855,'local_import_edges':8369,'new_proof_scripts':58,'new_lines':698,'before_after_equal':True,'proof_tools_executed':False,'audit':str(OUT/'audit.json')}))
