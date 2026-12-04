"""Independent retained-source B2/B3 review, without any proof tool or runtime read."""
import copy,hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
A=E/'name-promotion-arm-reads-f8b23-source-v1';O=E/'name-promotion-arm-reads-f8b23-independent-source-v1'
NEW=['AguaLArenaTypedNamePromotionArm','AguaLArenaNamePromotionActualReads']
READS={}
def require(ok,msg):
 if not ok:raise ValueError(msg)
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p,expected=None):
 require(p.is_relative_to(R)and p.resolve()==p,'retained repository path only')
 def identity():
  s=p.stat();return[s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
 before=identity();b=p.read_bytes();require(identity()==before and before[3]==1,'snapshot changed')
 r=dict(sha256=sha(b),bytes=len(b),identity=before)
 require(expected is None or r['sha256']==expected,'source hash '+str(p))
 require(str(p)not in READS or READS[str(p)]==r,'input changed')
 READS[str(p)]=r;return b
def obj(p,expected=None):return json.loads(read(p,expected))
def validate(plan,pins,base,sources,imports):
 rows=plan['modules'];require(plan['module_count']==len(rows)==len(plan['order'])==874,'count')
 require(plan['order']==base['order']+NEW and plan['targets']==base['targets']+NEW,'exact appended order/targets')
 require(set(rows)==set(base['modules'])|set(NEW)and len(set(plan['order']))==874,'module identities')
 require(pins=={n:r['sha256']for n,r in rows.items()},'complete pins')
 for n,r in base['modules'].items():require(rows[n]==r,'old row changed '+n)
 for k in set(plan)-{'modules','module_count','order','targets'}:require(plan[k]==base[k],'inherited plan field')
 seen=set()
 for n in plan['order']:
  r=rows[n];require(sha(sources[n])==r['sha256'],'pinned source '+n)
  require(imports(sources[n].decode())==r['imports'],'independent import parse '+n)
  require(set(r['imports'])<=seen,'topology '+n);seen.add(n)
 pending=list(plan['targets']);reached=set()
 while pending:
  n=pending.pop()
  if n not in reached:reached.add(n);pending+=rows[n]['imports']
 require(reached==set(rows),'exact complete target closure')
def main():
 read(Path(__file__).resolve())
 b1review=obj(C/'name-promotion-interner-memo-f8b1-independent-source-review-v1.json','6b508ea8c155086522add16d1c582e4b12e6cfb16e71f50995e62dbb598c3518')
 b1manifest=obj(E/'name-promotion-interner-memo-f8b1-independent-source-v1/manifest.json','54968bab0a67f42410393f0b6e0dddab0c015ed9daf018fe99a27a81f96f6edc')
 for name,r in b1manifest['files'].items():require(len(read(R/name,r['sha256']))==r['bytes'],'B1 manifest size')
 prior=obj(E/'name-promotion-interner-memo-f8b1-independent-source-v1/checks.json')
 for name,r in prior['checked_inputs'].items():
  require(len(read(Path(name),r['sha256']))==r['bytes'],'prior size')
  require(READS[name]['identity']==r['identity'],'prior snapshot identity')
 parser=E/'review-name-promotion-interner-memo-f8b1-source-v1.py'
 ns={'__name__':'retained_independent_source_parser'}
 exec(compile(read(parser),'<retained independent source parser>','exec'),ns)
 imports=ns['imports'];mask=ns['mask']
 manifest=obj(A/'manifest.json','fa4cd6d4667eaae807d431806f200be86aa3eac119d2c530510ecdfb75aef01f')
 for p,h in manifest['files'].items():read(Path(p),h)
 prep=obj(C/'name-promotion-arm-reads-f8b23-source-preparation-v1.json','e9ee9a419b16a8fea90c4f9a0057f7103ba7d22bc3d686bfddc59511e685331f')
 controls=obj(A/'controls-before.json');require(controls==obj(A/'controls-after.json'),'author control identities')
 for p,h in controls.items():read(Path(p),h)
 plan=obj(C/'name-promotion-arm-reads-f8b23-linux-dependencies-v1.json','84b9a84729c4c1188d0f8112d4ce250457cf20bff39ccf705b364023fbb0562f')
 pins=obj(C/'name-promotion-arm-reads-f8b23-linux-source-pins-v1.json','dfa4a83872636a1bf3b7580cc080267a98fa59bd2f6abd3ef65d791b1739c6ad')
 base=obj(C/'name-promotion-interner-memo-f8b1-linux-dependencies-v1.json','26dd4db435d8b8d0ad7fe9e009ca40a8311ef4748bca0fb366bc7ac75cb2fe64')
 basepins=obj(C/'name-promotion-interner-memo-f8b1-linux-source-pins-v1.json','95bbd61f0869dff6eb7afd0fc621dc239bc735734283e69c55257706f22c3090')
 require(basepins=={n:r['sha256']for n,r in base['modules'].items()},'old pins')
 sources={};resolved={};provenance=prep['generated_source_resolution']
 for n,r in plan['modules'].items():
  p=Path(r['path']);p=p if p.is_absolute()else R/p
  if not p.is_relative_to(R):
   require(str(p)in provenance,'unapproved external provenance label')
   x=provenance[str(p)];require(x['expected_sha256']==r['sha256']and x['live_source_read']is False,'retained generated provenance')
   p=Path(x['retained_snapshot'])
  sources[n]=read(p,r['sha256']);resolved[str(p)]=r['sha256']
 validate(plan,pins,base,sources,imports)
 require(obj(A/'source-before.json')==obj(A/'source-after.json')==resolved,'author source inventories')
 require(sum(len(r['imports'])for r in plan['modules'].values())==8640 and len(plan['targets'])==39,'edge/target counts')
 declarations={};proof_count=0;line_count=0
 for n in NEW:
  text=sources[n].decode();clean=mask(text);rows={};line_count+=len(text.splitlines())
  count=len(re.findall(r'\bProof\.',clean));proof_count+=count
  require(count==len(re.findall(r'\bQed\.',clean))==prep['sources'][n]['proofs'],'proof terminators')
  require(not re.search(r'\b(?:Admitted|Axiom|Parameter|Conjecture|admit)\b',clean),'new assumption declaration')
  for m in re.finditer(r'(?m)^(Definition|Theorem|Lemma) (\w+)\b',text):
   if m[1]=='Definition':s=text[m.start():].split('\n\n',1)[0].strip()
   else:s=text[m.start():text.index('Proof.',m.end())].strip()
   rows[m[2]]=dict(text=s,sha256=sha(s.encode()))
  require(rows==prep['sources'][n]['declarations'],'exact new declarations '+n);declarations[n]=rows
 require(line_count==291 and proof_count==10,'source size')
 arm=declarations[NEW[0]]['nPromoteArmChecked']['text'];finish=declarations[NEW[0]]['nPromoteArmFinish']['text']
 require(arm.count('nPromoteChecked hashes fuel memo st parent')==2,'exact unchanged child calls')
 require(arm.count('nStoreView st h')==1 and 'persistent h'not in arm and 'memo h'not in arm and 'namePromotionMemoBind'not in arm+finish,'no outer shortcut/probe/bind in arm')
 require('Fixpoint'not in mask(sources[NEW[0]].decode()),'no new recursive evaluator')
 require('Some(memo,result,after)'in finish,'unbound arm memo')
 equation=declarations[NEW[0]]['n_promote_succ_arm']['text']
 require(equation.count('namePromotionMemoBind nextMemo h result')==1,'one outer-key bind')
 require('nPromoteArmChecked hashes O memo st h='in declarations[NEW[0]]['n_promote_arm_anon_zero']['text'],'anon zero')
 put=declarations[NEW[1]]['pn_put_after_assigned_probe']['text'];premises=put.split('exists found slot steps',1)[0]
 require('memoFindModel'not in premises and 'NameMemoWriteFrame'not in premises and 'found=W 0'not in premises,'no model/frame/second-miss input')
 require('(found=W 0 \\/ found=W 1)'in put,'both second probe branches')
 require('(setLocs probeMiddle[2;3;4]probeValues)=Ok(values,final)'in premises,'actual assigned put state')
 cases=[]
 for title,mut in [
  ('change_inherited_B1_source',lambda p,pi:p['modules']['AguaLArenaNamePromotionInternerMemo'].__setitem__('sha256','0'*64)),
  ('restore_stale_PersistentOps',lambda p,pi:p['modules']['AguaLArenaTypedNamePersistentOps'].__setitem__('sha256','805e7aaf0b864bbbebafe7e19dac2c90dfbd36c84af9e524b2be1891e8f785a9')),
  ('omit_new_pin',lambda p,pi:pi.pop(NEW[0])),('drop_new_target',lambda p,pi:p['targets'].pop()),
  ('swap_new_order',lambda p,pi:p['order'].__setitem__(slice(-2,None),list(reversed(NEW)))),
  ('omit_new_import',lambda p,pi:p['modules'][NEW[1]]['imports'].pop())]:
  p=copy.deepcopy(plan);pi=copy.deepcopy(pins);mut(p,pi)
  try:validate(p,pi,base,sources,imports)
  except ValueError:cases.append(dict(name=title,result='rejected'))
  else:raise ValueError('mutated source map accepted '+title)
 for p,r in list(READS.items()):read(Path(p),r['sha256'])
 O.mkdir(exist_ok=False)
 report=dict(schema='name_promotion_arm_reads_f8b23_independent_source_checks_v1',checked_inputs=READS,checked_file_count=len(READS),
  inherited_B1_review_inputs=919,inherited_rows_preserved=872,new_modules=NEW,module_count=874,local_edges=8640,targets=39,
  exact_target_closure_topology_pins_and_imports_reconstructed=True,independent_parser_reused_from_pinned_reviewer_B1=True,
  mutation_refusals=cases,lines=291,proof_scripts=10,exact_declarations=declarations,generated_source_resolution=provenance,
  actual_generated_paths_opened=False,arm_no_original_key_bind_or_memo_probe_or_persistence_test=True,
  unchanged_F6_child_evaluator_used=True,anonymous_zero_retained=True,assigned_second_probe_both_branches=True,
  all_inputs_unchanged=True,actual_compiler_kernel_coqdep_runtime_or_artifact_or_process_or_lock=False,
  proof_acceptance=False,execution_authorization=False,full_port_complete=False)
 b=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode();(O/'checks.json').write_bytes(b)
 print(json.dumps(dict(checked_files=len(READS),module_count=874,edges=8640,targets=39,negative_cases=len(cases),checks_sha256=sha(b))))
if __name__=='__main__':main()
