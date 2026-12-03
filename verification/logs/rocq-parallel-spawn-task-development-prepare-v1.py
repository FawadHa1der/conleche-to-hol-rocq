from pathlib import Path
import json,hashlib,re,difflib,sys,shutil,ast
W=Path.cwd();R=W/'port';L=R/'verification/logs';N=W/'.proof-native';S='rocq-parallel-spawn-task';n=int(sys.argv[1]);assert n in [2,3,4]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();load=lambda p:json.loads(Path(p).read_text())
def put(p,x):assert not p.exists(),p;p.write_text(json.dumps(x,indent=2)+'\n')
def write(p,x):assert not p.exists(),p;p.write_text(x)
oldP=L/(S+'-firstcheck-proposal-v1.json');base=load(oldP);oldH=L/(S+'-firstcheck-v1.py');orig=load(base['source_proposal']);allmods=base['new_modules'];passed={};preserved=dict(base['preserved_evidence'])
for i in range(1,n):
 rp=L/(S+f'-firstcheck-attempt{i}-checkpoint.json');rpv=load(rp);assert rpv['helper_exited_and_reaped'];lg=L/(S+f'-firstcheck-attempt{i}.log');assert not re.search('RESOURCE STOP|MONITOR ERROR',lg.read_text())
 for m in rpv['passed_modules']:passed[m]=rpv['outputs'][m]
 for x in L.glob(S+f'-firstcheck-attempt{i}*'):preserved[str(x)]=sha(x)
 for m in allmods:
  x=L/(S+f'-attempt{i}-'+m+'.v');assert x.exists();preserved[str(x)]=sha(x)
allsource={};retained={};diff=''
strip=lambda x:re.sub(r'Proof\..*?Qed\.','Proof. BODY Qed.',x,flags=re.S)
for m in allmods:
 row=dict(orig['sources'][m]);path=R/'rocq'/(m+'.v');current=path.read_text();assert strip(current)==strip(row['source_text']),m
 assert current.count('Proof.')==current.count('Qed.')==len(row['planned_theorems'])
 diff+=''.join(difflib.unified_diff(row['source_text'].splitlines(True),current.splitlines(True),fromfile='frozen-v1/'+m+'.v',tofile='attempt'+str(n)+'/'+m+'.v'))
 row.update(source_text=current,sha256=sha(path),lines=len(current.splitlines()));allsource[m]=row
 snap=L/(S+f'-attempt{n}-'+m+'.v');assert not snap.exists();shutil.copyfile(path,snap);preserved[str(snap)]=sha(snap)
 if m in passed:
  assert sha(path)==passed[m]['.v'];vo=N/'build'/(m+'.vo');assert sha(vo)==passed[m]['.vo']
  retained[m]={'source_path':str(path),'source_sha256':sha(path),'build_source_path':str(N/'build'/(m+'.v')),'object_path':str(vo),'object_sha256':sha(vo)}
 else:assert not(N/'build'/(m+'.vo')).exists(),m
mods=[m for m in allmods if m not in passed];assert mods
SP=L/(S+f'-development-source-binding-attempt{n}.json');sp=dict(orig);sp.update(sources=allsource,status='root_bounded_proof_only_development_variant_uncompiled',root_bounded_grant={'max_additional_attempts':3,'allowed_attempt_numbers':[2,3,4],'only_proof_body_changes':True,'no_statement_definition_import_premise_or_axiom_change':True,'no_kernel_or_git_grant':True},retained_local_pairs=retained)
put(SP,sp);dp=L/(S+f'-development-attempt{n}.diff');write(dp,diff);preserved[str(dp)]=sha(dp);preserved[str(SP)]=sha(SP);preserved[str(oldP)]=sha(oldP);preserved[str(oldH)]=sha(oldH)
p=dict(base);p.update(status='bounded_development_attempt_prepared_no_launch',source_proposal=str(SP),source_proposal_sha256=sha(SP),sources={m:allsource[m]for m in mods},all_sources=allsource,new_modules=mods,full_cohort_order=allmods,retained_local_pairs=retained,attempt_number=n,proof_body_only_gate=True,original_proposal=str(oldP),original_proposal_sha256=sha(oldP),original_source_binding=base['source_proposal'],original_source_binding_sha256=base['source_proposal_sha256'],wrapper_template=str(oldH),wrapper_template_sha256=sha(oldH),preserved_evidence=preserved)
for key,suffix in [('log','.log'),('receipt','-checkpoint.json'),('stdoutstderr','-stdoutstderr.log')]:p[key]=str(L/(S+f'-firstcheck-attempt{n}'+suffix));assert not Path(p[key]).exists()
p['command']=['python3',p['strict_builder'],'--prior-checkpoint',p['prior_checkpoint'],'--log',p['log'],'--time']+mods
P=L/(S+f'-firstcheck-proposal-v{n}.json');put(P,p)
h=oldH.read_text().replace(S+'-firstcheck-proposal-v1.json',P.name).replace(sha(oldP),sha(P))
insert="""def verify_retained():
 for name,row in p['retained_local_pairs'].items():
  assert name not in p['new_modules']
  assert sha(row['source_path'])==sha(row['build_source_path'])==row['source_sha256']
  assert sha(row['object_path'])==row['object_sha256']
verify_retained()
"""
h=h.replace("log=Path(p['log']);",insert+"log=Path(p['log']);")
h=h.replace("d['passed_modules']=", "verify_retained();d['retained_local_pairs_verified']=p['retained_local_pairs']\nd['passed_modules']=")
H=L/(S+f'-firstcheck-v{n}.py');ast.parse(h);write(H,h)
print(json.dumps({'attempt':n,'proposal':sha(P),'wrapper':sha(H),'modules':mods,'retained':list(retained),'sources':{m:r['sha256']for m,r in allsource.items()}},indent=2))
