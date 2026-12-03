import ast,datetime,hashlib,json,subprocess,sys,tempfile,time
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');D=Path('/workspace/.proof-native/linux-generated');S=R/'verification/x64';C=S/'checker-typed-name-string-projection-checkpoint.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(C)=='29e092855e613083e25bba4efc3be18712504b3565cddda538dd30a835b925b5'
c=json.loads(C.read_text());pairs={**c['dependencies'],**c['targets']};wanted={n for n in pairs if not(R/'rocq'/(n+'.v')).exists()};stage=Path(tempfile.mkdtemp(prefix='conagua-all-sources-',dir=D.parent));base=stage/'base';base.mkdir()
selected=[]
for rel in c['files']:
 p=Path(rel)
 if p.parent!=Path('verification/x64') or not p.name.endswith('_checker.py') or p.name.startswith(('verify','compile','review')):continue
 assert sha(R/rel)==c['files'][rel],rel
 tree=ast.parse((R/rel).read_text())
 assert not any(isinstance(n,ast.Import) and any(a.name in ['subprocess','os']for a in n.names)for n in ast.walk(tree)),rel
 selected.append(p.name)
basecmd=[['embed_artifact.py'],['embed_checker.py',str(R/'con-agua-hol-light/artifact/staged')],['compare_checker_code.py'],['checker_obligations.py'],['link_checker_artifact.py'],['abi_checker.py'],['inline_checker.py',str(R/'con-agua-hol-light/artifact/staged')]]
base_names={x[0]for x in basecmd};rows=[];alloutputs={};failures=[];mismatch=[]
commands=[]
for cmd in basecmd:
 args=[sys.executable,str(S/cmd[0]),*cmd[1:],str(base)]
 if cmd[0]=='compare_checker_code.py':args+=['--count','1819']
 commands.append((cmd[0],base,args))
for name in sorted(set(selected)-base_names):
 out=stage/Path(name).stem;out.mkdir();commands.append((name,out,[sys.executable,str(S/name),str(out)]))
print('Starting',len(commands),'source generators; staging',stage,flush=True)
for i,(name,out,args)in enumerate(commands,1):
 assert sha(S/name)==c['files']['verification/x64/'+name],name
 started=time.monotonic();result=subprocess.run(args,cwd=R,capture_output=True,text=True);(stage/(name+'.stdout')).write_text(result.stdout);(stage/(name+'.stderr')).write_text(result.stderr)
 row={'generator':'verification/x64/'+name,'generator_sha256':sha(S/name),'argv':args,'exit_code':result.returncode,'seconds':time.monotonic()-started,'stdout_file':str(stage/(name+'.stdout')),'stderr_file':str(stage/(name+'.stderr')),'outputs':{}}
 if result.returncode:failures.append(name)
 else:
  for p in out.glob('*.v'):
   actual=sha(p);row['outputs'][p.name]=actual
   if p.stem not in wanted:continue
   if actual!=pairs[p.stem]['source_sha256']:
    mismatch.append({'generator':name,'module':p.stem,'actual':actual,'expected':pairs[p.stem]['source_sha256']});continue
   target=D/p.name
   if target.exists():assert sha(target)==actual,(target,'preserve conflict')
   else:
    with target.open('xb')as f:f.write(p.read_bytes())
   alloutputs[p.stem]=actual
 rows.append(row)
 if i%25==0:print(i,'/',len(commands),'matched so far',len(alloutputs),'failures',len(failures),'mismatches',len(mismatch),flush=True)
left=[]
for n in sorted(wanted):
 p=D/(n+'.v')
 if not p.exists()or sha(p)!=pairs[n]['source_sha256']:left.append(n)
receipt={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'source reconstruction only; no compiler/kernel/proof acceptance','full_port_complete':False,'checkpoint_sha256':sha(C),'expected_generated_count':len(wanted),'matched_generated_count':len(wanted)-len(left),'still_missing':left,'generator_failures':failures,'mismatched_generated_outputs':mismatch,'commands':rows,'staging_directory':str(stage),'output_directory':str(D)}
p=R/'verification/cloud/conagua-all-source-recovery-v1.json'
with p.open('x')as f:json.dump(receipt,f,indent=2);f.write('\n')
print('DONE',len(wanted)-len(left),'of',len(wanted),'missing',left,'failures',failures,'mismatches',mismatch,flush=True)
