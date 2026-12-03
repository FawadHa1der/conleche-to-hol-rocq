from pathlib import Path
import re,json,hashlib
r=Path('port/hol-light');path=json.loads(Path('/tmp/container-full-fit-history-propagation-path.json').read_text());olds=path['dependency_order']
base={'source_history_state':'source_container_history_state','source_available_history_state':'source_container_history_state','source_ctor_history_install':'source_container_ctor_history_install','source_history_nonrecursive_formers':'source_container_history_nonrecursive_formers','source_history_recursive_formers':'source_container_history_recursive_formers'}
mods={**base,**{n:'source_container_'+n[7:] for n in olds}}
theorems={}
for n in olds:
 for th in re.findall(r'let\s+(SOURCE_[A-Z0-9_]+)\s*=',(r/(n+'.ml')).read_text()):theorems[th]='SOURCE_CONTAINER_'+th[7:]
for n in set(base.values())|{'source_container_history_services'}:
 for th in re.findall(r'let\s+(SOURCE_CONTAINER_[A-Z0-9_]+)\s*=',(r/(n+'.ml')).read_text()):theorems['SOURCE_'+th[len('SOURCE_CONTAINER_'):]]=th
entries=[]
for old in olds:
 new=mods[old];p=r/(new+'.ml');assert not p.exists();s=(r/(old+'.ml')).read_text()
 for a,b in mods.items():s=re.sub(r'\b'+a.capitalize()+r'\b',b.capitalize(),s)
 s=re.sub(r'\b(?:'+'|'.join(sorted(theorems,key=len,reverse=True))+r')\b',lambda m:theorems[m.group()],s)
 s=s.replace('source_historyState','source_containerHistoryState').replace('source_availableHistoryState','source_containerAvailableHistoryState').replace('source_recursorHistoryState','source_containerRecursorHistoryState').replace(old+'_theorems',new+'_theorems')
 s=s.replace('open Con_leche;;','open Con_leche;;\nopen Source_container_history_services;;',1)
 assert not re.search(r'\bsource_(?:historyState|availableHistoryState|recursorHistoryState)\b',s)
 p.write_text(s);entries.append({'old':old,'new':new,'exports':re.findall(r'let\s+(SOURCE_[A-Z0-9_]+)\s*=\s*prove',s),'source_sha256':hashlib.sha256(p.read_bytes()).hexdigest()})
groups=[entries[:4],entries[4:8],entries[8:12],entries[12:17],entries[17:]]
basecompile=Path('/tmp/hol-container-former-history-compile.py').read_text();baserun=Path('/tmp/hol-container-former-history-run.py').read_text();prior=[];manifest=[]
for i,es in enumerate(groups,1):
 co='container-history-fullfit'+str(i).zfill(2);names=[e['new'].capitalize() for e in es]
 c=basecompile.replace('container-former-history',co);c=re.sub(r'^names=.*$','names='+repr(names),c,flags=re.M)
 inc=['/tmp/conleche-container-former-history-debug','/tmp/conleche-container-nonrecursive-former-history-debug']+['/tmp/conleche-'+v+'-debug'for v in prior]+['/tmp/conleche-history-constructor-'+str(v).zfill(2)+'-debug'for v in range(4,14)]
 c=c.replace("'-I',str(d)",','.join("'-I',"+repr(v)for v in inc)+",'-I',str(d)",1)
 u=baserun.replace('container-former-history',co)
 extra=['container-former-history','container-nonrecursive-former-history']+prior
 needle="'container-history-growth']:";assert needle in u
 u=u.replace(needle,"'container-history-growth', "+', '.join(repr(v)for v in extra)+']:',1)
 if i==5:
  block="""# Exact generic full-fit lemmas only; the old broad accepted wrapper is not imported.
for n in ['Source_recursive_full_fit_mono','Source_recorded_full_fit_mono']:
 receipt=r/'verification/logs/hol-accepted-recursive-full-fit-checkpoint.json';pj=json.loads(receipt.read_text());src=r/'hol-light'/(n.lower()+'.ml');obj=b/(n.lower()+'.cmo');cmi=obj.with_suffix('.cmi')
 assert pj['status']=='target_kernel_passed_full_audit_pending'
 assert sha(r/pj['target_log'])==pj['target_log_sha256']
 assert sha(src)==pj['target_objects'][n]['.ml'];assert sha(obj)==pj['target_objects'][n]['.cmo'];assert sha(cmi)==pj['target_objects'][n]['.cmi']
 info=subprocess.check_output(['ocamlobjinfo',str(obj)],text=True);deps=info.split('Required globals:\\n')[1].split('Uses unsafe features:')[0].split();assert set(deps)<=loaded,(n,set(deps)-loaded)
 prerequisites.append({'unit':n,'checkpoint':str(receipt.relative_to(r)),'checkpoint_sha256':sha(receipt),'source_sha256':sha(src),'object_sha256':sha(obj),'interface_sha256':sha(cmi),'object':str(obj)})
 if n not in loaded:objects.append(str(obj));loaded.add(n)

"""
  u=u.replace('# Check the exact interfaces',block+'# Check the exact interfaces',1)
 for kind,s in [('compile',c),('run',u)]:
  p=Path('/tmp/hol-'+co+'-'+kind+'.py');assert not p.exists();p.write_text(s);compile(s,str(p),'exec')
 manifest.append({'cohort':co,'sources':es,'status':'host-staged; not compiled or proved','sealed_prerequisites':['container-history-services','container-history-growth','container-former-history'],'pending_prerequisites':['container-nonrecursive-former-history']+prior});prior.append(co)
Path('/tmp/container-fullfit-history-staged.json').write_text(json.dumps({'purpose':'Actual20-source dependency path to new-contract current FullFitMono; old sealed modules unchanged; no broad LFP state premise introduced.','groups':manifest},indent=2)+'\n')
print('HOST STAGED',len(entries),'sources in',len(groups),'bounded cohorts; none compiled/proved.')
