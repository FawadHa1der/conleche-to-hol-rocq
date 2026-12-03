from pathlib import Path
import ast,difflib,hashlib,json,subprocess,sys
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port');N=R.parent/'.proof-native'
def sha(p):
 with Path(p).open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def put(p,v):assert not p.exists();p.write_text(json.dumps(v,indent=2)+'\n')
packet=Path('/tmp/x64-install-value-protection-source-proposal.json')
assert sha(packet)=='f436eb233aaf204178baaaefaf81424dcf86bf02fb1e68a90df3ace7f954b43e'
p=json.loads(packet.read_text())
oldp=Path('/tmp/x64-erec-record-fields-native-firstcheck.py')
assert sha(oldp)=='d2431c84f699455cdbc2293e6dd87066aa59b290ecb14ebca016ffe9378f4110'
work=N/'x64-install-value-protection-work';assert not work.exists();work.mkdir()
for n,v in p['sources'].items():assert sha(v['path'])==sha(v['snapshot'])==v['sha256'],n
old=oldp.read_text();s=old;replacements=[]
def replace(a,b):
 global s
 assert a in s,a
 replacements.append([a,b]);s=s.replace(a,b)
for suffix in ['work','generated','firstchecks']:replace('x64-erec-record-fields-'+suffix,'x64-install-value-protection-'+suffix)
replace('verification/x64/checker-erec-enclosing-checkpoint.json','verification/x64/checker-erec-record-fields-checkpoint.json')
replace("ENCLOSING_OBJECTS = NATIVE / 'x64-erec-enclosing5522'","ENCLOSING_OBJECTS = NATIVE / 'x64-erec-enclosing5522'\nFIELDS_OBJECTS = NATIVE / 'x64-erec-record-fields5530'")
replace(next(line for line in s.splitlines()if line.startswith('MODULES = ')),'MODULES = '+repr(p['ordered_targets']))
replace('c2c948bb945df2f01b585f49b3fa4bb7d28875040a0561d3a46e9a3ff6bdfe38',p['prior_checkpoint_sha256'])
replace('len(pairs) == 5522','len(pairs) == 5530');replace("len(prior['canonical_object_stores']) == 6","len(prior['canonical_object_stores']) == 7")
replace('[str(PRIOR_OBJECTS),str(IMPORT_OBJECTS),str(SELECTION_OBJECTS),str(CALL_OBJECTS),str(CALLEE_OBJECTS),str(ENCLOSING_OBJECTS)]','[str(PRIOR_OBJECTS),str(IMPORT_OBJECTS),str(SELECTION_OBJECTS),str(CALL_OBJECTS),str(CALLEE_OBJECTS),str(ENCLOSING_OBJECTS),str(FIELDS_OBJECTS)]')
replace('[PRIOR_OBJECTS,IMPORT_OBJECTS,SELECTION_OBJECTS,CALL_OBJECTS,CALLEE_OBJECTS,ENCLOSING_OBJECTS], [5377,120,1,8,8,8]','[PRIOR_OBJECTS,IMPORT_OBJECTS,SELECTION_OBJECTS,CALL_OBJECTS,CALLEE_OBJECTS,ENCLOSING_OBJECTS,FIELDS_OBJECTS], [5377,120,1,8,8,8,8]')
replace("'-R', str(ENCLOSING_OBJECTS), 'ConLeche', '-R', '.', 'ConLeche'","'-R', str(ENCLOSING_OBJECTS), 'ConLeche', '-R', str(FIELDS_OBJECTS), 'ConLeche', '-R', '.', 'ConLeche'")
replace("'prior_pairs': 5522","'prior_pairs': 5530")
back=s
for a,b in reversed(replacements):assert b in back;back=back.replace(b,a)
assert back==old
of={x.name:x for x in ast.parse(old).body if isinstance(x,ast.FunctionDef)};nf={x.name:x for x in ast.parse(s).body if isinstance(x,ast.FunctionDef)}
assert of.keys()==nf.keys()
for n in of:
 if n not in ['verify','check']:assert ast.dump(of[n])==ast.dump(nf[n]),n
assert ast.dump(next(x for x in ast.walk(of['check'])if isinstance(x,ast.Try)))==ast.dump(next(x for x in ast.walk(nf['check'])if isinstance(x,ast.Try)))
helper=Path('/tmp/x64-install-value-protection-native-firstcheck.py');assert not helper.exists();helper.write_text(s)
diff=Path('/tmp/x64-install-value-protection-firstcheck-driver.diff');assert not diff.exists();diff.write_text(''.join(difflib.unified_diff(old.splitlines(True),s.splitlines(True),fromfile=str(oldp),tofile=str(helper))))
result=subprocess.run([sys.executable,str(helper)],capture_output=True,text=True,cwd=R);assert result.returncode==0,(result.stdout,result.stderr)
proposal=Path('/tmp/x64-install-value-protection-native-firstcheck-proposal.json');assert not proposal.exists();proposal.write_text(result.stdout)
v=json.loads(result.stdout);assert v['source_hashes']=={n:x['sha256']for n,x in p['sources'].items()}
plan=Path('/tmp/x64-install-value-protection-firstcheck-source-plan.json')
put(plan,{'status':'Eleven source-only installation preservation/consumer targets proposed for guarded firstchecks; no compiler launched',
 'modules':p['ordered_targets'],'source_packet':str(packet),'source_packet_sha256':sha(packet),
 'sources':{n:x['path']for n,x in p['sources'].items()},'source_hashes':v['source_hashes'],
 'snapshot':str(N/'x64-install-value-protection-source'),'generated_directory':str(N/'x64-install-value-protection-generated'),
 'work_directory':str(work),'generators':p['generators'],
 'originals':{x['path']:{'sha256':x['sha256'],'raw_text':Path(x['snapshot']).read_text()}for x in p['sources'].values()}|{g:{'sha256':digest,'raw_text':Path(g).read_text()}for g,digest in p['generators'].items()},
 'helper':str(helper),'helper_sha256':sha(helper),'proposal':str(proposal),'proposal_sha256':sha(proposal),
 'predecessor_helper':str(oldp),'predecessor_helper_sha256':sha(oldp),'helper_diff':str(diff),'helper_diff_sha256':sha(diff),
 'exact_driver_replacements':replacements,'deriver':str(Path(__file__)),'deriver_sha256':sha(Path(__file__)),
 'command':['python3',str(helper),'--compile',*p['ordered_targets']],
 'prior_checkpoint':p['prior_checkpoint'],'prior_checkpoint_sha256':p['prior_checkpoint_sha256'],'prior_saved_commit':p['prior_saved_commit'],
 'resource_guards':v['guards'],'prelaunch_actual_free_kib':3355443,'additional_imports':0,
 'scope':p['scope'],'remaining_obligations':p['remaining_obligations'],'full_port_complete':False})
print(json.dumps({'plan':str(plan),'plan_sha256':sha(plan),'helper_sha256':sha(helper),'proposal_sha256':sha(proposal),'driver_diff_sha256':sha(diff)},indent=2))
