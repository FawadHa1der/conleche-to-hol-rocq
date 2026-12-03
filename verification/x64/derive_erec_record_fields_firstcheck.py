from pathlib import Path
import ast,difflib,hashlib,json,subprocess,sys
R=Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port');N=R.parent/'.proof-native'
def sha(p):
 with Path(p).open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def put(p,v):assert not p.exists();p.write_text(json.dumps(v,indent=2)+'\n')
sourcepacket=Path('/tmp/x64-erec-record-fields-source-proposal.json');assert sha(sourcepacket)=='8581efead939743bd969378597d36d24e4a86cca90c030242777eb4893cbf7df'
p=json.loads(sourcepacket.read_text());review=Path('/tmp/x64-erec-record-fields-root-source-review-v1.json');assert sha(review)=='922db618b4854657f24f8809e8dcc5def8782cf6784c8b41c64c6b20fffef47e'
oldp=Path('/tmp/x64-erec-enclosing-native-firstcheck.py');assert sha(oldp)=='8a1bd0001ed5c0f51c81398fc5cf67ec5b5c6a2f7176fb355373f9e99e68e0f5'
work=N/'x64-erec-record-fields-work';assert not work.exists();work.mkdir()
for n,v in p['sources'].items():assert sha(v['path'])==sha(v['snapshot'])==v['sha256'],n
old=oldp.read_text();s=old;replacements=[]
def replace(a,b):
 global s
 assert a in s,a
 replacements.append([a,b]);s=s.replace(a,b)
for suffix in ['work','generated','firstchecks']:replace('x64-erec-enclosing-'+suffix,'x64-erec-record-fields-'+suffix)
replace('verification/x64/checker-erec-callees-checkpoint.json','verification/x64/checker-erec-enclosing-checkpoint.json')
replace("CALLEE_OBJECTS = NATIVE / 'x64-erec-callees5514'","CALLEE_OBJECTS = NATIVE / 'x64-erec-callees5514'\nENCLOSING_OBJECTS = NATIVE / 'x64-erec-enclosing5522'")
oldmodules=next(line for line in s.splitlines()if line.startswith('MODULES = '));replace(oldmodules,'MODULES = '+repr(p['ordered_targets']))
replace('71e542a95f52815b1a9c9056164788ddeaa449c8aa43810622a705832f2ec394',p['prior_checkpoint_sha256'])
replace('len(pairs) == 5514','len(pairs) == 5522');replace("len(prior['canonical_object_stores']) == 5","len(prior['canonical_object_stores']) == 6")
replace('[str(PRIOR_OBJECTS),str(IMPORT_OBJECTS),str(SELECTION_OBJECTS),str(CALL_OBJECTS),str(CALLEE_OBJECTS)]','[str(PRIOR_OBJECTS),str(IMPORT_OBJECTS),str(SELECTION_OBJECTS),str(CALL_OBJECTS),str(CALLEE_OBJECTS),str(ENCLOSING_OBJECTS)]')
replace('[PRIOR_OBJECTS,IMPORT_OBJECTS,SELECTION_OBJECTS,CALL_OBJECTS,CALLEE_OBJECTS], [5377,120,1,8,8]','[PRIOR_OBJECTS,IMPORT_OBJECTS,SELECTION_OBJECTS,CALL_OBJECTS,CALLEE_OBJECTS,ENCLOSING_OBJECTS], [5377,120,1,8,8,8]')
replace("'-R', str(CALLEE_OBJECTS), 'ConLeche', '-R', '.', 'ConLeche'","'-R', str(CALLEE_OBJECTS), 'ConLeche', '-R', str(ENCLOSING_OBJECTS), 'ConLeche', '-R', '.', 'ConLeche'")
replace("'prior_pairs': 5514","'prior_pairs': 5522")
back=s
for a,b in reversed(replacements):assert b in back;back=back.replace(b,a)
assert back==old
oldast={x.name:x for x in ast.parse(old).body if isinstance(x,ast.FunctionDef)};newast={x.name:x for x in ast.parse(s).body if isinstance(x,ast.FunctionDef)}
assert oldast.keys()==newast.keys()
for name in oldast:
 if name not in ['verify','check']:assert ast.dump(oldast[name])==ast.dump(newast[name]),name
oldcheck=next(x for x in ast.walk(oldast['check'])if isinstance(x,ast.Try));newcheck=next(x for x in ast.walk(newast['check'])if isinstance(x,ast.Try));assert ast.dump(oldcheck)==ast.dump(newcheck)
helper=Path('/tmp/x64-erec-record-fields-native-firstcheck.py');assert not helper.exists();helper.write_text(s)
diff=Path('/tmp/x64-erec-record-fields-firstcheck-driver.diff');assert not diff.exists();diff.write_text(''.join(difflib.unified_diff(old.splitlines(True),s.splitlines(True),fromfile=str(oldp),tofile=str(helper))))
result=subprocess.run([sys.executable,str(helper)],capture_output=True,text=True,cwd=R);assert result.returncode==0,(result.stdout,result.stderr)
proposal=Path('/tmp/x64-erec-record-fields-native-firstcheck-proposal.json');assert not proposal.exists();proposal.write_text(result.stdout)
v=json.loads(result.stdout);assert v['source_hashes']=={n:x['sha256']for n,x in p['sources'].items()}
plan=Path('/tmp/x64-erec-record-fields-firstcheck-source-plan.json')
put(plan,{'status':'Six manual field/readback sources and two generated instantiations proposed for guarded firstchecks only; no compiler launched','modules':p['ordered_targets'],'source_packet':str(sourcepacket),'source_packet_sha256':sha(sourcepacket),'root_source_review':str(review),'root_source_review_sha256':sha(review),'root_source_review_scope':'Six manual sources only; generated pair is frozen here for independent review','sources':{n:x['path']for n,x in p['sources'].items()},'source_hashes':v['source_hashes'],'snapshot':str(N/'x64-erec-record-fields-source'),'generated_directory':str(N/'x64-erec-record-fields-generated'),'work_directory':str(work),'generators':{p['generator']:p['generator_sha256']},'originals':{x['path']:{'sha256':x['sha256'],'raw_text':Path(x['snapshot']).read_text()}for x in p['sources'].values()}|{p['generator']:{'sha256':p['generator_sha256'],'raw_text':Path(p['generator']).read_text()}},'helper':str(helper),'helper_sha256':sha(helper),'proposal':str(proposal),'proposal_sha256':sha(proposal),'predecessor_helper':str(oldp),'predecessor_helper_sha256':sha(oldp),'helper_diff':str(diff),'helper_diff_sha256':sha(diff),'exact_driver_replacements':replacements,'deriver':str(Path(__file__)),'deriver_sha256':sha(Path(__file__)),'command':['python3',str(helper),'--compile',*p['ordered_targets']],'prior_checkpoint':p['prior_checkpoint'],'prior_checkpoint_sha256':p['prior_checkpoint_sha256'],'prior_saved_commit':p['prior_saved_commit'],'resource_guards':v['guards'],'prelaunch_actual_free_kib':3355443,'additional_imports':0,'scope':p['scope'],'remaining_obligations':p['remaining_obligations'],'full_port_complete':False})
print(json.dumps({'plan':str(plan),'plan_sha256':sha(plan),'helper_sha256':sha(helper),'proposal_sha256':sha(proposal),'driver_diff_sha256':sha(diff)},indent=2))
