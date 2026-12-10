"""New generation source/pin checks using only inherited fictional validator fixtures."""
import ast,copy,hashlib,json
from pathlib import Path
E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence');H=E/'persistent-string-promotion-final-absence-source-v3';OLD=E/'persistent-string-promotion-final-absence-source-v2'
source=(H/'collector.py').read_bytes();assert hashlib.sha256(source).hexdigest()=='79a99e9ce7cc32608148042bb069d8728119a59d1dae9741115fdbab8b954f8a'
prior=(OLD/'collector.py').read_bytes();assert hashlib.sha256(prior).hexdigest()=='423b0228894163350559e8e8160626582ed82ccd6caeae52696c9f31e00559ac'
# Unchanged inherited fictional bodies; their exclusive result writer is omitted.
test=(H/'test-fictional.py').read_text();cut="with(H/'fictional-results.json').open('xb')as f:";assert test.count(cut)==1
f={'__name__':'_successor_fixtures'};exec(compile(test.split(cut)[0],str(H/'test-fictional.py'),'exec'),f);assert len(f['cases'])==45
ns=f['ns'];r=f['r'];h=f['h'];legacy=f['legacy'];cases=[]
def check(name,operation,refused=False):
 try:operation()
 except (ValueError,AssertionError,TypeError,KeyError)as error:
  assert refused,(name,str(error));cases.append({'name':name,'accepted':False,'error':str(error)})
 else:assert not refused,name;cases.append({'name':name,'accepted':True})
def assert_(v):assert v
check('all ten production functions unchanged',lambda:assert_([ast.dump(n)for n in ast.parse(source).body if isinstance(n,ast.FunctionDef)]==[ast.dump(n)for n in ast.parse(prior).body if isinstance(n,ast.FunctionDef)]))
check('exclusive new output generation',lambda:assert_(ns['OUT']==E/'persistent-string-promotion-final-absence-v2'))
check('new prepared and history locations fixed',lambda:assert_(ns['PREPARED']==E/'persistent-string-promotion-boundary-bindings-v9/preparation-result.json'and ns['HISTORY']==E/'persistent-string-promotion-boundary-bindings-v9/post-disposition-history.json'))
check('exact14 preparation10 activation field sets retained',lambda:assert_(len(ns['PREPARATION_FIELDS'].split())==14 and len(ns['ACTIVATION_FIELDS'].split())==10))
check('V9 helper byte identical to V8',lambda:assert_((E/'persistent-string-promotion-recovery-gate-source-v8/recovery_operational_v8.py').read_bytes()==ns['RECOVERY'].read_bytes()and hashlib.sha256(ns['RECOVERY'].read_bytes()).hexdigest()==ns['RECOVERY_SHA']))
check('source pins require V9 helper path and exclude V8 helper path',lambda:assert_(str(ns['RECOVERY'])in ns['SOURCE_PINS']and str(E/'persistent-string-promotion-recovery-gate-source-v8/recovery_operational_v8.py')not in ns['SOURCE_PINS']))
p=copy.deepcopy(f['prepared']);p['history_ref']['path']=str(E/'persistent-string-promotion-boundary-bindings-v8/post-disposition-history.json')
check('old occupied V8 history path refused',lambda:ns['validate_prepared'](p,h,r,legacy),True)
for name,key,path in [('old prepared','prepared_result',E/'persistent-string-promotion-boundary-bindings-v8/preparation-result.json'),('old root review','root_source_review',E.parent/'persistent-string-promotion-final-absence-root-source-review-v2.json'),('old collector','source',OLD/'collector.py')]:
 a=copy.deepcopy(f['activation']);a[key]['path']=str(path)
 check(name+' activation path refused',lambda a=a:ns['validate_activation'](a,f['source_sha'],f['reader'],json.loads,r,f['now']),True)
bad=copy.deepcopy(f['review']);bad['checked_files'].pop(str(ns['RECOVERY']));bad['checked_files'][str(E/'persistent-string-promotion-recovery-gate-source-v8/recovery_operational_v8.py')]=ns['RECOVERY_SHA'];badraw=json.dumps(bad).encode();badsha=hashlib.sha256(badraw).hexdigest();a=copy.deepcopy(f['activation']);a['root_source_review']['sha256']=badsha
# Fictional review bytes pass their exact digest, then fail required new source-pin identity.
def checked(p,d):assert str(p)==str(ns['ROOT_REVIEW'])and d==badsha;return badraw
check('old helper pin cannot stand in for V9 helper root clearance',lambda:ns['validate_activation'](a,f['source_sha'],checked,json.loads,r,f['now']),True)
command=json.loads((H/'command-template.json').read_text());activation=json.loads((H/'root-disposition-template.json').read_text())
check('inert exact9 command arguments point only to V3 collector',lambda:assert_(len(command['argv'])==9 and command['argv'][5]==str(ns['SELF'])and command['argv'][6]==command['argv'][7]==f['source_sha']and command['argv'][8]is None))
check('inert10 activation keeps actual assertions false and hashes null',lambda:assert_(len(activation)==10 and activation['issued_utc']is None and activation['actual_preparation_accepted']is False and activation['no_intervening_command_jobs']is False and activation['prepared_result']['sha256']is None and activation['root_source_review']['sha256']is None))
result={'schema':'persistent_string_promotion_final_absence_successor_path_checks_v3','count':len(cases),'cases':cases,'inherited_fictional_cases_reproduced':45,'actual_scan':False,'actual_prepared_or_activation_read':False,'actual_resource_or_toolchain_calls':False,'proof_acceptance':False,'full_port_complete':False}
p=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-absence-independent-source-v3/author-successor-path-results.json');p.open('x').write(json.dumps(result,sort_keys=True,indent=2)+'\n');print(json.dumps({'new_cases':len(cases),'inherited_reproduced':45,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}))
