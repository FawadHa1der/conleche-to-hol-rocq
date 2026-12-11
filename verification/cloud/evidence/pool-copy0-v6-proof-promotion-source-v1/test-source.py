"""Read-only acceptance/source checks, plus pure negative mutations; no main."""
import ast,copy,hashlib,json,pathlib
H=pathlib.Path(__file__).parent.resolve();p=H/'validate-promotion-v3.py';raw=p.read_bytes();tree=ast.parse(raw);nodes=[n for n in tree.body if isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef)) and not(isinstance(n,ast.FunctionDef) and n.name=='main')];ns={};exec(compile(ast.Module(body=nodes,type_ignores=[]),str(p),'exec'),ns)
checks=[]
def ok(value,name):
 if not value:raise AssertionError(name)
 checks.append(name)
def reject(fn,name):
 try:fn()
 except (ValueError,KeyError,TypeError):checks.append(name);return
 raise AssertionError('unexpected acceptance '+name)
peerref=ns['ref'](ns['C']/'pool-copy0-v6-qed-factor-independent-actual-review-v1.json','b4823568dc038677f0fb303ced9558955bcb86c1ce8b798e6684093f24d6a114');root=ns['doc'](ns['ROOT']);peer=ns['doc'](peerref);ns['validate_actual'](root,peer);ok(True,'real frozen actual root and independent chain passes')
for who,key,value in [('root','actual_tool_session',46294),('peer','actual_tool_session',True),('root','compiler_exit_code',False),('peer','compiler_exit_code',False),('peer','diagnostic_review_passed',False),('peer','blocking_findings',['blocked']),('peer','checked_files',{}),('peer','candidate',{}),('peer','root_actual_review',{}),('root','all588_inputs_unchanged',False),('root','both_qed_checks_reported_completed',False),('root','both_original_exports_report_closed_under_global_context',False)]:
 r=copy.deepcopy(root);q=copy.deepcopy(peer);(r if who=='root' else q)[key]=value;reject(lambda r=r,q=q:ns['validate_actual'](r,q),'reject '+who+'.'+key)
for who in ('root','peer'):
 for flag in ('proof_acceptance','full_port_complete','usable_as_origin','whole694_endpoint_accepted','recursive_kernel_audit_performed','current_absence_observed'):
  r=copy.deepcopy(root);q=copy.deepcopy(peer);(r if who=='root' else q)[flag]=True;reject(lambda r=r,q=q:ns['validate_actual'](r,q),'reject acceptance creep '+who+'.'+flag)
before=ns['raw'](ns['Q']/'before.v',ns['OLD']);candidate=ns['raw'](ns['Q']/'AguaLArenaPoolCopy0.v',ns['NEW']);canonical=ns['raw'](ns['R']/'rocq/AguaLArenaPoolCopy0.v',ns['OLD']);ok(before==canonical,'canonical remains exact retained5167')
a=before.index(b'Proof.');b=before.index(b'Qed.',a)+4;c=candidate.index(b'Qed.',a)+4;ok(before[:a]==candidate[:a] and before[b:]==candidate[c:],'only first proof body changes')
source=ns['doc'](ns['SOURCE_REVIEW']);ok(source['source_review_passed'] is True and source['blocking_findings']==[],'real independent source review passes')
plan=ns['doc'](ns['PLAN']);pins=ns['doc'](ns['PINS']);ok(len(plan['modules'])==len(pins)==694 and pins['AguaLArenaPoolCopy0']==ns['NEW'] and all(row['sha256']==pins[name] for name,row in plan['modules'].items()),'real694 V7 plan and pins agree')
main=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='main');calls=[ast.unparse(n.func) for n in ast.walk(main) if isinstance(n,ast.Call)];ok(not any(x in calls for x in ('os.replace','os.rename','subprocess.run','os.system','canonical.write_bytes','canonical.open')),'main cannot edit canonical or launch anything');ok("p=H/'promotion-ready.json'" in raw.decode() and "with p.open('xb')" in raw.decode(),'only additive ready recipe output');ok('main' not in ns,'main never executed')
result={'schema':'pool_copy0_v6_proof_promotion_helper_source_checks_v1','source':ns['ref'](p,hashlib.sha256(raw).hexdigest()),'checks_passed':True,'checks':checks,'check_count':len(checks),'checked_files':ns['CHECKED'],'canonical_modified':False,'helper_main_executed':False,'compiler_executed':False,'proof_acceptance':False,'full_port_complete':False};b=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode()
with (H/'source-checks.json').open('xb') as f:f.write(b)
print(json.dumps({'source':result['source'],'checks_passed':True,'check_count':len(checks),'checked_files':len(ns['CHECKED']),'result_sha256':hashlib.sha256(b).hexdigest(),'canonical_modified':False},sort_keys=True))
