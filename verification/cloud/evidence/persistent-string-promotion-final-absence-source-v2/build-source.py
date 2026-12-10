"""Narrow source-only append-order correction; preserve all frozen V1 evidence."""
import ast,difflib,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
OLD=E/'persistent-string-promotion-final-absence-source-v1';NEW=E/'persistent-string-promotion-final-absence-source-v2'
BASE_SHA='ef05c85a8b796618abbb73b77996f9bfccf52c421c97672cf5be731dedb05482'
def digest(raw):return hashlib.sha256(raw).hexdigest()
def put(p,raw):
    with p.open('xb')as f:f.write(raw)
    return {'path':str(p),'sha256':digest(raw)}
def save(p,v):return put(p,(json.dumps(v,sort_keys=True,indent=2)+'\n').encode())
base=(OLD/'collector.py').read_bytes();assert digest(base)==BASE_SHA;source=base.decode()
changes=[("SELF=E/'persistent-string-promotion-final-absence-source-v1/collector.py'","SELF=E/'persistent-string-promotion-final-absence-source-v2/collector.py'"),("ACTIVATION=C/'persistent-string-promotion-final-absence-root-disposition-v1.json'","ACTIVATION=C/'persistent-string-promotion-final-absence-root-disposition-v2.json'"),("ROOT_REVIEW=C/'persistent-string-promotion-final-absence-root-source-review-v1.json'","ROOT_REVIEW=C/'persistent-string-promotion-final-absence-root-source-review-v2.json'"),("leaders==sorted(leaders,key=h['identity_key'])and ","")]
for before,after in changes:assert source.count(before)==1;source=source.replace(before,after)
before_tree=ast.parse(base);after_tree=ast.parse(source)
def defs(tree):return {n.name:ast.dump(n,include_attributes=False)for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
before_defs=defs(before_tree);after_defs=defs(after_tree);changed=[n for n in before_defs if before_defs[n]!=after_defs[n]]
assert changed==['validate_prepared']and set(before_defs)==set(after_defs)
def other(tree):
    return ast.dump(ast.Module(body=[n for n in tree.body if not(isinstance(n,ast.FunctionDef)and n.name=='validate_prepared')and not(isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id in ('SELF','ACTIVATION','ROOT_REVIEW')for t in n.targets))],type_ignores=[]),include_attributes=False)
assert other(before_tree)==other(after_tree)
outer=put(NEW/'collector.py',source.encode())
loader=(OLD/'exact-source-dispatch-guard.py.txt').read_bytes();put(NEW/'exact-source-dispatch-guard.py.txt',loader)
disposition=json.loads((OLD/'root-disposition-template.json').read_bytes());assert len(disposition)==10
disposition['source']=outer;disposition['root_source_review']['path']=str(C/'persistent-string-promotion-final-absence-root-source-review-v2.json')
save(NEW/'root-disposition-template.json',disposition)
command=json.loads((OLD/'command-template.json').read_bytes());assert len(command['argv'])==9 and command['argv'][8]is None
command['argv'][5]=outer['path'];command['argv'][6]=command['argv'][7]=outer['sha256'];command['root_disposition_path']=str(C/'persistent-string-promotion-final-absence-root-disposition-v2.json')
save(NEW/'command-template.json',command)
put(NEW/'collector-delta.diff',''.join(difflib.unified_diff(base.decode().splitlines(True),source.splitlines(True),fromfile=str(OLD/'collector.py'),tofile=outer['path'])).encode())
save(NEW/'conservation.json',{'schema':'persistent_string_promotion_final_absence_source_conservation_v2','base':{'path':str(OLD/'collector.py'),'sha256':BASE_SHA},'successor':outer,'changed_path_assignments':['SELF','ACTIVATION','ROOT_REVIEW'],'only_changed_function':'validate_prepared','only_behavioral_delta':'remove global prepared leader ordering predicate; retain unique groups, exact leaders and supplied vector unchanged','unchanged_functions':[n for n in before_defs if n not in changed],'all_other_module_AST_identical':True,'OUT_prepared_history_and_schemas_unchanged':True,'actual_process_scan':False,'proof_acceptance':False,'full_port_complete':False})
test=(OLD/'test-fictional.py').read_text();old_path='persistent-string-promotion-final-absence-source-v1';assert test.count(old_path)==1;test=test.replace(old_path,'persistent-string-promotion-final-absence-source-v2')
needle="result={'schema':'persistent_string_promotion_final_absence_fictional_checks_v1'"
assert test.count(needle)==1
witness='''def append_order():
    p=copy.deepcopy(prepared)
    high=[dict(v,pid=200000+i,pgrp=200000+i)for i,v in enumerate(p['leaders'][:234])]
    lower=[dict(p['leaders'][234],pid=46300,pgrp=46300),dict(p['leaders'][235],pid=55349,pgrp=55349)]
    p['leaders']=high+lower
    assert p['leaders']!=sorted(p['leaders'],key=lambda v:v['pid'])
    scan=copy.deepcopy(raw);scan['groups']=sorted(v['pgrp']for v in p['leaders'])
    direct={**scan,'schema':ns['ABSENCE_SCHEMA'],'issuer':'root','leaders':p['leaders'],'required_absent_pids':p['required_absent_pids'],'proof_acceptance':False,'full_port_complete':False}
    r['validate_absence'](direct,p['leaders'],p['required_absent_pids'],r['utc'](p['latest_history_utc']),now,legacy,ns['ABSENCE_SCHEMA'])
    got=run_scan(p,scan)
    assert got['leaders']==p['leaders'] and got['leaders'] is p['leaders'],'V2 must retain append order without rewriting prepared result'
check('actual-like234 baseline high PIDs then two lower append receipts; exact V8 accepts unchanged order',True,append_order)
'''
test=test.replace(needle,witness+needle).replace("'persistent_string_promotion_final_absence_fictional_checks_v1'","'persistent_string_promotion_final_absence_fictional_checks_v2'")
put(NEW/'test-fictional.py',test.encode())
print(json.dumps({'source':outer,'changed_functions':changed,'unchanged_function_count':len(before_defs)-1,'only_path_changes':['SELF','ACTIVATION','ROOT_REVIEW'],'OUT_unchanged':True,'actual_process_scan':False,'proof_acceptance':False,'full_port_complete':False}))
