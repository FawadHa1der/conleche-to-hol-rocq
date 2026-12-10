"""Source selector integration only; never calls prepare/materialize or I/O code."""
import ast,hashlib,json,pathlib
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v10'
p=E/'persistent-string-promotion-boundary-builder-source-v5/materialize_boundary.draft.py'
ns={'__name__':'_source_only_v5_selector','__file__':str(p)};exec(compile(p.read_bytes(),str(p),'exec'),ns)
allowed={'legacy','guard','outer','observed_input_closure','source_migration'}
checked={}
class Sources:
 def raw(self,ref):
  assert any(ref==ns['ref'](name)for name in allowed)
  b=pathlib.Path(ref['path']).read_bytes();assert hashlib.sha256(b).hexdigest()==ref['sha256'];checked[ref['path']]=ref['sha256'];return b
def same(a,b):
 if type(a)is not type(b):return False
 if isinstance(a,dict):return a.keys()==b.keys()and all(same(a[k],b[k])for k in a)
 if isinstance(a,list):return len(a)==len(b)and all(same(x,y)for x,y in zip(a,b))
 return a==b
legacy,guard=ns['retained_pure_functions'](Sources(),{'strict_json':json.loads,'same':same})
assert callable(legacy['verify_recipe']) and callable(legacy['predecessors']) and callable(legacy['v9_validate_observed_input_closure'])
assert callable(legacy['v10_verify_current_recipe']) and callable(guard['v7_bind_base_source_closure'])
assert legacy['V10_OLD_SOURCE']==guard['V10_OLD_SOURCE'] and legacy['V10_OLD_SHA']==guard['V10_OLD_SHA']
assert legacy['verify_recipe'].__globals__ is legacy and legacy['v10_verify_current_recipe'].__globals__ is legacy
assert ns['SOURCES']['source_root'][1]is None and ns['SOURCES']['source_peer'][1]is None
old=ast.parse((E/'persistent-string-promotion-boundary-builder-source-v4/materialize_boundary.py').read_bytes())
new=ast.parse(p.read_bytes())
def f(tree,name):return ast.dump(next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name==name),include_attributes=False)
assert f(old,'materialize')==f(new,'materialize')
result={'schema':'persistent_string_promotion_v10_pure_selector_source_test_v1','source_selection_passed':True,
 'checked_files':checked,'prior_recipe_and_predecessor_predicates_still_selected':True,'exact_migration_selected_from_both_interfaces':True,
 'draft_source_review_hashes_still_null':True,'actual_prepare_or_materialize_called':False,'proof_acceptance':False,'full_port_complete':False}
with (H/'selector-results.json').open('x')as stream:json.dump(result,stream,indent=2,sort_keys=True);stream.write('\n')
print(json.dumps({'source_selection_passed':True,'checked_source_count':len(checked),'actual_prepare_or_materialize_called':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
