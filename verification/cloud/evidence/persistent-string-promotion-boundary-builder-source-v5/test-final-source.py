"""Final source descriptor/selector test; no actual prepare or materialize."""
import ast,hashlib,json,pathlib
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-builder-source-v5'
checked={}
def source(path,digest):
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==digest;checked[str(path)]=digest;return raw
draft=source(H/'materialize_boundary.draft.py','c4263df605b4e301682bdd2f99d8cd56e9aa9b4164ca995913ecebf125a7ab5f')
final=source(H/'materialize_boundary.py','43efb916bc0ecc66a704a8bf9ad2314df7a9eb0a8577308126f287f6c0e87037')
def parts(raw):
 t=ast.parse(raw);node=next(n for n in t.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='SOURCES')
 return ast.literal_eval(node.value),[ast.dump(n,include_attributes=False)for n in t.body if n is not node]
old,oa=parts(draft);new,na=parts(final);assert oa==na and [k for k in old if old[k]!=new[k]]==['source_root','source_peer']
assert old['source_root'][1]is old['source_peer'][1]is None
assert new['source_root']==(str(C/'persistent-string-promotion-recovery-root-source-review-v10.json'),'6b2d66761dccf5d2a4ed408e90bf4e306ad2d22618c76d7f5fe9230c7de82f23')
assert new['source_peer']==(str(C/'persistent-string-promotion-recovery-independent-source-review-v10.json'),'df2e67d102bf730f53e76e890876e3f04ca5a25381f38ff7aa3bd841a8f66561')
ns={'__name__':'_final_source_selector','__file__':str(H/'materialize_boundary.py')};exec(compile(final,ns['__file__'],'exec'),ns)
allowed={'legacy','guard','outer','observed_input_closure','source_migration'}
class Sources:
 def raw(self,value):
  assert any(value==ns['ref'](key)for key in allowed)
  return source(pathlib.Path(value['path']),value['sha256'])
def same(a,b):
 if type(a)is not type(b):return False
 if isinstance(a,dict):return a.keys()==b.keys()and all(same(a[k],b[k])for k in a)
 if isinstance(a,list):return len(a)==len(b)and all(same(x,y)for x,y in zip(a,b))
 return a==b
legacy,guard=ns['retained_pure_functions'](Sources(),{'strict_json':json.loads,'same':same})
assert legacy['v10_verify_current_recipe'].__globals__ is legacy and callable(legacy['verify_recipe'])and callable(legacy['predecessors'])
assert callable(guard['v7_bind_base_source_closure'])and callable(legacy['v9_validate_observed_input_closure'])
plan=json.loads(source(pathlib.Path(new['plan'][0]),new['plan'][1]));assert plan['modules']['recovery']==ns['ref']('helper')
assert guard['V7_MODULES']['recovery']==ns['ref']('helper')and ns['OUTPUT']==str(E/'persistent-string-promotion-boundary-bindings-v5')
assert ns['HISTORY_PATH']==ns['OUTPUT']+'/post-disposition-history.json'and ns['GATE_PATH']==ns['OUTPUT']+'/root-one-shot-gate.json'
root=json.loads(source(pathlib.Path(new['source_root'][0]),new['source_root'][1]));peer=json.loads(source(pathlib.Path(new['source_peer'][0]),new['source_peer'][1]))
assert root['independent_source_review']==ns['ref']('source_peer')and root['source_review_passed']is True and peer['source_review_passed']is True
for record in (root,peer):assert record['proof_acceptance']is False and record['full_port_complete']is False
result={'schema':'persistent_string_promotion_v5_final_source_selector_test_v1','source_selector_passed':True,'only_two_source_review_refs_changed':True,
 'all_other_AST_unchanged':True,'checked_files':checked,'actual_prepare_or_materialize_called':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with (H/'final-source-test-results.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'source_selector_passed':True,'checked_source_files':len(checked),'actual_prepare_or_materialize_called':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
