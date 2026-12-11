"""Final independent whole-module AST conservation, using owned source fixtures."""
import ast
import copy
import hashlib
import json
from pathlib import Path

O=Path(__file__).resolve().parent
raw=(O/'review.py').read_bytes()
tree=ast.parse(raw)
# Reuse only this independent reviewer's in-memory fixture derivation. Remove
# its two final output statements; never run a consumer/provider/real prepare.
assert isinstance(tree.body[-2],ast.With) and isinstance(tree.body[-1],ast.Expr)
scope={'__name__':'_owned_independent_conservation_fixture','__file__':str(O/'review.py')}
exec(compile(ast.Module(body=tree.body[:-2],type_ignores=[]),'<owned-independent-fixture>','exec'),scope)
checks=[]
def need(v,m):
    if not v:raise AssertionError(m)
    checks.append(m)
def once(s,a,b):
    need(s.count(a)==1,'exact inverse edit '+a[:55]);return s.replace(a,b,1)
def dump(tree):return ast.dump(tree,include_attributes=False)
def assigns(tree):return {n.targets[0].id:n for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
def defs(tree):return {n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
source=scope['prep_new'].decode();old=scope['prep_old'].decode()
source=once(source,"inventory_ref=outcome['files']['inventory'];assert inventory_ref['path']==str(A/'input-inventory.json')\ninventory=obj(A/'input-inventory.json',inventory_ref['sha256']);assert set(inventory)==set(pins)","inventory=obj(A/'input-inventory.json');assert set(inventory)==set(pins)")
source=once(source,"prepared_ref=outcome['files']['preparation_result'];history_ref=outcome['files']['history']\nassert prepared_ref['path']==str(D/'preparation-result.json')and history_ref['path']==str(D/'post-disposition-history.json')\nprepared_raw=read(D/'preparation-result.json',prepared_ref['sha256']);history_raw=read(D/'post-disposition-history.json',history_ref['sha256'])\nprepared=json.loads(prepared_raw);history=json.loads(history_raw)","prepared=obj(D/'preparation-result.json');history=obj(D/'post-disposition-history.json')")
source=once(source,"\nvalidate_initial_preparation_summary(prepared,pins,inventory,history_raw,lambda value:read(pathlib.Path(value['path']),value['sha256']))",'')
candidate=ast.parse(source);baseline=ast.parse(old)
helpers=set(scope['definitions'](scope['fragment_raw']))
addedglobals={'HISTORICAL_SUMMARY_SOURCE','HISTORICAL_SUMMARY_POLICY'}
candidate.body=[n for n in candidate.body if not((isinstance(n,ast.FunctionDef)and n.name in helpers)or(isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id in addedglobals for t in n.targets)))]
oldglobals=assigns(baseline)
for name in ('O','A','H','D'):assigns(candidate)[name].value=copy.deepcopy(oldglobals[name].value)
p=scope['p'];paths=p['paths'];refs=p['descriptors'];E=scope['E'];C=scope['C']
relative=lambda path,root:str(Path(path).relative_to(root))
inverse={
 relative(paths['request'],C):'persistent-string-promotion-boundary-preparation-root-disposition-v9.json',
 refs['command_template']['sha256']:'4281a7c422848549fade921553e5e5a7cf2e90aea0766701f4ea73c1703d9ff2',
 refs['terminal_contract']['sha256']:'bdf3b0b4c31528b81caee24ddb940a3018f6fdd4f0779351bd82571122a45bf0',
 relative(paths['binding'],E):'persistent-string-promotion-boundary-selection-v9-draft/boundary-bindings.draft.json',
 refs['binding']['sha256']:'d875bcbf2c147a3a46d56ae32d0adefe74420822318807b63e8406d0728c1448',
 relative(paths['selected_history'],E):'persistent-string-promotion-boundary-selection-v9-draft/history-selection.json',
 refs['selected_history']['sha256']:'d69aaa3ab42f600473dfd6dfee74bf1e6fa7a44ece6f68ee3a1a5b11c7d8cff4',
 relative(paths['acceptance_contract'],E):'persistent-string-promotion-boundary-preparation-acceptance-contract-v9.json',
 refs['acceptance_contract']['sha256']:'c1ee8589d378819348a9ef8636e57e041a3674981dcb237ee54c0b80541fb231',
 relative(paths['acceptance_output'],C):'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json',
 'persistent_string_promotion_v13_boundary_preparation_v1':'persistent_string_promotion_v8_boundary_preparation_v1',
 p['input_count']:13200,p['input_bytes']:1930776005,p['input_count']+1:13201,704:585,68:59}
hits={key:0 for key in inverse};fieldset_hits=0;session_hits=0
class Normalize(ast.NodeTransformer):
 def visit_Constant(self,node):
    global fieldset_hits
    if type(node.value)in(str,int)and node.value in inverse:
        hits[node.value]+=1;node.value=inverse[node.value]
    elif type(node.value)is str and 'post_disposition_sessions archive_representation historical_representation physical_identity_or_current_absence_observed'in node.value:
        fieldset_hits+=1;node.value=node.value.replace('archive_representation historical_representation','archive_representation')
    return node
 def visit_List(self,node):
    global session_hits
    if all(isinstance(x,ast.Constant)and type(x.value)is int for x in node.elts)and [x.value for x in node.elts]==scope['selected_sessions']:
        session_hits+=1;return ast.parse(repr([20696,35992,42707,46293,46479,64642,70628,72360,73700,87689]),mode='eval').body
    return self.generic_visit(node)
candidate=Normalize().visit(candidate)
need(all(hits.values()),'all enumerated inverse literal changes occurred')
need(fieldset_hits==1 and session_hits==1,'exact one fieldset and one complete positive-session vector change')
need(dump(candidate)==dump(baseline),'preparation entire remaining module AST identical')
old_post=ast.parse(scope['post_old']);new_post=ast.parse(scope['post_new'])
new_post.body=[n for n in new_post.body if not((isinstance(n,ast.FunctionDef)and n.name in helpers)or(isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id in addedglobals for t in n.targets)))]
old_defs=defs(old_post)
for i,node in enumerate(new_post.body):
 if isinstance(node,ast.FunctionDef)and node.name=='verify':
    # Main review independently checked exactly the summary call + expected key.
    need(scope['normalized']==scope['old_verify'],'independently normalized writer verification unchanged')
    new_post.body[i]=copy.deepcopy(old_defs['verify'])
 if isinstance(node,ast.FunctionDef)and node.name=='current_base':
    need(dict(scope['delta'])==scope['allowed'],'six current-base constants independently closed')
    new_post.body[i]=copy.deepcopy(old_defs['current_base'])
for name in ('H','SELF','OUT','ACCEPTANCE','COLLECTION','WRITER','WRITER_REVIEW','COMMAND','GUARD_COMMAND','TERMINAL'):
    assigns(new_post)[name].value=copy.deepcopy(assigns(old_post)[name].value)
need(dump(new_post)==dump(old_post),'writer-post entire remaining module AST identical')
report={'schema':'promotion_v13_post_acceptance_whole_source_conservation_independent_v1',
 'source_conservation_passed':True,'check_count':len(checks),'checks':checks,
 'original_main_review_fixture_checks_reexecuted_without_output':len(scope['CHECKS']),
 'actual_consumer_or_provider_called':False,'actual_acceptance_created':False,
 'actual_payload_verification_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'conservation-supplement.json').open('xb')as stream:stream.write((json.dumps(report,sort_keys=True,indent=2)+'\n').encode())
print(json.dumps({'source_conservation_passed':True,'check_count':len(checks),'sha256':hashlib.sha256((O/'conservation-supplement.json').read_bytes()).hexdigest()},sort_keys=True))
