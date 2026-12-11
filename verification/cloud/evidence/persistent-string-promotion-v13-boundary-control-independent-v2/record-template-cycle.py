"""Record concrete template cycle missed by the prior fictional peer fixtures."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
O=Path(__file__).parent
template_path=E/'persistent-string-promotion-final-boundary-review-source-v6/capsule-template.json'
root_path=C/'persistent-string-promotion-final-boundary-review-root-source-review-v6.json'
prior_path=E/'persistent-string-promotion-v13-boundary-control-independent-v1/review.json'
def read(path,expected):
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==expected;return raw
template_raw=read(template_path,'5d0da32e9ef2c297ef50199c52875ae12238c141370550bd8c3e5681d3d6960e')
template=json.loads(template_raw)
root=json.loads(read(root_path,'19c052d555a6617d8b565967bdf58e545af48aaf94923d546122c4c433da2274'))
read(prior_path,'6db3151fc932c8ae1fb1e7ba66dacf4b46900d27b5b6304c42a053039a89630a')
slots=['source','root_source_review','original_binding','original_preparation','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence']
fixed=[k for k in slots if template[k]['sha256']is not None];late=[k for k in slots if template[k]['sha256']is None]
assert fixed==['source','original_binding']and len(late)==9
assert root['checked_files'][str(template_path)]==hashlib.sha256(template_raw).hexdigest()
# Execute only the own source-review fixture prefix, ending before any consumer
# transform or output writer. It constructs fictional metadata in memory.
harness=E/'persistent-string-promotion-v13-boundary-control-independent-v1/review-v2.py'
raw=harness.read_bytes();tree=ast.parse(raw);prefix=[]
for node in tree.body:
 if isinstance(node,ast.For)and ast.unparse(node.target)=='(role, baseline)':break
 prefix.append(node)
else:raise AssertionError('closed own fixture prefix anchor')
env={'__file__':str(O/'fixture-prefix-not-written.py'),'__name__':'_prior_fictional_fixture_prefix'}
exec(compile(ast.Module(body=prefix,type_ignores=[]),'<own inert fixture prefix>','exec',dont_inherit=True,optimize=0),env)
params=env['copy'].deepcopy(env['params']);metadata=dict(env['metadata']);ref=params['descriptors']['capsule_template'];value=json.loads(metadata[ref['path']])
for key in late:value[key]['sha256']=None
raw=env['enc'](value);ref['sha256']=hashlib.sha256(raw).hexdigest();metadata[ref['path']]=raw
try:env['ns']['transform']('issuer',env['baselines']['issuer'],params,metadata,env['fragment'])
except(ValueError,KeyError,AssertionError,TypeError)as exc:rejection={'type':type(exc).__name__,'message':str(exc)}
else:raise AssertionError('draft04 unexpectedly accepted faithful two-fixed/nine-late template')
record={'schema':'promotion_v13_boundary_control_peer_template_cycle_blocker_v1','prior_source':{'path':str(E/'persistent-string-promotion-v13-control-adapter-source-v1/capsule-source-v1/build.draft04.py'),'sha256':'60475ee4c36b4c8bbbdfde254b79bd7b0efb1b95c34d5fd39fdff57ec88c515a'},'superseded_peer_review':{'path':str(prior_path),'sha256':'6db3151fc932c8ae1fb1e7ba66dacf4b46900d27b5b6304c42a053039a89630a'},'actual_predecessor_template':{'path':str(template_path),'sha256':hashlib.sha256(template_raw).hexdigest()},'actual_predecessor_root_review':{'path':str(root_path),'sha256':'19c052d555a6617d8b565967bdf58e545af48aaf94923d546122c4c433da2274'},'fixed_sha_fields':fixed,'late_null_sha_fields':late,'root_review_authenticates_own_template':True,'draft04_rejection_of_original_shape_fixture':rejection,'blocking_findings':['Draft04 requires complete hashes in all eleven template descriptors, including its own root review hash. The root review authenticates the template, creating an impossible cyclic SHA dependency.','The earlier independent peer fixtures incorrectly prefilled all eleven hashes and therefore did not establish concrete template reachability. Its source clearance is superseded for concrete use.'],'source_review_passed':False,'selected_successor_review_pending':True,'actual_control_invoked':False,'actual_acceptance_created':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'template-cycle-blocker.json').open('x')as f:json.dump(record,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'blocker_sha256':hashlib.sha256((O/'template-cycle-blocker.json').read_bytes()).hexdigest(),'fixed_sha_count':len(fixed),'late_sha_count':len(late),'old_source_rejected_original_shape':True,'actual_control_invoked':False,'full_port_complete':False},sort_keys=True))
