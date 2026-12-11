"""Independent fixed-source conservation and fictional closure checks, no runtime."""
from pathlib import Path
import ast,copy,hashlib,json
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-final-boundary-review-source-v3';OLD=E/'persistent-string-promotion-final-boundary-review-source-v2'
checked={};cases=[]
def raw(p,h):
 b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h,(str(p),h);checked[str(p)]=h;return b
def check(n,v):assert v,n;cases.append({'name':n,'expected':'pass'})
def refuse(n,f):
 try:f()
 except (ValueError,AssertionError,TypeError):cases.append({'name':n,'expected':'refusal'});return
 raise AssertionError('unexpected acceptance '+n)
sh='119cc32ffd653b94b94ee329caedcff01f34f5e2eedff4514a690d9e45a84177'
before=raw(OLD/'review.py','af9593df5b1547000274bf5c8b481048f6bb320c33153d78691761b616ee3f1b');after=raw(H/'review.py',sh)
b=ast.parse(before);a=ast.parse(after);selected={'CAPSULE','GATE','HERE','OUT','REQUIRED_CONTROL_PINS','ROOT_PREPARATION_ACCEPTANCE','ROOT_REVIEW','SOURCES'}
def defs(t):return {n.name:ast.dump(n)for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
bd=defs(b);ad=defs(a);check('identical22 definition names',set(bd)==set(ad)and len(ad)==22)
for n in bd:check('unchanged '+n,bd[n]==ad[n])
def assignments(t):
 nodes=[n for n in t.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)]
 assert len(nodes)==len({n.targets[0].id for n in nodes});return {n.targets[0].id:n for n in nodes}
ba=assignments(b);aa=assignments(a)
check('exact eight assignment changes',set(ba)==set(aa)and {n for n in ba if ast.dump(ba[n])!=ast.dump(aa[n])}==selected)
def rest(t):return [ast.dump(n)for n in t.body if not(isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in selected)]
check('all other module AST unchanged',rest(b)==rest(a))
def outside(data,t):
 offsets=[0]
 for line in data.splitlines(keepends=True):offsets.append(offsets[-1]+len(line))
 spans=[]
 for n in t.body:
  if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in selected:spans.append((offsets[n.lineno-1]+n.col_offset,offsets[n.end_lineno-1]+n.end_col_offset,n.targets[0].id))
 for first,last,name in sorted(spans,reverse=True):data=data[:first]+('<'+name+'>').encode()+data[last:]
 return data
check('all bytes outside eight assignments unchanged',outside(before,b)==outside(after,a))
env={'Path':Path};exec(compile(ast.Module(body=list(aa.values()),type_ignores=[]),'<source constants only>','exec'),env)
paths={'HERE':H,'CAPSULE':C/'persistent-string-promotion-final-boundary-review-root-capsule-v5.json','ROOT_REVIEW':C/'persistent-string-promotion-final-boundary-review-root-source-review-v3.json','OUT':E/'persistent-string-promotion-final-boundary-review-v5','GATE':E/'persistent-string-promotion-boundary-bindings-v5/root-one-shot-gate.json','ROOT_PREPARATION_ACCEPTANCE':C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json'}
for n,p in paths.items():check('exact fixed '+n,env[n]==p)
check('unchanged19 report role and11GiB admission constants',env['REVIEWER']=='v8_materializer_peer'and env['MIN_HEADROOM']==11*2**30)
check('exact20 capsule24 acceptance schema fields',len(env['CAPSULE_FIELDS'].split())==20 and len(env['PREPARATION_ACCEPTANCE_FIELDS'].split())==24)
contract=json.loads(raw(H/'CONTRACT.json','7eac2ce0964d5d6836d91a0e9386027b871ce7f79cecbf9d9f6b8ef1b40231aa'))
check('contract source dependency map equals implementation',contract['fixed_source_dependencies']=={str(p):d for p,d in env['SOURCES'].values()})
for p,d in env['SOURCES'].values():raw(p,d)
check('eleven exact source dependencies authenticated',len(env['SOURCES'])==11)
config=json.loads(raw(H/'source-clearances.json','0eeb1842303c32ddeb4e76e5921a87ffad9dd55f78b57f55e33ad3f79921b38e'))
check('exact three source clearances selected',set(config)=={'capture','collector','writer'})
roots={}
for name,ref in config.items():
 roots[name]=json.loads(raw(Path(ref['path']),ref['sha256']))
 check('root source clearance authentic and false authority '+name,roots[name]['issuer']=='root'and roots[name]['source_review_passed']is True and roots[name]['blocking_findings']==[]and roots[name]['proof_acceptance']is False and roots[name]['full_port_complete']is False)
check('capture root pins corrected fresh dispatch',roots['capture']['checked_files'].get(str(env['SOURCES']['preparation_template'][0]))==env['SOURCES']['preparation_template'][1])
closure=json.loads(raw(H/'writer-closure-requirements.json','36b967ddb371c7b93677e9d323d32f78e141f9949e55f2325bcb9f5becc4d4e8'))
check('writer closure binds exact root descriptor',closure['required_writer_root_source_review']==config['writer'])
check('all74 writer checked pins carried exactly without dereference',closure['required_writer_root_checked_files']==roots['writer']['checked_files']and len(roots['writer']['checked_files'])==74 and closure['source_context_entries_rehashed']==0)
check('writer closure includes6 fixed source controls',len(closure['fixed_source_control_pins'])==6 and closure['fixed_source_control_pins'].get(config['writer']['path'])==config['writer']['sha256'])
for p,d in closure['fixed_source_control_pins'].items():raw(Path(p),d)
check('required controls preserve historical failure and acceptance labels',len(env['REQUIRED_CONTROL_PINS'])==4 and env['REQUIRED_CONTROL_PINS'].get(str(C/'persistent-string-promotion-boundary-preparation-failure-root-disposition-v1.json'))=='bfedf2af899c9d79dc4b191d7ef55a047ada027b71b98bf22caa7702b39130b4'and env['REQUIRED_CONTROL_PINS'].get(str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v1.json'))=='dc76e7eabb2e5d3db4bfa6b3785992f388366ebdb96f297dd9fbfb4031a53e80')
check('future acceptance digest intentionally capsule bound',contract['future_actual_acceptance']['sha256']is None and contract['future_actual_acceptance']['path']==str(env['ROOT_PREPARATION_ACCEPTANCE']))
check('contract exact census declarations and physical scope',contract['fixed_capture_source_census']['input_files']==4406 and contract['fixed_capture_source_census']['input_bytes_per_pass']==1447178310 and contract['canonical_capture']['cross_phase_ancestor_nlink_equality_claimed']is False and contract['canonical_capture']['current_leaf_and_ancestor_identity_closure_on_both_reads']is True)
bt=ast.parse(raw(env['SOURCES']['builder'][0],env['SOURCES']['builder'][1]));bn=[n for n in bt.body if(isinstance(n,ast.FunctionDef)and n.name in ('require','false'))or(isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='FALSE'for t in n.targets))]
builder={};exec(compile(ast.Module(body=bn,type_ignores=[]),'<exact builder false helper only>','exec'),builder)
dn=[n for n in a.body if isinstance(n,ast.FunctionDef)and n.name in ('need','source_clearance')];exec(compile(ast.Module(body=dn,type_ignores=[]),'<exact driver source_clearance only>','exec'),env)
required={str(env['SELF']):sh,**{str(p):d for p,d in env['SOURCES'].values()},**env['BOOTSTRAP_SOURCES']};extra='/fictional/complete-writer-control';pins={**required,extra:'e'*64}
review={'issuer':'root','source_review_passed':True,'blocking_findings':[],'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,'checked_files':dict(pins)}
def run(rv,ps):return env['source_clearance'](rv,sh,ps,{'builder':builder})
check('exact full source closure accepted in fictional map',run(review,pins)is None)
for label,change in [('missing inherited writer pin',lambda ps:ps.pop(extra)),('changed inherited writer pin',lambda ps:ps.update({extra:'d'*64}))]:
 ps=dict(pins);change(ps);refuse(label,lambda ps=ps:run(review,ps))
for k,v in [('execution_authorization',True),('compiler_launch_authorized',True),('proof_acceptance',True),('full_port_complete',True),('source_review_passed',False),('blocking_findings',['blocked'])]:
 rv=copy.deepcopy(review);rv[k]=v;refuse('source clearance refuses '+k,lambda rv=rv:run(rv,pins))
rv=copy.deepcopy(review);rv['checked_files'].pop(str(env['SELF']));refuse('source clearance must pin driver',lambda:run(rv,pins))
adapt=json.loads(raw(H/'fixture-adaptation.json','96d24673fb734c325a015924df0dd9e775fa01c876b5454d00692bbc4d3a6226'))
for name,row in adapt.items():
 old=raw(Path(row['predecessor']['path']),row['predecessor']['sha256']).decode()
 for first,last in row['literal_changes'].items():assert first in old;old=old.replace(first,last)
 now=(H/name).read_bytes();checked[str(H/name)]=hashlib.sha256(now).hexdigest();check('only declared fixture substitutions '+name,old.encode()==now)
result={'schema':'final_boundary_driver_v3_independent_source_checks_v1','checked_files':checked,'checks':cases,'passed':len(cases),'actual_runtime_records_or_payload_read':False,'source_root_reference_maps_dereferenced':False,'actual_boundary_review_or_prepare_called':False,'proof_acceptance':False,'full_port_complete':False}
print(json.dumps(result,sort_keys=True))
