"""Count/conservation review of driver source components; no runtime execution."""
import ast,datetime,hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-final-boundary-review-source-v5';O=E/'persistent-string-promotion-driver-v5-component-root-review-v1'
checked={};checks=[]
def check(ok,label):
    if not ok:raise AssertionError(label)
    checks.append(label)
def read(p,sha=None):
    p=Path(p);s=p.lstat();check(p.is_relative_to(C) and p.resolve(strict=True)==p and stat.S_ISREG(s.st_mode) and s.st_nlink==1 and s.st_size<16*2**20,'bounded source '+p.name)
    b=p.read_bytes();a=p.lstat();check(all(getattr(a,k)==getattr(s,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns')),'stable source '+p.name)
    h=hashlib.sha256(b).hexdigest();check(sha is None or h==sha,'expected digest '+p.name);checked[str(p)]=h;return b
def doc(p,sha=None):return json.loads(read(p,sha))
def defs(b):
    s=b.decode();return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def sha(b):return hashlib.sha256(b).hexdigest()
check(sys.flags.isolated and sys.dont_write_bytecode and not sys.flags.optimize,'isolated Python')
generator=read(H/'build-source.py','aa461bd13c087fa43195df04fd4c1da60f43b5e1168d8fc56543884e8fce3d19')
component=doc(H/'component-conservation.json','cd9d72a8be23deffa17167b1a8ea4ba1028e88f1f36f7846cb8ec42bd62ac2ee')
author=doc(H/'generator-fictional-results.json','fce47224d422eaf746ded736e56d6852451d0be81d7c879396ddd8ed989d9982')
check(author['total']==82 and author['positive']==15 and author['refusal']==67,'retained82 author fixture cases')
scope={'__name__':'_root_source_only_driver_component'};exec(compile(generator,'<reviewed-driver-source-generator>','exec'),scope)
old=read(scope['OLD']/'review.py',scope['BASELINES']['review.py']);new=scope['retarget_counts'](old)
a,b=defs(old),defs(new);check(len(a)==len(b)==22 and set(a)==set(b),'same22 driver definitions')
changed={n for n in a if a[n]!=b[n]};check(changed=={'capsule_pins','main'},'only two count predicate definitions change')
for n in changed:
    check(a[n].count('8192')==1 and a[n].replace('8192','16384')==b[n],'exact one count literal in '+n)
    row=component['count_only_functions'][n]
    check(sha(a[n].encode())==row['before_definition_sha256'] and sha(b[n].encode())==row['after_count_only_definition_sha256'],'independent changed definition hashes '+n)
check({n:sha(a[n].encode())for n in a if n not in changed}==component['twenty_unchanged_definition_byte_sha256'],'all20 other definition bytes exact')
class Counts(ast.NodeTransformer):
    def visit_FunctionDef(self,node):
        if node.name not in changed:return node
        return self.generic_visit(node)
    def visit_Constant(self,node):
        if type(node.value)is int and node.value==8192:node.value=16384
        return node
check(ast.dump(Counts().visit(ast.parse(old)),include_attributes=False)==ast.dump(ast.parse(new),include_attributes=False),'entire driver module AST changes only two counts')
conservation=doc(H/'canonical-capture-conservation.json','02c039609c7644c31c533834849a73f5b237fe2c5ca1c7095980643afddc3507')
baseline=conservation['baseline'];old_capture=read(baseline['path'],baseline['sha256']);new_capture=read(H/'canonical_capture.py','7453207d8d8939fd809dc0347963d9734e153dae2edabb8ecc4769aee51c51c4')
check(defs(old_capture)==defs(new_capture) and len(defs(old_capture))==7,'all7 canonical capture definitions byte-identical')
before=ast.parse(old_capture);after=ast.parse(new_capture);count=0
for node in before.body:
    if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name) and node.targets[0].id=='MAX_FILES':
        check(isinstance(node.value,ast.Constant) and type(node.value.value)is int and node.value.value==8192,'old capture count8192');node.value.value=16384;count+=1
check(count==1 and ast.dump(before,include_attributes=False)==ast.dump(after,include_attributes=False),'canonical capture only MAX_FILES constant changes')
check(component['leaf_bytes_unchanged']==256*2**20 and component['total_bytes_unchanged']==2*2**30,'256MiB leaves and2GiB total remain')
check(set(component['driver_changed_assignments'])==set('HERE CAPSULE ROOT_REVIEW OUT GATE SOURCES REQUIRED_CONTROL_PINS ROOT_PREPARATION_ACCEPTANCE'.split()),'exact8 eventual binding assignments')
render=defs(generator)['render']
check("writer_context=metadata['writer_root']['checked_files']" in render and "'required_writer_root_checked_files':writer_context" in render,'full writer root checked-map closure retained')
check("root_source_review=ref(ROOT_REVIEW,None)" in render and "'actual_capsule_hash':None" in render,'actual/root capsules remain unissued')
check(not(H/'review.py').exists(),'no final driver embedding emitted during this review')
read(Path(__file__).resolve())
out={'schema':'persistent_string_promotion_driver_v5_parameterized_component_root_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'component_source_review_passed':True,'blocking_findings':[],'checks':checks,'check_count':len(checks),'checked_files':dict(sorted(checked.items())),'scope':'Exact driver two-count delta and canonical-capture one-count delta; final eight binding assignments and writer/context closure must be checked in concrete emitted runtime sources. No runtime code executed.','final_runtime_embedding_reviewed':False,'selected_payloads_read_or_statted':False,'current_absence_observed':False,'actual_capture_or_review_executed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(out,sort_keys=True,indent=2)+'\n').encode();p=O/'review.json';p.open('xb').write(b);print(json.dumps({'review':{'path':str(p),'sha256':sha(b)},'check_count':len(checks),'final_runtime_embedding_reviewed':False,'full_port_complete':False},sort_keys=True))
