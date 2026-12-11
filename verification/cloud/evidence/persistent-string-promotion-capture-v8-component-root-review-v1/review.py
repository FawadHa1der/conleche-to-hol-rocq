"""Review parameterized capture generators; never execute generated runtime code."""
import ast, copy, datetime, hashlib, json, stat, sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'
H=E/'persistent-string-promotion-boundary-preparation-source-v8'
O=E/'persistent-string-promotion-capture-v8-component-root-review-v1'
checked={}; checks=[]
def check(value,label):
    if not value: raise AssertionError(label)
    checks.append(label)
def read(p,sha=None):
    p=Path(p); s=p.lstat()
    check(p.is_relative_to(C) and p.resolve(strict=True)==p and stat.S_ISREG(s.st_mode) and s.st_nlink==1 and s.st_size<16*2**20,'bounded canonical source/metadata '+p.name)
    b=p.read_bytes(); a=p.lstat()
    check(all(getattr(a,k)==getattr(s,k) for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns')),'stable source/metadata '+p.name)
    h=hashlib.sha256(b).hexdigest(); check(sha is None or sha==h,'expected digest '+p.name); checked[str(p)]=h; return b
def doc(p,sha=None): return json.loads(read(p,sha))
def defs(s): return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def shape(n): return ast.dump(n,include_attributes=False)
def reject(call,label):
    try: call()
    except (ValueError,AssertionError,TypeError,KeyError): check(True,label)
    else: raise AssertionError('unexpected acceptance: '+label)

check(sys.flags.isolated and sys.dont_write_bytecode and not sys.flags.optimize,'isolated Python')
gb=read(H/'build-v8.py','e74633aedcfff0b30c92a37dd958c2cede1b3e01992327ab7e8156456b862318')
ab=read(H/'acceptance/build-acceptance.py','8ed381df590bb48a89bb15c78cd444356d0f573c29a7f9e7a4016c85f510288a')
con=doc(H/'component-conservation.json','26c4a164d90b6f1ce940e3deb3abc30113e642973739fcf17ae36e88b24a40d2')
author=doc(H/'generator-fictional-results.json','6c8a1d46e12991cf15b990b94458785f1607b0545cf62ac9a6a24d9ae28a8ee0')
tool=doc(H/'generator-fictional-tests-tool-return.json','89c1b4aedfa806bc0b7d5a9ee134007a56d8d1df172493f7c1cb1d7dfee46d9f')
check(author['total']==95 and author['positive']==15 and author['refusal']==80,'retained author fixture counts')
g={'__name__':'_root_source_only_capture_component'}; a={'__name__':'_root_source_only_acceptance_component'}
exec(compile(gb,'<reviewed-capture-source-generator>','exec'),g)
exec(compile(ab,'<reviewed-acceptance-source-generator>','exec'),a)
p=doc(H/'PARAMETERS.pending.json'); ap=doc(H/'acceptance/PARAMETERS.pending.json')
reject(lambda:g['validate_parameters'](p),'unissued capture parameters rejected')
reject(lambda:a['validate_parameters'](ap),'unissued acceptance parameters rejected')
for k in ('binding','selected_history','materializer','materializer_root_review'): p[k]['sha256']='f'*64
p['selection_root_review']={'path':str(C/'persistent-string-promotion-boundary-selection-root-draft-review-v8.json'),'sha256':'f'*64}
p['selection_peer_review']={'path':str(C/'persistent-string-promotion-boundary-selection-independent-review-v9.json'),'sha256':'f'*64}
p.update(selection_root_review_schema='persistent_string_promotion_boundary_selection_root_draft_review_v8',expected_input_count=16383,expected_input_bytes=2*2**30,post_disposition_sessions=[20696,35992,42707,46293,46479,64642,70628,72360,73700,87689])
g['validate_parameters'](p); check(True,'capture limit reserves one history slot and preserves 2GiB')
for key,value in [('expected_input_count',16384),('expected_input_count',True),('expected_input_count',16383.0),('expected_input_bytes',2*2**30+1),('expected_job_count',10),('expected_leader_count',584),('expected_control_count',58),('execution_authorization',True)]:
    q=copy.deepcopy(p); q[key]=value; reject(lambda q=q:g['validate_parameters'](q),'capture rejected '+key+'='+repr(value))
old=read(g['OLD']/'prepare.py',g['BASELINES']['prepare.py']).decode()
new,derived=g['generate_source'](old,p)
allowed=set('SELF ATTEMPT DEST REQUEST RUNNER_REVIEW BINDING BINDING_SHA MATERIALIZER MATERIALIZER_SHA MATERIALIZER_REVIEW MATERIALIZER_REVIEW_SHA MAX_FILES EXPECTED_FILES EXPECTED_BYTES'.split())
check(set(derived['changed_assignments'])==allowed,'exact14 assignment whitelist')
def rest(s):
    return [shape(n) for n in ast.parse(s).body if not(isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in allowed)]
check(rest(old)==rest(new),'all other capture module AST unchanged')
check(defs(old)==defs(new) and len(defs(old))==25,'all25 runtime definitions byte-identical')
check({k:hashlib.sha256(v.encode()).hexdigest() for k,v in defs(old).items()}==con['capture_runtime25_definition_byte_sha256'],'independently reconstructed25 definition hashes')
values={n.targets[0].id:ast.literal_eval(n.value) for n in ast.parse(new).body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in ('MAX_FILES','EXPECTED_FILES','EXPECTED_BYTES')}
check(values=={'MAX_FILES':16384,'EXPECTED_FILES':16383,'EXPECTED_BYTES':2*2**30},'count change with reserved slot and fixed bytes')
for k in ('command_template','terminal_contract','binding','selected_history'): ap[k]['sha256']='f'*64
ap.update(input_count=16383,input_bytes=2*2**30,post_disposition_sessions=p['post_disposition_sessions'])
a['validate_parameters'](ap)
check(True,'acceptance matching count and byte boundary')
for key,value in [('input_count',16384),('input_count',True),('input_bytes',2*2**30+1),('actual_outcome',{}),('actual_root_request',{}),('actual_tool_terminal_collection',{})]:
    q=copy.deepcopy(ap); q[key]=value; reject(lambda q=q:a['validate_parameters'](q),'acceptance rejected '+key+'='+repr(value))
old_accept=read(a['BASELINE'],a['BASELINE_SHA']).decode(); new_accept,acceptance=a['generate_source'](old_accept,ap)
check(defs(old_accept)==defs(new_accept) and len(defs(old_accept))==4,'all4 acceptance helper definitions byte-identical')
check({k:hashlib.sha256(v.encode()).hexdigest() for k,v in defs(old_accept).items()}==con['acceptance_runtime4_definition_byte_sha256'],'independently reconstructed4 helper hashes')
old_tree=ast.parse(old_accept); expected=copy.deepcopy(old_tree); replacements=a['replacements'](ap)
class LiteralChanges(ast.NodeTransformer):
    def visit_List(self,node):
        if all(isinstance(x,ast.Constant) and type(x.value)is int for x in node.elts) and [x.value for x in node.elts]==[35992,46479,64642,72360,73700,87689]:
            return ast.parse(repr(p['post_disposition_sessions']),mode='eval').body
        return self.generic_visit(node)
    def visit_Constant(self,node):
        if type(node.value) in (str,int) and node.value in replacements: node.value=replacements[node.value]
        return node
check(shape(LiteralChanges().visit(expected))==shape(ast.parse(new_accept)),'only exact acceptance literals and complete session vector change')
check(acceptance['replacement_count']==27,'exact27 acceptance replacements')
check(not(H/'prepare.py').exists() and not(H/'acceptance/confirm-preparation.candidate.py').exists(),'no actual runtime candidate emitted during review')
read(Path(__file__).resolve())
out={'schema':'persistent_string_promotion_capture_v8_parameterized_component_root_review_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'component_source_review_passed':True,'blocking_findings':[],'checks':checks,'check_count':len(checks),'checked_files':dict(sorted(checked.items())),'scope':'Parameterized source generation and in-memory conservation only; final concrete source/templates/census remain pending. Generated runtime code was never executed.','final_runtime_embedding_reviewed':False,'selected_payloads_read_or_statted':False,'current_absence_observed':False,'actual_capture_or_acceptance_executed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(out,sort_keys=True,indent=2)+'\n').encode(); path=O/'review.json';path.open('xb').write(b)
print(json.dumps({'review':{'path':str(path),'sha256':hashlib.sha256(b).hexdigest()},'check_count':len(checks),'component_source_review_passed':True,'final_runtime_embedding_reviewed':False,'full_port_complete':False},sort_keys=True))
