"""Finite static capture-source checks; no binding bytes or runtime functions."""
import ast,copy,hashlib,json
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-boundary-preparation-source-v4';OLD=E/'persistent-string-promotion-boundary-preparation-source-v3';P=E/'persistent-string-promotion-boundary-preparation-independent-source-v4'
checked={};cases=[]
def raw(p,h):
 b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h,str(p);checked[str(p)]=h;return b
def doc(p,h):return json.loads(raw(p,h))
def check(n,v):assert v,n;cases.append(n)
a=raw(OLD/'prepare.py','b12244a4741754dbd3a8951d2af63b61f8b56832c55fb5428c16041f1ebc5046')
b=raw(H/'prepare.py','9e3ba4dff3d903031a6b8a2bf262b5bea227fd302ec9391ee6d0aad7bbeb0ef0')
binding_sha='6d61028a536f0d37b55debaeea0c9010c6ee31fc03ab6e63940eca89ee80db58';msha='43efb916bc0ecc66a704a8bf9ad2314df7a9eb0a8577308126f287f6c0e87037';mrsha='da66045b9ed8f9f6bfdba74a6b1875a5cac07ae8e55d6a8ac99caf88105aed72'
expected={'SELF':H/'prepare.py','ATTEMPT':E/'persistent-string-promotion-boundary-preparation-v5','DEST':E/'persistent-string-promotion-boundary-bindings-v5',
 'REQUEST':C/'persistent-string-promotion-boundary-preparation-root-disposition-v5.json','RUNNER_REVIEW':C/'persistent-string-promotion-boundary-preparation-root-source-review-v4.json',
 'BINDING':E/'persistent-string-promotion-boundary-selection-v5/boundary-bindings.draft.json','BINDING_SHA':binding_sha,
 'MATERIALIZER':E/'persistent-string-promotion-boundary-builder-source-v5/materialize_boundary.py','MATERIALIZER_SHA':msha,
 'MATERIALIZER_REVIEW':C/'persistent-string-promotion-boundary-builder-root-source-review-v5.json','MATERIALIZER_REVIEW_SHA':mrsha,'EXPECTED_FILES':4282,'EXPECTED_BYTES':1432216344}
old,new=ast.parse(a),ast.parse(b)
def selected(t):return [n for n in t.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in expected]
for label,t in [('old',old),('new',new)]:check(label+' exactly13 unique selected assignments',len(selected(t))==len(expected)==len({n.targets[0].id for n in selected(t)})==13)
scope={'E':PurePosixPath(str(E)),'C':PurePosixPath(str(C))}
for n in selected(new):
 name=n.targets[0].id;value=eval(compile(ast.Expression(n.value),'<literal path or census>','eval'),{'__builtins__':{}},scope);want=expected[name]
 check('exact constant '+name,str(value)==str(want)and(type(value)is type(want)or isinstance(value,PurePosixPath)and isinstance(want,Path)))
def defs(t):return {n.name:ast.dump(n,include_attributes=False)for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
od,nd=defs(old),defs(new);check('all25 historical definitions retained',od.keys()==nd.keys()and len(od)==25)
for name in od:check('unchanged definition '+name,od[name]==nd[name])
def remainder(t):return [ast.dump(n,include_attributes=False)for n in t.body if n not in selected(t)]
check('all other module AST identical',remainder(old)==remainder(new))
def stripped(data,t):
 lines=data.splitlines(keepends=True);offsets=[0]
 for line in lines:offsets.append(offsets[-1]+len(line))
 edits=[(offsets[n.lineno-1]+n.col_offset,offsets[n.end_lineno-1]+n.end_col_offset,n.targets[0].id)for n in selected(t)]
 for lo,hi,name in sorted(edits,reverse=True):data=data[:lo]+('<'+name+'>').encode()+data[hi:]
 return data
check('all bytes outside13 assignments identical',stripped(a,old)==stripped(b,new))
cmd_old=doc(OLD/'command-template.json','800e4bd4fd323bfe2be03d92981bac261e23dc9c08bb39066bd6790cdea0573e')
cmd=doc(H/'command-template.json','8ebf3dfc64921cb67df9cb2e498166d3cf009303cbaa0df01421a50ab630a9e6')
want=copy.deepcopy(cmd_old);want['argv'][5:8]=[str(expected['SELF']),hashlib.sha256(b).hexdigest(),str(expected['REQUEST'])];want['root_request_path']=str(expected['REQUEST'])
check('command template exact permitted delta',cmd==want)
check('nineargv exact loader and inert request hash',len(cmd['argv'])==9 and cmd['argv'][:5]==cmd_old['argv'][:5]and cmd['argv'][-1]is None)
tc_old=doc(OLD/'terminal-collection-contract.json','7ca8b1b0a4a246c52149ea3ef760fe4819d61bb0cfab296a69b3b76a717d1bb2')
tc=doc(H/'terminal-collection-contract.json','b7dd5f9d73f3877d5432995b8cba9e0648c1eeabea8c46300a832b8685c29696')
want=copy.deepcopy(tc_old);want['collection_path']=str(E/'persistent-string-promotion-boundary-preparation-root-launch-v5/tool-terminal-collection.json');want['outcome_path']=str(expected['ATTEMPT']/'outcome.json')
check('full terminal contract changes only two paths',tc==want)
check('closed11 collection and20 outcome fields',len(tc['collection_fields'])==11 and len(tc['successful_outcome_fields'])==20 and len(tc['start_fields'])==3 and len(tc['poll_fields'])==4)
rq_old=doc(OLD/'root-request-template.json','fd3f93ad79d540018d147e29bb8fb9a091395799f29999d2b0bbcf2baead963d')
rq=doc(H/'root-request-template.json','5d0f792e37ba0d6a56fb1b001bac29e656398911efa2b6b7f302ff16dad24ac0')
want=copy.deepcopy(rq_old);want.update(source={'path':str(expected['SELF']),'sha256':hashlib.sha256(b).hexdigest()},binding={'path':str(expected['BINDING']),'sha256':binding_sha},materializer={'path':str(expected['MATERIALIZER']),'sha256':msha},materializer_root_source_review={'path':str(expected['MATERIALIZER_REVIEW']),'sha256':mrsha},runner_root_source_review={'path':str(expected['RUNNER_REVIEW']),'sha256':None})
check('root request template exact permitted delta',rq==want)
check('tenfield request and issue/hash remain inert',len(rq)==10 and rq['issued_utc']is None and rq['runner_root_source_review']['sha256']is None)
constants={t.id:n.value for n in new.body if isinstance(n,ast.Assign)for t in n.targets if isinstance(t,ast.Name)}
check('unchanged finite caps',all(eval(compile(ast.Expression(constants[k]),'<constant cap>','eval'),{'__builtins__':{}})==v for k,v in [('MAX_FILES',8192),('MAX_LEAF',256*2**20),('MAX_TOTAL',2*2**30)]))
check('unchanged binding preparation request shapes',[len(ast.literal_eval(constants[k]).split())for k in ('BINDING_FIELDS','PREPARATION_FIELDS','REQUEST_FIELDS')]==[17,14,10])
main=ast.get_source_segment(b.decode(),next(n for n in new.body if isinstance(n,ast.FunctionDef)and n.name=='main'))
terms=['inventory,total=preflight(',"with(ATTEMPT/'first-pass.jsonl')",'result,history_raw,result_raw=full_prepare(',"with(ATTEMPT/'second-pass.jsonl')",'for p,snapshot in inventory.items():check_identity(',"for observed in metadata:check_identity(",'DEST.mkdir(exist_ok=False)',"files['history']=write_bytes("]
positions=[main.index(t)for t in terms];check('complete first prepare second identity output order',positions==sorted(positions))
builder=raw(H/'build-v4.py','fa4de7f5fa2a560e40ce05dbb01209e0b630ec5f4d4e3d24434830d7327bd809')
n=next(n for n in ast.parse(builder).body if isinstance(n,ast.FunctionDef)and n.name=='set_constants');ns={'ast':ast};exec(compile(ast.Module(body=[n],type_ignores=[]),'<pure builder regression>','exec'),ns)
fixture=ns['set_constants'](a.decode(),{'EXPECTED_FILES':'123','EXPECTED_BYTES':'456'})
values={t.id:ast.literal_eval(n.value)for n in ast.parse(fixture).body if isinstance(n,ast.Assign)for t in n.targets if isinstance(t,ast.Name)and t.id in {'EXPECTED_FILES','EXPECTED_BYTES'}}
check('same-line predecessor counterexample resolved',values=={'EXPECTED_FILES':123,'EXPECTED_BYTES':456})
root=doc(expected['MATERIALIZER_REVIEW'],mrsha);check('exact materializer root clearance',root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[]and root['checked_files'].get(str(expected['MATERIALIZER']))==msha and root['proof_acceptance']is root['full_port_complete']is False)
result={'schema':'capture_v4_independent_source_contract_checks_v1','checked_files':checked,'checks':cases,'passed':len(cases),'declared_binding':rq['binding'],'declared_input_count':4282,'declared_input_bytes':1432216344,'actual_binding_or_inputs_read':False,'actual_capture_prepare_or_runtime_called':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with(P/'results.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'passed':len(cases),'unchanged_definitions':25,'selected_constants':13,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
