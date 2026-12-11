"""Design-only two-literal Memory count test; no production module import."""
import ast,copy,hashlib,json,math,re
from pathlib import Path
O=Path(__file__).parent
SOURCE=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-builder-source-v6/materialize_boundary.py')
SOURCE_SHA='ad1f2a7f47a02e1a6823122e16c463c037ca4bc730fd9c91b0ef1138e47f25cd'
raw=SOURCE.read_bytes();assert hashlib.sha256(raw).hexdigest()==SOURCE_SHA
source=raw.decode();tree=ast.parse(source)
memory=next(n for n in tree.body if isinstance(n,ast.ClassDef)and n.name=='Memory')
original=ast.get_source_segment(source,memory)
assert original.count('8192')==2
proposed=original.replace('8192','16384')
old_tree=ast.parse(original);new_tree=ast.parse(proposed)
checks=[]
def check(name,value):
 assert value,name
 checks.append(name)
def ast_deltas(a,b,path='module'):
 if type(a)is not type(b):return [(path,a,b)]
 if isinstance(a,ast.AST):
  out=[]
  for key,value in ast.iter_fields(a):out+=ast_deltas(value,getattr(b,key),path+'.'+key)
  return out
 if isinstance(a,list):
  if len(a)!=len(b):return [(path,a,b)]
  out=[]
  for i,(x,y)in enumerate(zip(a,b)):out+=ast_deltas(x,y,path+'['+str(i)+']')
  return out
 return []if a==b else[(path,a,b)]
deltas=ast_deltas(old_tree,new_tree)
check('exactly two AST constant values change8192 to16384',len(deltas)==2 and all(a==8192 and b==16384 and p.endswith('.value')for p,a,b in deltas))
old_methods={n.name:ast.get_source_segment(original,n)for n in old_tree.body[0].body if isinstance(n,ast.FunctionDef)}
new_methods={n.name:ast.get_source_segment(proposed,n)for n in new_tree.body[0].body if isinstance(n,ast.FunctionDef)}
check('only constructor and add_history method bytes differ',set(old_methods)==set(new_methods)and {n for n in old_methods if old_methods[n]!=new_methods[n]}=={'__init__','add_history'})
for name in ('__init__','add_history'):
 check(name+' changes only one cardinality literal',old_methods[name].count('8192')==1 and old_methods[name].replace('8192','16384')==new_methods[name])
check('constructor remains inclusive and new-history insertion remains strict','0<len(pins)<=16384'in new_methods['__init__']and 'len(self.pins)<16384'in new_methods['add_history'])
check('256MiB per-leaf and2GiB total expressions remain byte-identical',all(old_methods[name].count(text)==new_methods[name].count(text)==1 for name in ('__init__','add_history')for text in ('256*2**20','2*2**30')))
changed_source=source.replace(original,proposed,1)
check('full module AST differs only at the same two literal values',len(ast_deltas(tree,ast.parse(changed_source)))==2 and all(a==8192 and b==16384 for p,a,b in ast_deltas(tree,ast.parse(changed_source))))
outside_old=source.split(original,1);outside_new=changed_source.split(proposed,1)
check('all full-module bytes outside Memory preserved',outside_old==outside_new)
required={'require','exact','encode','digest','descriptor','strict_json'}
definitions=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in required]
check('exact six pure helper definitions selected',len(definitions)==6 and {n.name for n in definitions}==required)
for n in definitions+[memory]:
 check('selected '+n.name+' has no filesystem process or import operations',not any(isinstance(x,(ast.Import,ast.ImportFrom,ast.With,ast.AsyncWith))or(isinstance(x,ast.Call)and isinstance(x.func,ast.Attribute)and x.func.attr in ('open','read_bytes','read_text','write_bytes','write_text','stat','lstat','resolve','mkdir','run','Popen','system'))for x in ast.walk(n)))
constants={}
for n in tree.body:
 if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in ('ROOT','PYTHON','PYTHON_SHA'):
  constants[n.targets[0].id]=ast.literal_eval(n.value)
assert set(constants)=={'ROOT','PYTHON','PYTHON_SHA'}
fictional_history=str(O/'fictional-inputs/history.json')
namespace={'__builtins__':__builtins__,'json':json,'hashlib':hashlib,'math':math,'re':re,'Path':Path,**constants,'HISTORY_PATH':fictional_history}
pure=ast.Module(body=[copy.deepcopy(n)for n in definitions]+[copy.deepcopy(new_tree.body[0])],type_ignores=[])
exec(compile(ast.fix_missing_locations(pure),'<six-pure-helpers-and-proposed-Memory>','exec'),namespace)
Memory=namespace['Memory'];digest=namespace['digest'];encode=namespace['encode']
old_namespace=dict(namespace);exec(compile(old_tree,'<frozen-original-Memory>','exec'),old_namespace)
Original=old_namespace['Memory']
tiny=b'x';tiny_hash=digest(tiny)
def fixture(count,history=None):
 buffers={str(O/'fictional-inputs'/('leaf-'+str(i)+'.json')):tiny for i in range(count-(history is not None))}
 if history is not None:buffers[fictional_history]=encode(history)
 return {p:digest(b)for p,b in buffers.items()},buffers
def rejects(label,fn):
 try:fn()
 except ValueError:check(label,True)
 else:raise AssertionError(label+' did not reject')
boundary_results=[]
for count in (0,1,8192,8193,12274,16384,16385):
 pins,buffers=fixture(count)
 expected=1<=count<=16384
 if expected:
  m=Memory(pins,buffers);check('constructor accepts count'+str(count),len(m.pins)==count and m.total==count)
 else:rejects('constructor rejects count'+str(count),lambda:Memory(pins,buffers))
 boundary_results.append({'count':count,'accepted':expected})
pins,buffers=fixture(8192);check('original constructor8192 baseline retained',len(Original(pins,buffers).pins)==8192)
pins,buffers=fixture(8193);rejects('original constructor8193 rejects as expected',lambda:Original(pins,buffers))
history={'fictional_history':True,'proof_acceptance':False,'full_port_complete':False}
history_raw=encode(history);history_sha=digest(history_raw)
pins,buffers=fixture(16383);m=Memory(pins,buffers);before=m.total;ref=m.add_history(history)
check('new history16383 to16384 succeeds',len(m.pins)==16384 and m.total==before+len(history_raw)and ref=={'path':fictional_history,'sha256':history_sha}and m.buffers[fictional_history]==history_raw)
pins,buffers=fixture(16384);m=Memory(pins,buffers);state=(dict(m.pins),dict(m.buffers),m.total)
rejects('new history from16384 rejects',lambda:m.add_history(history));check('rejected new history leaves map and total unchanged',(m.pins,m.buffers,m.total)==state)
pins,buffers=fixture(16384,history);m=Memory(pins,buffers);state=(dict(m.pins),dict(m.buffers),m.total);ref=m.add_history(history)
check('existing identical history at16384 accepted without mutation',ref=={'path':fictional_history,'sha256':history_sha}and(m.pins,m.buffers,m.total)==state)
rejects('existing history atcap with changed value rejects',lambda:m.add_history({**history,'fictional_history':False}));check('mismatched existing history leaves map unchanged',(m.pins,m.buffers,m.total)==state)
m.buffers[fictional_history]=b'wrong-bytes';rejects('same existing pin but mismatching history bytes rejects',lambda:m.add_history(history))
check('fixture buffers are tiny and fictional',len(history_raw)<256 and tiny==b'x'and fictional_history.startswith(str(O)+'/fictional-inputs/'))
report={'schema':'proposed_mat7_memory_count_independent_design_review_v1','source':{'path':str(SOURCE),'sha256':SOURCE_SHA},'scope':'Proposed isolated Memory class only; final MAT7 source does not exist in this review. Six selected pure helpers plus old/proposed Memory were executed on tiny fictional buffers. No complete module, prepare, materialize, payload or process was run.','checks':checks,'checks_passed':len(checks),'ast_deltas':[{'path':p,'old':a,'new':b}for p,a,b in deltas],'constructor_boundaries':boundary_results,'unchanged_other_memory_methods':sorted(set(old_methods)-{'__init__','add_history'}),'history_fixture_path':fictional_history,'fictional_path_not_created_or_opened':True,'proposed_memory_sha256':digest(proposed.encode()),'old_memory_sha256':digest(original.encode()),'per_leaf_bytes':256*2**20,'total_bytes':2*2**30,'final_mat7_source_reviewed':False,'canonical_changes':False,'actual_runtime_payloads_read':False,'prepare_or_materialize_called':False,'compiler_or_kernel_executed':False,'proof_acceptance':False,'full_port_complete':False}
for name,data in [('Memory.original.py',original.encode()),('Memory.proposed.py',proposed.encode()),('results.json',(json.dumps(report,indent=2,sort_keys=True)+'\n').encode())]:
 with(O/name).open('xb')as stream:stream.write(data)
print(json.dumps({'checks_passed':len(checks),'results_sha256':digest((O/'results.json').read_bytes()),'proposed_memory_sha256':report['proposed_memory_sha256'],'final_mat7_source_reviewed':False,'full_port_complete':False}))
