"""Source-only proposed count delta and finite metadata union; no runtime input opens."""
import ast,copy,datetime,hashlib,json,pathlib,re
from pathlib import PurePosixPath
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=E/'persistent-string-promotion-v12-count-adjustment-independent-v1'
checked={};checks=[]
def ck(x,s):
 if not x:raise AssertionError(s)
 checks.append(s)
def read(p,h=None):
 p=pathlib.Path(p);ck(p.is_file() and not p.is_symlink() and p.stat().st_size<=16*2**20,'bounded metadata/source:'+str(p));b=p.read_bytes();d=hashlib.sha256(b).hexdigest()
 if h:ck(d==h,'pinned source:'+str(p))
 checked[str(p)]=d;return b
def wr(p,o):
 with p.open('x') as f:json.dump(o,f,sort_keys=True,indent=2);f.write('\n')
base=E/'persistent-string-promotion-recovery-gate-source-v11/recovery_operational_v11.py'
s=read(base,'df8bb6ce5aeab71a49c9ce675f7655a7e1bf6d791cb016cecddc7298585d56b1').decode();t=ast.parse(s)
node=next(n for n in t.body if isinstance(n,ast.ClassDef) and n.name=='Inputs');lines=s.splitlines(keepends=True);before=''.join(lines[node.lineno-1:node.end_lineno]);after=before.replace('0<len(pins)<=8192','0<len(pins)<=16384');ck(before.count('0<len(pins)<=8192')==1,'exact one helper count replacement')
before_ast=ast.parse(before);after_ast=ast.parse(after);candidate=copy.deepcopy(after_ast)
constants=[n for n in ast.walk(candidate) if isinstance(n,ast.Constant) and type(n.value)is int and n.value==16384];ck(len(constants)==1,'exact one proposed count AST value');constants[0].value=8192
ck(ast.dump(candidate,include_attributes=False)==ast.dump(before_ast,include_attributes=False),'all remaining helper class AST identical')
oldmethods={n.name:ast.get_source_segment(before,n) for n in before_ast.body[0].body if isinstance(n,ast.FunctionDef)};newmethods={n.name:ast.get_source_segment(after,n) for n in after_ast.body[0].body if isinstance(n,ast.FunctionDef)}
ck(set(oldmethods)==set(newmethods) and all(v==newmethods[k] for k,v in oldmethods.items() if k!='__init__'),'all nonconstructor method bytes identical')
for phrase in ('len(raw)<=256*2**20','sum(map(len,self.buffers.values()))<=2*2**30','self.pins.get(p)==h','raw==self.snapshot.read(p,h)','hashlib.sha256(raw).hexdigest()==h'):
 ck(phrase in before and phrase in after,'unchanged byte/hash/read requirement:'+phrase)
ns={'ROOT':str(R),'PYTHON':'/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','PYTHON_SHA':'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7','Path':PurePosixPath,'re':re,'hashlib':hashlib}
selected=[copy.deepcopy(n) for n in t.body if isinstance(n,ast.FunctionDef) and n.name in ('need','exact','ref')]
mod=ast.Module(body=selected+ast.parse(after).body,type_ignores=[]);ast.fix_missing_locations(mod);exec(compile(mod,'<owned pure Inputs proposal>','exec'),ns)
Inputs=ns['Inputs'];raw=b'{}';digest=hashlib.sha256(raw).hexdigest();prefix=str(E/'fictional-count-only')
class Trap:
 def __getattr__(self,k):raise AssertionError('constructor attempted read:'+k)
def pins(n):return {prefix+'/'+str(i)+'.json':digest for i in range(n)}
def reject(f,label):
 try:f()
 except ValueError:ck(True,label)
 else:raise AssertionError('accepted:'+label)
for n in (1,8192,8193,12274,16383,16384):
 p=pins(n);obj=Inputs(Trap(),Trap(),p,json.loads);ck(obj.pins is p and obj.buffers=={},'pure constructor accepts:'+str(n))
for n in (0,16385):reject(lambda n=n:Inputs(Trap(),Trap(),pins(n),json.loads),'pure constructor rejects:'+str(n))
for invalid in (None,True,[],(),set(),type('DictSubclass',(dict,),{})(pins(1))):reject(lambda invalid=invalid:Inputs(Trap(),Trap(),invalid,json.loads),'invalid exact map type:'+type(invalid).__name__)
for p,h in [('/outside/not-approved.json',digest),(prefix+'/../bad',digest),(prefix+'/bad','g'*64),(prefix+'/bad',True),(True,digest)]:reject(lambda p=p,h=h:Inputs(Trap(),Trap(),{p:h},json.loads),'invalid path/hash rejected:'+str(p))
class Reader:
 def __init__(self,data):self.data=data;self.calls=[]
 def bind(self,p,h):self.calls.append(('bind',p,h));return self.data
 def read(self,p,h):self.calls.append(('read',p,h));return self.data
p=prefix+'/one.json';b=Reader(raw);snap=Reader(raw);obj=Inputs(snap,b,{p:digest},json.loads)
ck(obj.raw({'path':p,'sha256':digest})==raw and obj.json(p)=={} and len(b.calls)==1 and len(snap.calls)==1,'same exact authenticated bytes/cached reader interfaces')
reject(lambda:obj.raw({'path':p,'sha256':'0'*64}),'mismatched declared digest rejected')
reject(lambda:obj.raw({'path':prefix+'/absent','sha256':digest}),'unlisted path rejected')
reject(lambda:Inputs(Reader(b'[]'),Reader(raw),{p:digest},json.loads).raw({'path':p,'sha256':digest}),'independent reread mismatch rejected')
reject(lambda:Inputs(Reader(b'[]'),Reader(b'[]'),{p:digest},json.loads).raw({'path':p,'sha256':digest}),'input digest mismatch rejected')
guard=read(E/'run-persistent-string-promotion-guard-v11.py','582ff6cf0e2640a768235bcdf5d9d195dd2ade43137f37b171c7c50737aa58ea').decode()
ck("len(proposed)<=16384 and sum(proposed.values())<=2*1024**3" in guard,'existing guard finite16384/2GiB bounds')
sources=[(E/'persistent-string-promotion-boundary-bindings-v6/root-one-shot-gate.json','231228151122baf6fb4792453233ea91e90af2917bc48cb0940e5fc95496cc6d','input_refs'),(C/'persistent-string-promotion-generation6-preservation-root-actual-review-v1.json','563ecd8e55fd038c4b3a535178bfd225ee84935c0b84e14fc14518a9e7fed92c','checked_files'),(E/'pool-copy0-v6-timing-diagnostic-actual-v1/20261211T041115-cdeeb65229554cd7b25dcffd209623e2/receipt.json','7394d85f24acdefbed3025fa5fa153dfdbc6de8eed4b10989d7a7157b3a79834','inputs'),(E/'pool-copy0-v6-qed-factor-diagnostic-actual-v1/20261211T042526-8bf992fbc4804cb88c17560d2691b173/receipt.json','45971252036f7b16b0a9c9a66a34e4124339fce56f3d455bfc6011ae2cfbdd6f','inputs')]
union={};rows=[]
for p,h,key in sources:
 o=json.loads(read(p,h));mapping=o[key];ck(type(mapping)is dict,'exact declared map:'+key);rows.append({'path':str(p),'sha256':h,'selected_field':key,'count':len(mapping)})
 for q,d in {**mapping,**({str(p):h}if key=='inputs'else{})}.items():
  ck(type(q)is str and type(d)is str and re.fullmatch('[0-9a-f]{64}',d) is not None,'typed declared hash row');union.setdefault(q,set()).add(d)
ck(len(union)==12274 and 8192<len(union)<16384,'conservative declared path union12274 exceeds old and fits proposed count')
conflicts={p:sorted(v) for p,v in union.items() if len(v)>1}
for name,body in [('helper-Inputs-before.py.txt',before),('helper-Inputs-proposed.py.txt',after)]:
 with (O/name).open('x') as f:f.write(body)
wr(O/'declared-union.json',{'schema':'v12_count_independent_declared_union_v1','sources':rows,'distinct_paths':len(union),'digest_variants':{p:sorted(v)for p,v in sorted(union.items())},'conflicts':conflicts,'final_source_review_closure_included':False,'historical_migration_applied':False,'payload_open_stat_hash_performed':False,'physical_byte_feasibility_established':False,'proof_acceptance':False,'full_port_complete':False})
wr(O/'helper-results.json',{'schema':'v12_count_independent_helper_design_checks_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'passed':True,'checks':checks,'checks_count':len(checks),'checked_files':checked,'proposed_count':16384,'old_count':8192,'declared_union_distinct_paths':len(union),'declared_union_conflicts':conflicts,'remaining_nominal_count_capacity_before_final_additions':16384-len(union),'scope':'Proposed helper class-only source delta and tiny owned fictional fixtures; metadata path declaration union only. Not final generated V12 source or runtime admission. Final conflict-resolved union including generated history must fit16384; per-file256MiB and total2GiB remain enforced.','compiler_or_runtime_executed':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'passed':True,'checks':len(checks),'declared_paths':len(union),'conflicts':len(conflicts),'result_sha256':hashlib.sha256((O/'helper-results.json').read_bytes()).hexdigest()}))
