"""Owned fictional source fixtures. No production helper, payload or runtime reads."""
import ast,copy,hashlib,json,re
from pathlib import Path,PurePosixPath
H=Path(__file__).parent;C=H.parents[2];R=C.parents[1];checked={};checks=[]
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.suffix in ('.json','.py');b=p.read_bytes();s=hashlib.sha256(b).hexdigest();assert h is None or h==s;checked[str(p)]=s;return b
def check(n,v):
 if not v:raise AssertionError(n)
 checks.append(n)
def reject(n,f):
 try:f()
 except (ValueError,KeyError,TypeError,AssertionError):checks.append(n)
 else:raise AssertionError('accepted '+n)
source=read(H/'build-source.py').decode();ns={'__name__':'owned_source_fixtures','__file__':str(H/'build-source.py')}
nodes=[n for n in ast.parse(source).body if isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef))]
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<post generator pure definitions>','exec'),ns)
check('no generator main executed',not ns['OUT'].exists())
baseline={n:read(ns['OLD']/n,h)for n,h in ns['BASELINES'].items()};fragment=read(H/'current_base.py',ns['FRAGMENT_SHA']).decode()
pending=json.loads(read(H/'parameters.pending.json'))
for stage,keys in [('post',('writer','writer_review','command','guard_command','terminal')),('issue',('root_request','command','writer_review','preparation_acceptance'))]:
 reject('pending '+stage+' descriptors refused',lambda keys=keys:ns['parameters'](pending,keys))
params=copy.deepcopy(pending)
for i,row in enumerate(params['descriptors'].values()):row['sha256']=f'{i+1:064x}'
rendered,report=ns['render_post'](params,baseline,fragment)
issued,issue_report=ns['render_issue'](params,baseline)
old=baseline['review-writer.py'].decode();new=rendered['review-writer.py'].decode()
def parts(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
a,b=parts(old),parts(new)
check('exact same26 operational post definitions',set(a)==set(b)and len(a)==26)
check('only current_base and inventory count function differ',{n for n in a if a[n]!=b[n]}=={'current_base','inventory_and_journals'})
check('24 other post definitions byte-identical',all(a[n]==b[n]for n in a if n not in ('current_base','inventory_and_journals')))
check('inventory exactly8192 to16384 literal',a['inventory_and_journals'].count('0<len(pins)<=8192')==1 and a['inventory_and_journals'].replace('0<len(pins)<=8192','0<len(pins)<=16384')==b['inventory_and_journals'])
check('current_base exact selected fragment',b['current_base']==fragment.strip())
check('same issuer definition bytes',parts(baseline['issue-request.py'].decode())==parts(issued['issue-request.py'].decode()))
old_issue=baseline['issue-request.py'].decode();new_issue=issued['issue-request.py'].decode()
def selected_count_assert(s):
 nodes=[n for n in ast.parse(s).body if isinstance(n,ast.Assert)and any(isinstance(v,ast.Compare)and isinstance(v.left,ast.Name)and v.left.id=='expected_count'and len(v.ops)==1 and isinstance(v.ops[0],ast.LtE)for v in ast.walk(n))]
 assert len(nodes)==1
 return nodes[0]
oa,na=selected_count_assert(old_issue),selected_count_assert(new_issue)
old_segment=ast.get_source_segment(old_issue,oa);new_segment=ast.get_source_segment(new_issue,na)
check('exact capsule two-slot reserve8190 to16382 with unchanged bytecap',old_segment.count('expected_count<=8190')==1 and old_segment.replace('expected_count<=8190','expected_count<=16382')==new_segment)
for count,byte_count,expected in [(8190,2*2**30,True),(8191,2*2**30,True),(12274,2*2**30,True),(16382,2*2**30,True),(16383,2*2**30,False),(16382,2*2**30+1,False)]:
 try:exec(compile(ast.Module(body=[na],type_ignores=[]),'<isolated capsule count/byte predicate>','exec'),{'expected_count':count,'expected_bytes':byte_count});accepted=True
 except AssertionError:accepted=False
 check('capsule reserve boundary '+str(count)+'/'+str(byte_count),accepted is expected)
t=json.loads(rendered['post-command-template.json']);ot=json.loads(baseline['post-command-template.json'])
check('unchanged exact post loader and late args',len(t['argv'])==10 and t['argv'][:5]==ot['argv'][:5] and t['argv'][-2:]==[None,None])
budget=lambda s:sum(isinstance(n,ast.Constant)and type(n.value)is int and n.value==120 for n in ast.walk(ast.parse(s)))
check('same one-shot120-second budget preserved',budget(new)==budget(old)and budget(new)>0)
for key in ns['PATHS']:
 p=copy.deepcopy(params);p['descriptors'][key]['sha256']=None
 reject('missing '+key+' descriptor refused',lambda p=p,key=key:ns['parameters'](p,(key,)))
migration=read(*ns['MIGRATION']).decode();current=next(n for n in ast.parse(migration).body if isinstance(n,ast.FunctionDef)and n.name=='v12_current_plan')
def need(v,m):
 if not v:raise ValueError(m)
def same(a,b):return json.dumps(a,sort_keys=True,separators=(',',':'))==json.dumps(b,sort_keys=True,separators=(',',':'))
mn={'require':need,'same_json':same};exec(compile(ast.Module(body=[current],type_ignores=[]),'<new V7 projection>','exec'),mn)
pn={'need':need,'ref':lambda p,h:{'path':str(p),'sha256':h},'E':PurePosixPath(str(C/'evidence')),'ast':ast,'same':same};exec(compile(ast.parse(fragment),'<fixed V10 schema projection>','exec'),pn)
recipe_path=C/'persistent-string-promotion-launch-candidate-v7.json';recipe=json.loads(read(recipe_path,'183ed42735688f875bb58e58bc84b6473ce6462b536bc7f2eed061658be8d1f2'))
rr={'path':str(recipe_path),'sha256':checked[str(recipe_path)]};plan={'recipe':rr,'current_recipe':rr}
base={'resource_contract':copy.deepcopy(recipe['resource_contract']),'driver_sha256':recipe['producer']['sha256'],'partial_certificate_sha256':recipe['baseline_partial_result']['sha256'],'expected_reuse':577,'expected_fresh':117,'retained_predecessor':{'fictional':'immutable'}}
class Memory:
 def __init__(self):self.value=copy.deepcopy(recipe);self.reads=[]
 def raw(self,value):assert value=={'path':str(ns['MIGRATION'][0]),'sha256':ns['MIGRATION'][1]};self.reads.append(value);return migration.encode()
 def doc(self,value):assert value==rr;self.reads.append(value);return copy.deepcopy(self.value)
mat={'ref':lambda k:{'path':str(ns['MIGRATION'][0]),'sha256':ns['MIGRATION'][1]}if k=='source_migration'else None}
m=Memory();direct=mn['v12_current_plan'](copy.deepcopy(base),plan,recipe);projected=pn['current_base'](m,mat,plan,copy.deepcopy(base))
check('V10 one-literal V7 projection equals additive V12 final update',projected==direct)
check('projection preserves original predecessor',projected['retained_predecessor']==base['retained_predecessor'])
for name,mutate in [('oldV6 schema',lambda r:r.update(schema='persistent_string_promotion_v6_recovery_source_plan_v1')),('changed resources',lambda r:r['resource_contract']['fixed_arguments'].update(compile_seconds=301)),('changed producer',lambda r:r['producer'].update(sha256='0'*64)),('changed original origin',lambda r:r['baseline_partial_result'].update(sha256='0'*64)),('changed reuse',lambda r:r.update(expected_reuse=578)),('changed fresh',lambda r:r.update(expected_fresh=116))]:
 m=Memory();mutate(m.value);reject(name,lambda m=m:pn['current_base'](m,mat,plan,copy.deepcopy(base)))
check('future output directories still absent',not ns['OUT'].exists())
result={'schema':'promotion_v7_post_generator_source_checks_v1','checks':checks,'check_count':len(checks),'checked_source_metadata':checked,'source_generation_is_fictional_in_memory':True,'future_parameter_hashes_null_on_disk':True,'actual_post_source_generated':False,'actual_helper_or_issuer_executed':False,'current_physical_payload_read':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'source-checks.json'
with p.open('xb')as f:f.write((json.dumps(result,indent=2,sort_keys=True,allow_nan=False)+'\n').encode())
print(json.dumps({'checks':len(checks),'result_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'full_port_complete':False},sort_keys=True))
