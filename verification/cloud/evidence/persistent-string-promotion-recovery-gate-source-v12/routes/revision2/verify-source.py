"""Exact successor delta and targeted direct42707 closure refusals only."""
import ast,copy,hashlib,json
from pathlib import Path
H=Path(__file__).resolve().parent;P=H.parent;C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence'
checks=[];checked={}
def check(name,value):
 if not value:raise ValueError(name)
 checks.append(name)
def bad(name,fn):
 try:fn()
 except (ValueError,RuntimeError,TypeError,KeyError):checks.append('refused '+name)
 else:raise ValueError('accepted '+name)
def read(ref):
 p=Path(ref['path']);check('only bounded JSON/source metadata '+p.name,p.is_relative_to(C)and p.suffix in('.py','.json')and not p.is_symlink())
 b=p.read_bytes();check('exact finite metadata '+p.name,len(b)<=16*1024**2 and hashlib.sha256(b).hexdigest()==ref['sha256']);checked[str(p)]=ref['sha256'];return b
def main():
 old=(P/'recovery_operational_v12.draft.py').read_text();new=(H/'recovery_operational_v12.draft.py').read_text();a=ast.parse(old);b=ast.parse(new)
 sourcehash=hashlib.sha256(new.encode()).hexdigest();ns={'__name__':'_inert_raw_closure_fixture'};exec(compile(b,'<raw-closure-fixture>','exec'),ns)
 for node in a.body:
  if isinstance(node,(ast.FunctionDef,ast.ClassDef)):
   current=next(n for n in b.body if isinstance(n,type(node))and n.name==node.name)
   if node.name=='v12_direct_diagnostic':
    changed=copy.deepcopy(current)
    class Strip(ast.NodeTransformer):
     def visit_Expr(self,n):
      if isinstance(n.value,ast.Call)and isinstance(n.value.func,ast.Name)and n.value.func.id=='v12_direct42707_raw_closure':return None
      return self.generic_visit(n)
    changed=Strip().visit(changed);check('one exact call is sole direct function change',ast.dump(node,include_attributes=False)==ast.dump(changed,include_attributes=False))
   else:check('unchanged predecessor definition '+node.name,ast.get_source_segment(old,node)==ast.get_source_segment(new,current))
 for node in a.body:
  if isinstance(node,ast.Assign):check('old assignment conserved '+ast.unparse(node.targets[0]),any(isinstance(n,ast.Assign)and ast.dump(n,include_attributes=False)==ast.dump(node,include_attributes=False)for n in b.body))
 spec=ns['V12_DIRECT_SPECS'][42707]
 docs={ref['path']:json.loads(read(ref))for ref in [spec['receipt'],spec['collection'],spec['ancestry'],ns['V12_TIMING_ROOT_ACTUAL']]}
 receipt=docs[spec['receipt']['path']];collection=docs[spec['collection']['path']];observation=docs[spec['ancestry']['path']];root=docs[ns['V12_TIMING_ROOT_ACTUAL']['path']]
 class Memory:
  def __init__(self,root_override=None):self.requests=[];self.root=root if root_override is None else root_override
  def doc(self,ref):check('new helper reads only exact root descriptor',ref==ns['V12_TIMING_ROOT_ACTUAL']);return self.root
  def raw(self,ref):self.requests.append(ref);return b'FICTIONAL_NOT_RUNTIME_PAYLOAD'
 legacy={'v10_provenance':lambda *a:{'before_source':{'path':str(E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v'),'sha256':'5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'}},'v12_prior_pool_provenance':lambda *a:{'before_source':{'path':ns['V11_POOL_CHECKED_BEFORE'],'sha256':ns['V11_POOL_CHECKED_OLD']}},'v12_pool_provenance':lambda *a:{'before_source':{'path':ns['V12_POOL_CHECKED_BEFORE'],'sha256':ns['V12_POOL_CHECKED_OLD']}}}
 call=lambda mem,r:ns['v12_direct42707_raw_closure'](mem,spec,r,collection,observation,legacy,{})
 memory=Memory();call(memory,receipt)
 check('exact four original evidence leaves consumed',memory.requests[:4]==[{'path':spec['attempt']+'/'+name,'sha256':sha}for name,sha in ns['V12_TIMING_RAW_EVIDENCE'].items()])
 check('complete timing root checked map consumed',len(memory.requests)==4+len(root['checked_files']))
 for name in ns['V12_TIMING_RAW_EVIDENCE']:
  changed=copy.deepcopy(receipt);changed['evidence_files'].pop(name);bad('missing raw leaf '+name,lambda:call(Memory(),changed))
  changed=copy.deepcopy(receipt);changed['evidence_files'][name]='0'*64;bad('changed raw digest '+name,lambda:call(Memory(),changed))
  changedroot=copy.deepcopy(root);changedroot['checked_files'].pop(spec['attempt']+'/'+name);bad('root omitted raw leaf '+name,lambda:call(Memory(changedroot),receipt))
 for name,key,value in [('replayed root session','actual_tool_session',46293),('replayed successful status','status','command_passed_not_proof_accepted'),('changed receipt descriptor','receipt',{**spec['receipt'],'sha256':'0'*64}),('invented kernel credit','kernel_audit_accepted',True),('changed sample census','resource_samples',2877)]:
  changedroot=copy.deepcopy(root);changedroot[key]=value;bad(name,lambda:call(Memory(changedroot),receipt))
 changed=copy.deepcopy(receipt);changed['stop_action'][0]['pid']=1;bad('changed stopped identity',lambda:call(Memory(),changed))
 report={'schema':'persistent_string_promotion_v12_raw_closure_source_checks_v1','candidate_sha256':sourcehash,'checks_passed':len(checks),'checks':checks,'checked_source_and_retained_json':checked,'inherits208_frozen_predecessor_checks':True,'fictional_payload_reader_used':True,'actual_runtime_admission_performed':False,'payload_bytes_read_or_hashed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
 with(H/'source-checks.json').open('xb')as f:f.write(raw)
 print(json.dumps({'checks':len(checks),'candidate_sha256':sourcehash,'report_sha256':hashlib.sha256(raw).hexdigest(),'full_port_complete':False}))
if __name__=='__main__':main()
