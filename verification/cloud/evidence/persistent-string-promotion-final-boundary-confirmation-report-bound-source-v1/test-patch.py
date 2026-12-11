"""Targeted pure raw-reader fixtures, with virtual stat sizes and bytes only."""
import ast,hashlib,json,types
from pathlib import Path,PurePosixPath
D=Path(__file__).parent;source=(D/'patch-confirm.py').read_bytes();assert hashlib.sha256(source).hexdigest()=='5294c4aeab745f83388e4a06f4b5a2698d333c9aea348947da53cdf21e53e09b'
t=ast.parse(source);ns={'__file__':str(D/'patch-confirm.py'),'__name__':'source_fixture'};exec(compile(ast.Module(body=[n for n in t.body if not isinstance(n,ast.If)],type_ignores=[]),'<source patch fixtures>','exec'),ns)
raw=(ns['H8']/'confirm-boundary.candidate.py').read_bytes();new,conservation=ns['patch'](raw);target=next(n for n in ast.parse(new).body if isinstance(n,ast.FunctionDef)and n.name=='raw')
fs={};reads=[];payload=b'fictional report bytes';digest=hashlib.sha256(payload).hexdigest()
class FakePath:
 def __init__(self,p):self.name=p.name if isinstance(p,FakePath)else str(PurePosixPath(p))
 def __truediv__(self,p):return FakePath(str(PurePosixPath(self.name)/p))
 def __eq__(self,p):return isinstance(p,FakePath)and self.name==p.name
 def __str__(self):return self.name
 def row(self):
  row=fs[self.name]
  return fs[row['target']]if 'target'in row else row
 def stat(self):return types.SimpleNamespace(st_size=self.row()['size'])
 def read_bytes(self):reads.append(self.name);return self.row()['bytes']
A=FakePath(str(ns['PHYSICAL_PATH'].parent));env={'Path':FakePath,'A':A,'hashlib':hashlib,'checked':{}};exec(compile(ast.Module(body=[target],type_ignores=[]),'<raw only with fake filesystem>','exec'),env)
cases=[]
def case(label,path,size,accept,pin=digest,alias_target=None):
 fs.clear();reads.clear();env['checked'].clear();row={'size':size,'bytes':payload}
 if alias_target is None:fs[path]=row
 else:fs[path]={'target':alias_target};fs[alias_target]=row
 failed=False
 try:result=env['raw'](path,pin)
 except AssertionError:failed=True
 assert failed is not accept,label
 if accept:assert result==payload and env['checked']=={path:digest}and reads==[path]
 else:
  assert env['checked']=={}
  if pin==digest:assert reads==[],label+' refused before read'
 cases.append({'name':label,'expected_acceptance':accept,'passed':True})
physical=str(ns['PHYSICAL_PATH']);other=str(ns['PHYSICAL_PATH'].parent/'review-result.json');old=physical.replace('review-v8','review-v7')
case('exact physical path at128MiB accepted',physical,128*2**20,True)
case('exact physical path above128MiB refused before read',physical,128*2**20+1,False)
case('exact physical path above64MiB accepted',physical,64*2**20+1,True)
case('other metadata at64MiB accepted',other,64*2**20,True)
case('other metadata above64MiB refused',other,64*2**20+1,False)
case('old OUT physical path above64MiB refused',old,64*2**20+1,False)
case('other directory same basename refused','/fictional/other/physical-capture.json',64*2**20+1,False)
case('lexical symlink alias to selected physical target receives no exception','/fictional/link-to-physical.json',64*2**20+1,False,alias_target=physical)
case('exact physical digest mismatch refuses without checked-map credit',physical,128*2**20,False,pin='0'*64)
case('ordinary metadata digest mismatch still refuses',other,1,False,pin='0'*64)
assert conservation['unchanged_functions']==['doc','ref','same','save']and conservation['all_bytes_outside_comparator_rhs_identical']and conservation['all_other_AST_identical']
result={'schema':'persistent_string_promotion_boundary_confirmation_report_bound_targeted_fixtures_v1','source':{'path':str(D/'patch-confirm.py'),'sha256':hashlib.sha256(source).hexdigest()},'test_source':{'path':str(Path(__file__)),'sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},'cases':cases,'total':len(cases),'all_passed':True,'four_other_helpers_and_remaining_AST_unchanged':True,'virtual_stat_sizes_only_no_large_file_allocation':True,'raw_executed_only_with_fake_Path_stat_read':True,'real_target_module_or_confirmation_executed':False,'new_generic_symlink_validator_claimed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode();p=D/'targeted-fixtures.json'
with p.open('xb')as f:f.write(b)
print(json.dumps({'report':{'path':str(p),'sha256':hashlib.sha256(b).hexdigest()},'targeted_cases':len(cases),'all_passed':True},sort_keys=True))
