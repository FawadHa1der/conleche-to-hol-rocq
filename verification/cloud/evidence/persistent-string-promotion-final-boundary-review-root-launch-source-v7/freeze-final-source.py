"""Seal final concrete source and byte-identical placements; no runtime invocation."""
import ast,copy,datetime,hashlib,json,re,stat
from pathlib import Path
H=Path(__file__).parent;E=H.parent;C=E.parent;OLD=E/'persistent-string-promotion-final-boundary-review-root-launch-v6';O=E/'persistent-string-promotion-final-boundary-review-root-launch-v7'
F={'issuer_or_confirmer_executed':False,'actual_capsule_or_request_created':False,'actual_boundary_capture_performed':False,'current_process_absence_observed':False,'gate_created':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
checked={}
def sha(b):return hashlib.sha256(b).hexdigest()
def ref(p,h):return {'path':str(p),'sha256':h}
def read(p,want=None):
 p=Path(p);s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve()==p and s.st_size<=16*2**20
 b=p.read_bytes();z=p.lstat();assert(s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)==(z.st_ino,z.st_size,z.st_mtime_ns,z.st_ctime_ns);h=sha(b);assert want is None or h==want;assert str(p)not in checked or checked[str(p)]==h;checked[str(p)]=h;return b
def doc(p,want=None):return json.loads(read(p,want))
read(H/'adapt.py','35d893b777421c03ac86171ec14a2c84cd0a4b63ed8ce2aebaba57e886cc2134')
component=doc(H/'component-manifest.json','392c0e767790ea030565e5cca771319bfadd7bd3570e64670fe2501cb6c6553d');read(H/'component-freeze.json','472501c818a497740cd70b72fdca3fa50891236408636e2db058c54811140bea')
for p,h in component['files'].items():read(p,h)
pending=doc(H/'PARAMETERS.pending.json','a2238cd760f1ac82629bd067491966f9e774ee10ad41957a71c9d50f45171758');parameters=doc(H/'PARAMETERS.resolved.json','a4ab767f6b6c75171faaa151fb9fb3c3bf436c13671815aaa0c9997ad4e84acb')
expected=copy.deepcopy(pending);expected['descriptors']['boundary_source_root_review']['sha256']='bf893f0cba4bb9c543a09aad1a6bd65b81c3b385f11bbb86108f6da974a2aeb6';assert parameters==expected
assert all(type(v['sha256'])is str and re.fullmatch('[0-9a-f]{64}',v['sha256'])for v in parameters['descriptors'].values())
rootref=parameters['descriptors']['boundary_source_root_review'];root=doc(rootref['path'],rootref['sha256']);assert root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[]
assert root['checked_files'][str(E/'persistent-string-promotion-final-boundary-review-source-v5/review.py')]=='49685c24f2bb98ba327d30c56f5b355b02f3ee8c14dd1a3527e465f872e27920'
assert root['checked_files'][str(C/'persistent-string-promotion-final-boundary-review-independent-source-review-v5.json')]=='147614f9a08a39e6976df693acc8ebaedeeae280663ba86934aed60528d1faa1'
generation=doc(H/'source-generation.json','fefb881bf9ccff78bf4c7f9748aed7041224269230c295ee2b802684bf027550');assert generation['parameters']==ref(H/'PARAMETERS.resolved.json','a4ab767f6b6c75171faaa151fb9fb3c3bf436c13671815aaa0c9997ad4e84acb')and generation['external_control_descriptors_bound_without_dereferencing']==parameters['descriptors']
for p,h in generation['files'].items():read(p,h)
placement=doc(H/'source-placement.json','5777ca0c433cc2ddbcbf7c10be0dc1ee7cf1aab0321fc679a49c5d973c64cdb0')
for row in placement['sources']:
 a=read(row['candidate']['path'],row['candidate']['sha256']);b=read(row['placed_source']['path'],row['placed_source']['sha256']);assert a==b and len(a)==row['bytes']and row['byte_identical']is True
assert len(placement['sources'])==2
for name,expected_sha in {'issue-capsule.py':'d660c63f7406089f285ed070e5b63781d21bd4f9ff474e3862238bc4b0d35e22','confirm-boundary.py':'c9ee106db2d8807a21519c892d885a51051745293d23070825fe95e1e2701ce8'}.items():
 report=doc(H/name.replace('.py','.conservation.json'));old=read(report['baseline']['path'],report['baseline']['sha256']);new=read(O/name,expected_sha)
 before=ast.parse(old);after=ast.parse(new)
 defs=lambda tree,raw:{n.name:(ast.dump(n,include_attributes=False),ast.get_source_segment(raw.decode(),n))for n in tree.body if isinstance(n,ast.FunctionDef)}
 assert defs(before,old)==defs(after,new)and len(defs(before,old))==(6 if name=='issue-capsule.py'else 5)
 assert report['string_literal_count']==(32 if name=='issue-capsule.py'else 7)and report['count_literal_changes']==(1 if name=='issue-capsule.py'else 0)
 swaps={(type(row['before']).__name__,row['before']):row['after']for row in report['changes']}
 class Expected(ast.NodeTransformer):
  def visit_Constant(self,n):
   key=(type(n.value).__name__,n.value)
   if key in swaps:n.value=swaps[key]
   return n
 assert ast.dump(Expected().visit(before),include_attributes=False)==ast.dump(after,include_attributes=False)
 assert report['all_function_bytes_and_AST_unchanged']is report['all_other_AST_unchanged']is True
actual=doc(H/'source-generation-tool-return.json');assert actual['chunk_id']=='31d5fc'and actual['exit_code']==0 and json.loads(actual['output'])==generation
placed=doc(H/'source-placement-tool-return.json');assert placed['chunk_id']=='6f9272'and placed['exit_code']==0
for p in sorted(H.iterdir()):
 if p.is_file():read(p)
files={p:h for p,h in checked.items()if Path(p).is_relative_to(H)or Path(p).parent==O}
def save(name,v):
 b=(json.dumps(v,indent=2,sort_keys=True)+'\n').encode();assert len(b)<=16*2**20;p=H/name
 with p.open('xb')as f:f.write(b)
 return ref(p,sha(b))
manifest=save('manifest.json',{'schema':'persistent_string_promotion_boundary_root_launch_v7_final_source_manifest_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'files':files,'file_count':len(files),'checked_source_metadata_files':checked,'generator':ref(H/'adapt.py',checked[str(H/'adapt.py')]),'component_manifest':ref(H/'component-manifest.json',checked[str(H/'component-manifest.json')]),'resolved_parameters':generation['parameters'],'root_source_review':rootref,'declared_external_control_descriptors':parameters['descriptors'],'source_generation':ref(H/'source-generation.json',checked[str(H/'source-generation.json')]),'source_placement':ref(H/'source-placement.json',checked[str(H/'source-placement.json')]),'placed_sources':[r['placed_source']for r in placement['sources']],'declared_binding_preparation_and_nested_maps_not_dereferenced_by_adapter':True,'complete_real_source_parameters':True,'all_six_issuer_and_five_confirmer_helpers_byte_identical':True,**F})
freeze=save('freeze.json',{'schema':'persistent_string_promotion_boundary_root_launch_v7_final_source_freeze_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':manifest,'file_count':len(files),'placed_sources':[r['placed_source']for r in placement['sources']],'source_generation':ref(H/'source-generation.json',checked[str(H/'source-generation.json')]),'source_placement':ref(H/'source-placement.json',checked[str(H/'source-placement.json')]),'exact_tool_return_outside_manifest':str(H/'freeze-tool-return.json'),'final_independent_source_review_pending':True,'no_further_author_writes_planned_except_exact_trailing_freeze_return':True,**F})
print(json.dumps({'manifest':manifest,'freeze':freeze,'files':len(files),'checked_source_metadata_files':len(checked),'placed_sources':[r['placed_source']for r in placement['sources']],'runtime_executed':False},sort_keys=True))
