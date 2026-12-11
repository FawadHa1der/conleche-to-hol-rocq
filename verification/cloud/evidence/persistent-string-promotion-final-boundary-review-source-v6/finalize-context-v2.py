"""Additive source/metadata closure; never imports operational modules or issues authority."""
import ast,copy,datetime,hashlib,json,os,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent;OLD=E/'persistent-string-promotion-final-boundary-review-source-v5'
FALSE={'execution_authorization':False,'compiler_launch_authorized':False,'actual_driver_executed':False,'actual_scan_executed':False,'gate_issued':False,'current_process_absence_observed':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
EXCEPTION=(str(E/'persistent-string-promotion-boundary-preparation-v9/input-inventory.json'),'0c9aa5b42a10e8af49147c8f846f05219c2fd24c317ecc4430a41204bee551e8')
checked={};sizes={};checks=[]
def need(v,m):
 if not v:raise ValueError(m)
 checks.append(m)
def read(p,d=None):
 p=Path(p);a=p.lstat();cap=32*2**20 if (str(p),d)==EXCEPTION else 16*2**20
 need(p.is_absolute()and p.resolve()==p and stat.S_ISREG(a.st_mode)and a.st_nlink==1 and a.st_size<=cap,'finite canonical metadata/source '+str(p))
 with p.open('rb')as f:
  q=os.fstat(f.fileno());need((a.st_dev,a.st_ino,a.st_size,a.st_mtime_ns,a.st_ctime_ns)==(q.st_dev,q.st_ino,q.st_size,q.st_mtime_ns,q.st_ctime_ns),'open identity '+str(p));b=f.read(cap+1)
 z=p.lstat();need((a.st_dev,a.st_ino,a.st_size,a.st_mtime_ns,a.st_ctime_ns)==(z.st_dev,z.st_ino,z.st_size,z.st_mtime_ns,z.st_ctime_ns)and len(b)==a.st_size,'stable metadata '+str(p))
 h=hashlib.sha256(b).hexdigest();need(d is None or h==d,'exact metadata digest '+str(p));need(str(p)not in checked or checked[str(p)]==h,'no pin conflict '+str(p));checked[str(p)]=h;sizes[str(p)]=len(b);return b
def pairs(items):
 d={}
 for k,v in items:
  if k in d:raise ValueError('duplicate JSON key '+k)
  d[k]=v
 return d
def doc(p,d=None):return json.loads(read(p,d),object_pairs_hook=pairs,parse_constant=lambda x:(_ for _ in()).throw(ValueError('nonfinite JSON')))
def ref(p,d=None):read(p,d);return {'path':str(p),'sha256':checked[str(p)]}
def save(p,j):
 b=(json.dumps(j,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();need(len(b)<=16*2**20,'bounded new metadata '+str(p))
 with p.open('xb')as f:f.write(b);f.flush();os.fsync(f.fileno())
 return ref(p)
def merge(dst,src,label):
 need(type(src)is dict,label+' mapping')
 for p,d in src.items():need(p not in dst or dst[p]==d,label+' consistent '+p);dst[p]=d

def source_scope(p,d):
 raw=read(p,d);tree=ast.parse(raw);ns={'Path':Path};nodes=[n for n in tree.body if isinstance(n,ast.Assign)or isinstance(n,ast.FunctionDef)and n.name in ('need','source_clearance')]
 exec(compile(ast.Module(body=nodes,type_ignores=[]),str(p),'exec',dont_inherit=True,optimize=0),ns)
 return ns,tree,raw

def root_source(p,d):
 x=doc(p,d);need(x['issuer']=='root'and x['source_review_passed']is True and x['blocking_findings']==[] and x['proof_acceptance']is x['full_port_complete']is False,'passed source-only root '+str(p));return x

def main():
 need(len(sys.argv)==2 and len(sys.argv[1])==64 and all(c in '0123456789abcdef'for c in sys.argv[1]),'one actual post-root SHA argument')
 for n in ('CONTRACT.json','writer-closure-requirements.json','concrete-source-context.json','final-source-checks.json'):
  need(not(H/n).exists(),'exclusive final metadata '+n)
 src=ref(H/'review.py','23384f1a1c7d68d1c478902d432be0b4e0c73d9b8d530f3542fa262dfdb10f68');ns,tree,raw=source_scope(Path(src['path']),src['sha256'])
 oldns,oldtree,oldraw=source_scope(OLD/'review.py','49685c24f2bb98ba327d30c56f5b355b02f3ee8c14dd1a3527e465f872e27920')
 required={str(ns['SELF']):src['sha256'],**{str(p):d for p,d in ns['SOURCES'].values()},**ns['BOOTSTRAP_SOURCES']}
 need(len(required)==15 and len(ns['SOURCES'])==11 and len(ns['BOOTSTRAP_SOURCES'])==3,'derived exact15 implementation from actual source')
 need(required==doc(H/'required-implementation-pins.json','4659a6c48274dc156b88167daf6af4d1e40b86a048c245205f338fff92667410')['required_by_unchanged_source_clearance'],'declared implementation matches actual source')
 a=[n for n in oldtree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))];b=[n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))]
 need(len(a)==len(b)==22,'all22 definitions present')
 for x,y in zip(a,b):need(x.name==y.name and ast.get_source_segment(oldraw.decode(),x)==ast.get_source_segment(raw.decode(),y),'unchanged runtime definition '+x.name)
 for p,d in required.items():read(p,d)
 refs={
 'writer_root':ref(C/'persistent-string-promotion-gate-materialization-root-source-review-v5.json','767ba2be785339b5fe38163152edc40ce41408a9a19a539a97f8ac9a5ab9566e'),
 'post_root':ref(C/'persistent-string-promotion-gate-materialization-root-post-root-source-review-v8.json',sys.argv[1]),
 'issuer_root':ref(C/'persistent-string-promotion-gate-materialization-issuer-root-source-review-v8.json','fcd6b0b5f2530098bc89954dcadfdc8e2fa050f02037f0ddc8560aecebc0da30'),
 'failure_root':ref(C/'persistent-string-promotion-final-boundary-v7-root-refusal-disposition-v1.json','f7d1b81f79f473fa73b14262b873c6b5c0a1954af84c570ef2889681c1ca06b0'),
 'failure_peer':ref(C/'persistent-string-promotion-boundary-v7-refusal-independent-review-v1.json','c12200520ad8ef398e2ca381baf32b02a75034661f87c11e162e6acc64f8f39d'),
 'old_context':ref(OLD/'concrete-source-context.json','39e6e9921a513394babced5f5dfbce7b6248e6bdbc2c9ac2e56c6f2a26806c00')}
 writer=root_source(Path(refs['writer_root']['path']),refs['writer_root']['sha256']);post=root_source(Path(refs['post_root']['path']),refs['post_root']['sha256']);issuer=root_source(Path(refs['issuer_root']['path']),refs['issuer_root']['sha256'])
 failure=doc(Path(refs['failure_root']['path']),refs['failure_root']['sha256']);peer=doc(Path(refs['failure_peer']['path']),refs['failure_peer']['sha256']);oldcontext=doc(Path(refs['old_context']['path']),refs['old_context']['sha256'])
 need(failure['issuer']=='root'and failure['prior_root_review_not_authority_for_retry']is True and failure['required_implementation_count']==15,'failed root supersession retained')
 need(peer['failure_accountability_review_passed']is True and len(peer['blocking_findings'])==2 and peer['source_runtime_clearance_complete']is False,'historical peer findings retained without treating as admission')
 need(len(writer['checked_files'])==88 and len(oldcontext['required_root_driver_clearance_context_pins'])==132,'exact writer88 and historical132')
 required_context={}
 for label,m in [('old132',oldcontext['required_root_driver_clearance_context_pins']),('writer',writer['checked_files']),('post',post['checked_files']),('issuer',issuer['checked_files']),('failure',failure['checked_files']),('failurepeer',peer['checked_files']),('implementation15',required),('explicit',{v['path']:v['sha256']for v in refs.values()})]:merge(required_context,m,label)
 # Actual refusal and root review terminal evidence are metadata controls, never ordinary jobs.
 folders=[E/'persistent-string-promotion-final-boundary-v7-refusal-root-v1',E/'persistent-string-promotion-gate-materialization-root-review-source-v5',E/'persistent-string-promotion-gate-materialization-root-post-root-review-v8',E/'persistent-string-promotion-boundary-v7-refusal-independent-v1']
 for folder in folders:
  entries=sorted(folder.iterdir());need(len(entries)<=32 and all(p.is_file()and not p.is_symlink()for p in entries),'bounded known control folder '+str(folder))
  for p in entries:r=ref(p);merge(required_context,{r['path']:r['sha256']},'controlfolder')
 for p in [E/'persistent-string-promotion-boundary-v7-refusal-independent-v1-seal-tool-return.json',E/'persistent-string-promotion-final-boundary-review-root-launch-v7/tool-terminal-collection.json',E/'persistent-string-promotion-final-boundary-review-root-launch-v7/start.json',E/'persistent-string-promotion-final-boundary-review-root-launch-v7/retained-refusal-stdout.json']:
  r=ref(p);merge(required_context,{r['path']:r['sha256']},'actualcontrol')
 for p,d in sorted(required_context.items()):read(p,d)
 need(all(checked.get(p)==d for p,d in required_context.items()),'entire final context physically authenticated')
 wt=E/'persistent-string-promotion-gate-materialization-source-v5';fixed={}
 for n in ('materialize.py','command-template.json','guard-command-template.json','root-request-template.json','terminal-collection-contract.json'):
  r=ref(wt/n);need(writer['checked_files'].get(r['path'])==r['sha256'],'writer fixed source in issued root '+n);fixed[r['path']]=r['sha256']
 fixed[refs['writer_root']['path']]=refs['writer_root']['sha256']
 wc=save(H/'writer-closure-requirements.json',{'schema':'persistent_string_promotion_final_boundary_review_writer_closure_requirements_v1','source_only':True,'required_writer_root_source_review':refs['writer_root'],'required_writer_root_source_review_path':refs['writer_root']['path'],'required_writer_root_source_review_sha256':refs['writer_root']['sha256'],'fixed_source_control_pins':fixed,'required_writer_root_checked_files':writer['checked_files'],'root_source_context_entries':len(writer['checked_files']),'source_context_entries_rehashed':len(writer['checked_files']),'root_driver_source_clearance_obligation':'Include exact SELF+all11 SOURCES+all3 BOOTSTRAP and all context entries in the actual root review and actual capsule; execute unchanged source_clearance on exact issued maps.','runtime_enforcement':'Unchanged driver source_clearance and writer derive_final_map.','cycle_boundary':'Future V8 capsule/report/acceptance/gate/request/terminal outputs are excluded; failed V7 controls are immutable ancestry.',**FALSE})
 templates={n:ref(H/n)for n in ('command-template.json','capsule-template.json','terminal-collection-contract.json')}
 contract=doc(OLD/'CONTRACT.json','90b63daabbb9f11bd28ad2d539171693548a2ba42346ffc43dcfcfc527b934cd');contract.update(schema='persistent_string_promotion_final_boundary_review_source_contract_v6',source=src,templates=templates,scope='Exactly HERE/CAPSULE/ROOT_REVIEW/OUT module assignments change; all22 runtime definitions and all resource/count limits unchanged.',required_runtime_implementation_pins=required,required_runtime_implementation_count=15,bootstrap_source_dependencies=ns['BOOTSTRAP_SOURCES'])
 contract['source_clearances']['writer_root']=refs['writer_root'];contract['source_clearances']['post_root']=refs['post_root'];contract['source_clearances']['prior_boundary_refusal']=refs['failure_root'];contract.update(FALSE);cr=save(H/'CONTRACT.json',contract)
 ctx={'schema':'persistent_string_promotion_final_boundary_review_v6_concrete_source_context_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':src,'source_generation':ref(H/'source-generation.json'),'writer_closure_requirements':wc,'source_contract':cr,'context_anchors':refs,'accepted_capture_and_review_context':oldcontext['accepted_capture_and_review_context'],'required_root_driver_clearance_context_pins':dict(sorted(required_context.items())),'required_context_count':len(required_context),'required_runtime_implementation_pins':required,'historical132_preserved':True,'complete_writer_checked_map_preserved':True,'complete_post_checked_map_preserved':True,'complete_failure_root_and_peer_checked_maps_preserved':True,'old_refusal_peer_findings_preserved_as_historical_accountability':True,'root_driver_clearance_obligation':'Physically hash the exact15 runtime pins and every required context leaf; test unchanged source_clearance with the exact final proposed root record, then prove full issued-map inclusion in the actual capsule before dispatch.','context_declared_payload_maps_recursively_followed':False,'selected_payload_contents_read':False,'inert_template_runtime_hashes_remain_null_by_design':True,'new_ordinary_proof_or_audit_or_archive_job_added':False,'actual_capsule_not_generated':True,'source_read_bound_bytes':16*2**20,'sole_inventory_read_exception':{'path':EXCEPTION[0],'sha256':EXCEPTION[1],'maximum_bytes':32*2**20},**FALSE}
 ctxref=save(H/'concrete-source-context.json',ctx)
 # Compile only exact pure predicate definitions and literal assignments, never module imports/main.
 bp,bd=ns['SOURCES']['builder'];bt=ast.parse(read(bp,bd));bn={'FALSE':{'proof_acceptance':False,'full_port_complete':False}}
 selected=[n for n in bt.body if isinstance(n,ast.FunctionDef)and n.name in ('require','false')];need(len(selected)==2,'exact builder pure predicates');exec(compile(ast.Module(body=selected,type_ignores=[]),str(bp),'exec',dont_inherit=True,optimize=0),bn)
 oldroot=doc(C/'persistent-string-promotion-final-boundary-review-root-source-review-v5.json','bf893f0cba4bb9c543a09aad1a6bd65b81c3b385f11bbb86108f6da974a2aeb6')
 oldrequired={str(oldns['SELF']):'49685c24f2bb98ba327d30c56f5b355b02f3ee8c14dd1a3527e465f872e27920',**{str(p):d for p,d in oldns['SOURCES'].values()},**oldns['BOOTSTRAP_SOURCES']}
 missing={p:d for p,d in oldrequired.items()if oldroot['checked_files'].get(p)!=d};need(missing==oldns['BOOTSTRAP_SOURCES'],'exact issued V5 map misses exactly3 bootstrap pins')
 try:oldns['source_clearance'](oldroot,oldrequired[str(oldns['SELF'])],oldroot['checked_files'],{'builder':bn})
 except ValueError as ex:need(str(ex)=='source clearance omits exact implementation','actual old issued V5 predicate rejection')
 else:raise ValueError('old issued root unexpectedly passed')
 proposed={'issuer':'root','schema':'SOURCE_ONLY_UNISSUED_PREDICATE_FIXTURE','source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),**FALSE}
 proposed['source_review_passed']=True
 ns['source_clearance'](proposed,src['sha256'],dict(proposed['checked_files']),{'builder':bn});need(True,'same exact physically authenticated proposed map passes unchanged predicate')
 for p in required:
  bad=copy.deepcopy(proposed);del bad['checked_files'][p]
  try:ns['source_clearance'](bad,src['sha256'],proposed['checked_files'],{'builder':bn})
  except ValueError as ex:need(str(ex)=='source clearance omits exact implementation','missing exact implementation rejected '+p)
  else:raise ValueError('missing implementation passed')
 for p in proposed['checked_files']:
  pins=dict(proposed['checked_files']);del pins[p]
  try:ns['source_clearance'](proposed,src['sha256'],pins,{'builder':bn})
  except ValueError as ex:need(str(ex)=='complete source clearance closure omitted from final map','missing exact capsule context rejected '+p)
  else:raise ValueError('missing context passed')
 report=save(H/'final-source-checks.json',{'schema':'persistent_string_promotion_final_boundary_review_source_checks_v6','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':src,'context':ctxref,'checks_passed':len(checks),'checks':checks,'checked_files':proposed['checked_files'],'checked_file_count':len(proposed['checked_files']),'required_runtime_implementation_pins':required,'old_issued_root_missing_pins':missing,'old_issued_map_rejected_by_old_actual_predicate':True,'new_exact_source_only_proposed_map_passed':True,'each15_missing_implementation_rejected':True,'each_checked_pin_missing_from_capsule_rejected':True,'fixture_has_no_root_authority':True,'maximum_metadata_read_bytes':max(sizes.values()),'selected_payload_contents_read':False,**FALSE})
 print(json.dumps({'source':src,'context':ctxref,'contract':cr,'writer_closure':wc,'checks':report,'context_count':len(required_context),'checked_count':len(proposed['checked_files']),'checks_passed':len(checks),'final_freeze_pending':True,**FALSE},sort_keys=True))
if __name__=='__main__':main()
