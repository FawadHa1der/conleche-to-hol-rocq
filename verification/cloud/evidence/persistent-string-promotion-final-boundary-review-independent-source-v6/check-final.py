"""Finite independent Driver V6 review; operational modules are never imported."""
import ast,copy,datetime,hashlib,importlib.util,json,stat
from pathlib import Path
H=Path(__file__).parent;E=H.parent;C=E.parent;N=E/'persistent-string-promotion-final-boundary-review-source-v6';O=E/'persistent-string-promotion-final-boundary-review-source-v5'
b=(H/'check-component.py').read_bytes();assert hashlib.sha256(b).hexdigest()=='0d01c55fe39986b1cb4c5102860ac0b422ddc798c77228a97e3cd6114e572368'
sp=importlib.util.spec_from_file_location('_independent_checker_only',H/'check-component.py');m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m)
EXCEPTION=(str(E/'persistent-string-promotion-boundary-preparation-v9/input-inventory.json'),'0c9aa5b42a10e8af49147c8f846f05219c2fd24c317ecc4430a41204bee551e8')
PINS={'manifest.json':'6f701a8de32f75178cb9ca873fd5a02ce0797ac6817a0e998e8e029926d6a48b','freeze.json':'66ab27ac94fc2f60acf069ffa08e04134664ec17383dc592509ba94f23a08b0b','freeze-tool-return.json':'fbf30d8184f9e282f9cac3dde4d493b2230b8a704d1e75e0ef8cdc0683df35e9','concrete-source-context.json':'c6e8fcbb82cc43975a90bebf398dd56cd3f479b8bdcb3b2bef56f3b312364d84','CONTRACT.json':'8aac2cf685eeae62ca51d43ca35e826f1e92aa6cc717d442aa9baa9cd0411cfa','writer-closure-requirements.json':'6e6fb8d38c664c4c545a8c40d1a4507a6f79dce66d3195435fee5ba260781269','final-source-checks.json':'9044664398e7496ad9342cd3168d591656f9acfdbcb1d1d62e5a1a28b98834d4'}
ANCHORS={
'failure_peer':{'path':str(C/'persistent-string-promotion-boundary-v7-refusal-independent-review-v1.json'),'sha256':'c12200520ad8ef398e2ca381baf32b02a75034661f87c11e162e6acc64f8f39d'},
'failure_root':{'path':str(C/'persistent-string-promotion-final-boundary-v7-root-refusal-disposition-v1.json'),'sha256':'f7d1b81f79f473fa73b14262b873c6b5c0a1954af84c570ef2889681c1ca06b0'},
'issuer_root':{'path':str(C/'persistent-string-promotion-gate-materialization-issuer-root-source-review-v8.json'),'sha256':'fcd6b0b5f2530098bc89954dcadfdc8e2fa050f02037f0ddc8560aecebc0da30'},
'old_context':{'path':str(O/'concrete-source-context.json'),'sha256':'39e6e9921a513394babced5f5dfbce7b6248e6bdbc2c9ac2e56c6f2a26806c00'},
'post_root':{'path':str(C/'persistent-string-promotion-gate-materialization-root-post-root-source-review-v8.json'),'sha256':'15b933ea54f3b750d3bf5b1ce010344e9c6e52754efe0bf35cdee971767f909a'},
'writer_root':{'path':str(C/'persistent-string-promotion-gate-materialization-root-source-review-v5.json'),'sha256':'767ba2be785339b5fe38163152edc40ce41408a9a19a539a97f8ac9a5ab9566e'}}
MAXIMUM=0
FALSE={'actual_driver_executed':False,'actual_prepare_capture_or_scan_executed':False,'execution_authorization':False,'compiler_launch_authorized':False,'gate_issued':False,'current_process_absence_observed':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False,'selected_physical_payloads_read_or_statted':False}
def read(p,d):
 global MAXIMUM
 p=Path(p);limit=32*2**20 if(str(p),d)==EXCEPTION else 16*2**20
 s=p.lstat();m.check(p.resolve()==p and p.is_absolute()and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=limit,'bounded finite metadata '+str(p));raw=p.read_bytes();t=p.lstat();m.check((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)==(t.st_dev,t.st_ino,t.st_size,t.st_mtime_ns,t.st_ctime_ns)and m.digest(raw)==d,'physical exact stable metadata '+str(p));m.CHECKED[str(p)]=d;m.CACHE[str(p)]=raw;MAXIMUM=max(MAXIMUM,len(raw));return raw
def doc(p):return m.strict(m.CACHE[str(p)])
def ref(p):return {'path':str(p),'sha256':m.CHECKED[str(p)]}
def main():
 for p,d in m.PINS.items():read(p,d)
 for n,d in PINS.items():read(N/n,d)
 read(O/'CONTRACT.json','90b63daabbb9f11bd28ad2d539171693548a2ba42346ffc43dcfcfc527b934cd')
 read(H/'component-checks.json','b9ec82335c44ab184b1d1807ff9674fc3cec785a6d987f81629c76bece179d3b')
 component=doc(H/'component-checks.json');m.check(component['check_count']==402 and component['blocking_findings']==[],'component checks authenticated')
 manifest=doc(N/'manifest.json');freeze=doc(N/'freeze.json');context=doc(N/'concrete-source-context.json');contract=doc(N/'CONTRACT.json');wc=doc(N/'writer-closure-requirements.json')
 m.check(manifest['file_count']==len(manifest['files'])==271 and manifest['owned_file_count']==21,'exact final author manifest counts')
 m.check(freeze['manifest']==ref(N/'manifest.json')and freeze['source']==manifest['source']and freeze['context']==ref(N/'concrete-source-context.json'),'exact author freeze joins')
 for p,d in manifest['files'].items():read(p,d)
 m.check(sum(Path(p).parent==N for p in manifest['files'])==21,'exact21 owned author files')
 for record in (manifest,freeze,context,contract,wc):
  for k in ('proof_acceptance','full_port_complete','execution_authorization','compiler_launch_authorized','gate_issued','current_process_absence_observed'):m.check(record[k]is False,'author source-only flag '+k)
 m.check(context['context_anchors']==ANCHORS,'exact all six final anchors')
 anchors={}
 for k,r in ANCHORS.items():read(r['path'],r['sha256']);anchors[k]=doc(r['path'])
 for k in ('writer_root','post_root','issuer_root'):
  d=anchors[k];m.check(d['issuer']=='root'and d['source_review_passed']is True and d['blocking_findings']==[]and d['proof_acceptance']is d['full_port_complete']is False,'authentic source clearance '+k)
 m.check(anchors['failure_root']['prior_root_review_not_authority_for_retry']is True and anchors['failure_root']['required_implementation_count']==15,'old root explicitly superseded')
 m.check(anchors['failure_peer']['failure_accountability_review_passed']is True and len(anchors['failure_peer']['blocking_findings'])==2 and anchors['failure_peer']['source_runtime_clearance_complete']is False,'historical peer gaps preserved without positive admission')
 new=m.CACHE[str(N/'review.py')];old=m.CACHE[str(O/'review.py')];tables=m.constants(new);required={str(N/'review.py'):m.digest(new),**{str(p):d for p,d in tables['SOURCES'].values()},**tables['BOOTSTRAP_SOURCES']}
 m.check(len(required)==15 and all(m.CHECKED.get(p)==d for p,d in required.items()),'all15 directly derived pins physically hashed in own map')
 m.check(m.definitions(new)==m.definitions(old)and len(m.definitions(new))==22,'all22 actual runtime definitions still unchanged')
 maps=[anchors['old_context']['required_root_driver_clearance_context_pins']]+[anchors[k]['checked_files']for k in ('writer_root','post_root','issuer_root','failure_root','failure_peer')]+[required,{r['path']:r['sha256']for r in ANCHORS.values()}]
 m.check(len(maps[0])==132 and len(anchors['writer_root']['checked_files'])==88,'all historical132 and new writer88 preserved')
 union=m.merge(*maps)
 folders=[E/'persistent-string-promotion-final-boundary-v7-refusal-root-v1',E/'persistent-string-promotion-gate-materialization-root-review-source-v5',E/'persistent-string-promotion-gate-materialization-root-post-root-review-v8',E/'persistent-string-promotion-boundary-v7-refusal-independent-v1']
 control={}
 for folder in folders:
  paths=sorted(folder.iterdir());m.check(len(paths)<=32 and all(p.is_file()and not p.is_symlink()for p in paths),'finite exact control directory '+str(folder))
  for p in paths:m.check(str(p)in m.CHECKED,'control is authenticated in author manifest '+str(p));control[str(p)]=m.CHECKED[str(p)]
 for p in [E/'persistent-string-promotion-boundary-v7-refusal-independent-v1-seal-tool-return.json',E/'persistent-string-promotion-final-boundary-review-root-launch-v7/tool-terminal-collection.json',E/'persistent-string-promotion-final-boundary-review-root-launch-v7/start.json',E/'persistent-string-promotion-final-boundary-review-root-launch-v7/retained-refusal-stdout.json']:
  m.check(str(p)in m.CHECKED,'exact actual control is authenticated '+str(p));control[str(p)]=m.CHECKED[str(p)]
 union=m.merge(union,control)
 m.check(union==context['required_root_driver_clearance_context_pins']and len(union)==context['required_context_count']==251,'independent complete251 context union equality')
 m.check(context['required_runtime_implementation_pins']==contract['required_runtime_implementation_pins']==required,'contract and context contain exact runtime15')
 m.check(all(m.CHECKED.get(p)==d for p,d in union.items()),'all251 physically authenticated in own checked map')
 m.check(context['accepted_capture_and_review_context']==anchors['old_context']['accepted_capture_and_review_context'],'accepted capture/history/context bytefield-equivalent')
 m.check(context['sole_inventory_read_exception']=={'path':EXCEPTION[0],'sha256':EXCEPTION[1],'maximum_bytes':32*2**20}and context['source_read_bound_bytes']==16*2**20,'sole exact inventory size exception unchanged')
 m.check(wc['required_writer_root_checked_files']==anchors['writer_root']['checked_files']and wc['required_writer_root_source_review']==ANCHORS['writer_root'],'complete writer88 and root descriptor')
 fixed={str(E/'persistent-string-promotion-gate-materialization-source-v5'/n):m.CHECKED[str(E/'persistent-string-promotion-gate-materialization-source-v5'/n)]for n in ('materialize.py','command-template.json','guard-command-template.json','root-request-template.json','terminal-collection-contract.json')};fixed[ANCHORS['writer_root']['path']]=ANCHORS['writer_root']['sha256'];m.check(wc['fixed_source_control_pins']==fixed,'all six exact writer source/control pins')
 oldcontract=doc(O/'CONTRACT.json');expected=copy.deepcopy(oldcontract);expected.update(schema='persistent_string_promotion_final_boundary_review_source_contract_v6',source=ref(N/'review.py'),templates={n:ref(N/n)for n in ('command-template.json','capsule-template.json','terminal-collection-contract.json')},scope='Exactly HERE/CAPSULE/ROOT_REVIEW/OUT module assignments change; all22 runtime definitions and all resource/count limits unchanged.',required_runtime_implementation_pins=required,required_runtime_implementation_count=15,bootstrap_source_dependencies=tables['BOOTSTRAP_SOURCES']);expected['source_clearances']['writer_root']=ANCHORS['writer_root'];expected['source_clearances']['post_root']=ANCHORS['post_root'];expected['source_clearances']['prior_boundary_refusal']=ANCHORS['failure_root']
 for k in ('actual_driver_executed','actual_scan_executed','compiler_launch_authorized','current_process_absence_observed','execution_authorization','full_port_complete','gate_issued','proof_acceptance','usable_as_origin'):expected[k]=False
 m.check(expected==contract,'exact contract delta reconstruction')
 for p in union:m.check(not Path(p).is_relative_to(E/'persistent-string-promotion-final-boundary-review-v8')and p!=str(C/'persistent-string-promotion-final-boundary-review-root-capsule-v8.json'),'future boundary outputs excluded '+p)
 bt=ast.parse(m.CACHE[str(tables['SOURCES']['builder'][0])]);ba=m.assignments(bt);nodes=[ba['FALSE']]+[n for n in bt.body if isinstance(n,ast.FunctionDef)and n.name in ('require','false')];builder={};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<isolated MAT7 pure false>','exec'),builder)
 current=m.pure_clearance(new,N/'review.py',tables,builder);prior=m.pure_clearance(old,O/'review.py',tables,builder);oldroot=doc(C/'persistent-string-promotion-final-boundary-review-root-source-review-v5.json');oldcaps=doc(C/'persistent-string-promotion-final-boundary-review-root-capsule-v7.json')
 m.expect_error(lambda:prior(oldroot,oldcaps['input_refs']),'source clearance omits exact implementation','exact old issued map still rejected')
 exactmap=dict(m.CHECKED);fixture=copy.deepcopy(oldroot);fixture['checked_files']=exactmap;current(fixture,dict(exactmap));m.check(True,'actual unchanged predicate accepts exact physically checked final map in unissued fixture')
 for p in required:
  bad=copy.deepcopy(fixture);del bad['checked_files'][p];m.expect_error(lambda:current(bad,dict(exactmap)),'source clearance omits exact implementation','required implementation deletion refuses '+p)
 for p in exactmap:
  bad=dict(exactmap);del bad[p];m.expect_error(lambda:current(fixture,bad),'complete source clearance closure omitted from final map','every final source map omission from capsule refuses '+p)
 result={'schema':'persistent_string_promotion_final_boundary_review_independent_source_details_v6','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'retry_scope_peer','source':ref(N/'review.py'),'source_manifest':ref(N/'manifest.json'),'source_freeze':ref(N/'freeze.json'),'concrete_source_context':ref(N/'concrete-source-context.json'),'required_runtime_implementation_pins':required,'required_root_driver_clearance_context_pins':union,'required_writer_root_context':anchors['writer_root']['checked_files'],'context_anchors':ANCHORS,'checked_files':dict(sorted(m.CHECKED.items())),'checked_file_count':len(m.CHECKED),'component_checks_passed':402,'final_checks_passed':len(m.CHECKS),'checks':m.CHECKS,'all22runtime_definitions_byte_identical':True,'actual_old_issued_root_rejected':True,'exact_final_physically_checked_map_passes_unissued_root_shaped_fixture':True,'fixture_is_not_issued_root_authority':True,'root_must_test_its_actual_issued_map_and_actual_capsule_before_dispatch':True,'maximum_metadata_bytes_read':MAXIMUM,'sole_inventory_exception':{'path':EXCEPTION[0],'sha256':EXCEPTION[1],'maximum_bytes':32*2**20},'historical_failure_findings_preserved':True,'blocking_findings':[],**FALSE}
 raw=(json.dumps(result,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with(H/'details.json').open('xb')as f:f.write(raw)
 print(json.dumps({'final_checks_passed':len(m.CHECKS),'component_checks_passed':402,'checked_file_count':len(m.CHECKED),'context_count':len(union),'runtime_implementation_count':len(required),'details_sha256':m.digest(raw),'blocking_findings':[]}))
if __name__=='__main__':main()
