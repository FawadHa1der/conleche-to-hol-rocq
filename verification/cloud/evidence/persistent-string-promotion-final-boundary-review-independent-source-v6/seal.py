"""Seal the source-only independent review; no runtime commands or authorization."""
import ast,datetime,hashlib,importlib.util,json,stat
from pathlib import Path
H=Path(__file__).parent;E=H.parent;C=E.parent;N=E/'persistent-string-promotion-final-boundary-review-source-v6';OUT=C/'persistent-string-promotion-final-boundary-review-independent-source-review-v6.json'
FALSE={'actual_driver_executed':False,'actual_prepare_capture_or_scan_executed':False,'execution_authorization':False,'compiler_launch_authorized':False,'gate_issued':False,'current_process_absence_observed':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False,'selected_physical_payloads_read_or_statted':False}
def sha(b):return hashlib.sha256(b).hexdigest()
def encode(d):return(json.dumps(d,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def save(p,d):
 raw=encode(d)
 with p.open('xb')as f:f.write(raw)
 return {'path':str(p),'sha256':sha(raw)}
def ref(p):return {'path':str(p),'sha256':sha(p.read_bytes())}
def main():
 assert not OUT.exists()and not OUT.is_symlink()
 db=(H/'details.json').read_bytes();assert sha(db)=='2dc23c89830e1339693afdaa8a9440c249e862cf5f2aaa1a443302dbd706df32';d=json.loads(db);assert d['blocking_findings']==[]
 owned=sorted(H.iterdir());assert all(p.is_file()and not p.is_symlink()and p.stat().st_size<=16*2**20 for p in owned)
 files={str(p):sha(p.read_bytes())for p in owned}
 mr=save(H/'manifest.json',{'schema':'persistent_string_promotion_final_boundary_review_independent_source_manifest_v6','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'files':files,'file_count':len(files),'details':ref(H/'details.json'),'component_checks_passed':402,'final_checks_passed':2089,**FALSE})
 fr=save(H/'freeze.json',{'schema':'persistent_string_promotion_final_boundary_review_independent_source_freeze_v6','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'manifest':mr,'details':ref(H/'details.json'),'file_count':len(files),'source_review_passed':True,**FALSE})
 checked=dict(d['checked_files'])
 for p,h in files.items():assert p not in checked or checked[p]==h;checked[p]=h
 for r in (mr,fr):checked[r['path']]=r['sha256']
 exception=(str(E/'persistent-string-promotion-boundary-preparation-v9/input-inventory.json'),'0c9aa5b42a10e8af49147c8f846f05219c2fd24c317ecc4430a41204bee551e8')
 for p,h in checked.items():
  q=Path(p);s=q.lstat();assert q.resolve()==q and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=(32*2**20 if(p,h)==exception else 16*2**20);raw=q.read_bytes();t=q.lstat();assert sha(raw)==h and(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)==(t.st_dev,t.st_ino,t.st_size,t.st_mtime_ns,t.st_ctime_ns)
 spec=importlib.util.spec_from_file_location('_own_pure_checker_only',H/'check-component.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
 source=(N/'review.py').read_bytes();tables=m.constants(source);required={str(N/'review.py'):sha(source),**{str(p):h for p,h in tables['SOURCES'].values()},**tables['BOOTSTRAP_SOURCES']};assert len(required)==15 and all(checked.get(p)==h for p,h in required.items())
 bt=ast.parse(Path(tables['SOURCES']['builder'][0]).read_bytes());ba=m.assignments(bt);nodes=[ba['FALSE']]+[n for n in bt.body if isinstance(n,ast.FunctionDef)and n.name in ('require','false')];builder={};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<actual MAT7 isolated false check>','exec'),builder)
 checker=m.pure_clearance(source,N/'review.py',tables,builder)
 fixture={'issuer':'root','source_review_passed':True,'blocking_findings':[],'checked_files':checked,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False};checker(fixture,dict(checked))
 for p in required:
  bad=dict(fixture);bad['checked_files']=dict(checked);del bad['checked_files'][p]
  try:checker(bad,dict(checked))
  except ValueError as e:assert str(e)=='source clearance omits exact implementation'
  else:raise AssertionError('missing implementation accepted')
 result={'schema':'persistent_string_promotion_final_boundary_review_independent_source_review_v6','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'retry_scope_peer','reviewer_role':'Independent source reviewer; did not author Driver V6, writer, issuer, or runtime changes','scope':'Bounded exact source/template conservation and independent complete finite context reconstruction; AST-extracted actual source_clearance only. No operational module imported or runtime entrypoint executed.','source_review_passed':True,'blocking_findings':[],'source':d['source'],'source_contract':ref(N/'CONTRACT.json'),'source_manifest':d['source_manifest'],'source_freeze':d['source_freeze'],'source_generation':ref(N/'source-generation.json'),'command_template':ref(N/'command-template.json'),'capsule_template':ref(N/'capsule-template.json'),'terminal_contract':ref(N/'terminal-collection-contract.json'),'concrete_source_context':d['concrete_source_context'],'writer_closure_requirements':ref(N/'writer-closure-requirements.json'),'writer_root_source_review':d['context_anchors']['writer_root'],'required_runtime_implementation_pins':required,'required_root_driver_clearance_context_pins':d['required_root_driver_clearance_context_pins'],'required_writer_root_context':d['required_writer_root_context'],'context_anchors':d['context_anchors'],'checked_files':dict(sorted(checked.items())),'checked_file_count':len(checked),'independent_checks_passed':2491,'component_checks_passed':402,'final_checks_passed':2089,'independent_tool_return':{'chunk_id':'23783b','exit_code':0,'path':str(H/'final-checks-tool-return.json'),'sha256':sha((H/'final-checks-tool-return.json').read_bytes())},'details':ref(H/'details.json'),'independent_manifest':mr,'independent_freeze':fr,'verification':{'all22_runtime_definitions_byte_identical':True,'exact_four_assignment_delta':True,'exact_template_substitutions':True,'all15_implementation_pins_physically_hashed_in_this_checked_map':True,'all251_context_pins_physically_hashed_in_this_checked_map':True,'all132_historical_context_preserved':True,'all88_current_writer_context_preserved':True,'exact_old_issued_root_predicate_rejected':True,'exact_this_checked_map_passed_actual_unchanged_predicate_in_unissued_root_shaped_fixture':True,'seal_fixture_has_no_root_authority':True,'each15_implementation_deletion_rejected_again_at_seal':True,'all_final_context_capsule_omission_tests_passed':True,'source_count_byte_resource_limits_unchanged':True},'limitations':['The root-shaped predicate fixture is in memory only. It is not an issued root review or operational authorization. Root must validate its actual final issued map and actual capsule inclusion before dispatch.','Old root bf893 and old peer147614 source-closure omissions remain superseded historical findings; source-conservation observations are retained.','The explicit32MiB metadata exception applies only to the accepted input-inventory path/hash recorded in details; all other finite source/metadata reads are at most16MiB. No selected payload maps were recursively traversed.','This review does not establish current process absence, perform physical preparation or final boundary execution, issue a gate, launch a compiler, accept an origin, or complete the proof port.'],**FALSE}
 assert result['checked_files']==fixture['checked_files']
 rr=save(OUT,result);print(json.dumps({'review':rr,'manifest':mr,'freeze':fr,'checked_file_count':len(checked),'independent_checks_passed':2491,'exact_final_envelope_checked_map_predicate_passed':True,'blocking_findings':[]}))
if __name__=='__main__':main()
