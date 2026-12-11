"""Root-only promotion validation; emits a recipe and never edits canonical source."""
import hashlib,json,math,os,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'pool-copy0-v6-proof-promotion-source-v1';Q=E/'pool-copy0-v6-qed-factor-source-v1'
OLD='51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d';NEW='809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617'
ROOT={'path':str(C/'pool-copy0-v6-qed-factor-root-actual-review-v1.json'),'sha256':'5054e57b7d5f890694327a2a89c922dbcf8df4189f5d3f6123c666e93a852b2c'}
SOURCE_REVIEW={'path':str(C/'pool-copy0-v6-qed-factor-independent-source-review-v1.json'),'sha256':'72444137afe0918a8494a447b86617465fb61d616fc31ab9c644581241a2e006'}
PLAN={'path':str(C/'persistent-string-promotion-linux-dependencies-v7.json'),'sha256':'1931ac4152624fb3b60c6081b2a22a96550c516c8f1d1031bfce7ff2fb4588bd'}
PINS={'path':str(C/'persistent-string-promotion-linux-source-pins-v7.json'),'sha256':'fef512b242b9237cd8b8f9dc079d0df294677ba1ac0a4a63c19b55190d24ea1c'}
CHECKED={}
def need(value,message):
 if not value:raise ValueError(message)
def ref(p,h):return {'path':str(p),'sha256':h}
def identity(s):return tuple(getattr(s,'st_'+k) for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'))
def raw(p,h):
 p=Path(p);need(type(h) is str and len(h)==64 and all(c in '0123456789abcdef' for c in h),'concrete hash');need(p.is_relative_to(R) and p.is_absolute() and p.resolve(strict=True)==p,'canonical repository path')
 before=p.lstat();need(stat.S_ISREG(before.st_mode) and before.st_nlink==1 and before.st_size<=16*1024**2,'bounded regular source/metadata')
 with p.open('rb') as f:
  need(identity(os.fstat(f.fileno()))==identity(before),'opened stable metadata identity');b=f.read();need(identity(os.fstat(f.fileno()))==identity(before),'stable opened metadata')
 need(identity(p.lstat())==identity(before) and hashlib.sha256(b).hexdigest()==h,'stable matching metadata bytes');CHECKED[str(p)]=h;return b

def doc(r):
 need(type(r) is dict and set(r)=={'path','sha256'},'exact descriptor')
 def pairs(rows):
  out={}
  for key,value in rows:need(key not in out,'duplicate JSON key');out[key]=value
  return out
 def constant(value):raise ValueError('nonfinite JSON '+value)
 def finite_float(value):
  x=float(value);need(math.isfinite(x),'nonfinite JSON number');return x
 return json.loads(raw(r['path'],r['sha256']),object_pairs_hook=pairs,parse_constant=constant,parse_float=finite_float)

def validate_actual(root,peer):
 need(root['schema']=='pool_copy0_v6_qed_factor_root_actual_review_v1' and root['issuer']=='root','root actual issuer/schema')
 need(peer['schema']=='pool_copy0_v6_qed_factor_independent_actual_review_v1' and peer['diagnostic_review_passed'] is True and peer['blocking_findings']==[],'independent actual passed')
 for item in (root,peer):
  need(type(item['actual_tool_session']) is int and item['actual_tool_session']==46293,'exact actual session46293')
  for field in ('actual_terminal_exit_code','compiler_exit_code'):need(type(item[field]) is int and item[field]==0,'primitive actual exit0')
  for field in ('proof_acceptance','full_port_complete','usable_as_origin','whole694_endpoint_accepted','recursive_kernel_audit_performed','current_absence_observed'):need(item[field] is False,'no proof/origin/full authority')
 for field in ('all588_inputs_unchanged','both_original_exports_report_closed_under_global_context','both_qed_checks_reported_completed','canonical_and_prior_failed_sources_unchanged','compiled_object_produced','full_actual_start_polls_terminal_verified','source_promotion_may_follow_independent_actual_review'):need(root[field] is True,'accepted root actual '+field)
 need(peer['root_actual_review']==ROOT and peer['source_review']==SOURCE_REVIEW,'peer exact root/source joins')
 need(peer['receipt']==root['receipt'] and peer['collection']==root['collection'],'peer exact receipt/terminal joins')
 need(peer['candidate']==ref(Q/'AguaLArenaPoolCopy0.v',NEW),'peer exact candidate')
 for r in (ROOT,SOURCE_REVIEW,root['receipt'],root['collection'],ref(Q/'AguaLArenaPoolCopy0.v',NEW)):
  need(peer['checked_files'].get(r['path'])==r['sha256'],'peer checked map binding')
 need(root['checked_files'].get(str(Q/'AguaLArenaPoolCopy0.v'))==NEW,'root actual candidate binding')

def main():
 need(sys.flags.isolated and sys.dont_write_bytecode and sys.flags.optimize==0,'isolated unoptimized -I -B')
 need(len(sys.argv)==2 and sys.argv[1]=='b4823568dc038677f0fb303ced9558955bcb86c1ce8b798e6684093f24d6a114','exact accepted independent actual SHA argument')
 peer_ref=ref(C/'pool-copy0-v6-qed-factor-independent-actual-review-v1.json',sys.argv[1]);root=doc(ROOT);peer=doc(peer_ref);validate_actual(root,peer)
 pending=doc(ref(H/'promotion-plan.pending.json','60f47bbe760748506a51eb95a8dc092461e01fce807ff2a29c7655da0ac486e4'));preservation_ref=pending['required_generation6_preservation'];preservation=doc(preservation_ref)
 need(preservation['schema']=='persistent_string_promotion_later_failure_preservation_v7' and preservation['issuer']=='root' and preservation['failed_session']==70628 and preservation['preserved_by_sessions']==[20696],'whole failed V6 preservation binding')
 need(preservation['whole_generation_preserved'] is True and preservation['originals_unchanged'] is True and all(preservation[k] is False for k in ('proof_acceptance','full_port_complete','usable_as_origin')),'preservation only')
 source_review=doc(SOURCE_REVIEW);need(source_review['source_review_passed'] is True and source_review['blocking_findings']==[],'independent source passed')
 before=raw(Q/'before.v',OLD);candidate=raw(Q/'AguaLArenaPoolCopy0.v',NEW);canonical=R/'rocq/AguaLArenaPoolCopy0.v';need(raw(canonical,OLD)==before,'canonicalold exactly retained before')
 a=before.index(b'Proof.');b=before.index(b'Qed.',a)+4;c=candidate.index(b'Qed.',a)+4;need(before[:a]==candidate[:a] and before[b:]==candidate[c:],'only first proof body changes')
 plan=doc(PLAN);pins=doc(PINS);need(len(plan['modules'])==len(pins)==694 and plan['module_count']==694 and pins['AguaLArenaPoolCopy0']==NEW,'V7 target694 and candidate')
 for name,row in plan['modules'].items():need(row['sha256']==pins[name],'V7 plan/pin agreement')
 receipt=doc(root['receipt']);need(type(receipt['exit_code']) is int and receipt['exit_code']==0 and receipt['status']=='command_passed_not_proof_accepted','actual diagnostic receipt success')
 need(receipt['inputs'].get('/workspace/.proof-native/pool-copy0-v6-qed-factor-diagnostic-v1/AguaLArenaPoolCopy0.v')==NEW,'actual compiled exact candidate')
 out={'schema':'pool_copy0_v6_canonical_promotion_ready_recipe_v1','issuer':'root','root_actual_review':ROOT,'independent_actual_review':peer_ref,'independent_source_review':SOURCE_REVIEW,'root_generation6_preservation':preservation_ref,'canonical_path':str(canonical),'expected_before_sha256':OLD,'candidate':ref(Q/'AguaLArenaPoolCopy0.v',NEW),'retained_before_source':ref(Q/'before.v',OLD),'v7_plan':PLAN,'v7_pins':PINS,'checked_files':CHECKED,'shared_proof_lock':'/workspace/.proof-linux/proof.lock','root_action':'Under the shared lock, recheck canonical5167 and candidate809b; atomically replace only canonical PoolCopy0 with exact809b; retain before.v; verify new canonical hash and issue the separate root promotion record.','proposed_root_promotion_record':str(C/'pool-copy0-v6-qed-factor-canonical-source-promotion-v1.json'),'canonical_modified_by_this_helper':False,'all694_current_source_bytes_rehashed':False,'failed_generation_modified':False,'diagnostic_objects_reusable':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
 p=H/'promotion-ready.json';b=(json.dumps(out,sort_keys=True,indent=2)+'\n').encode()
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 print(json.dumps({'promotion_recipe':ref(p,hashlib.sha256(b).hexdigest()),'canonical_modified':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
if __name__=='__main__':main()
