"""Additive source-only scan and final immutable-candidate evidence binding."""
import datetime,hashlib,json,re
from pathlib import Path
ROOT=Path(__file__).resolve().parents[4];C=ROOT/'verification/cloud';HERE=Path(__file__).parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
freeze=json.loads((HERE/'freeze.json').read_text());data=json.loads((C/'remaining100-contract-v1.json').read_text())
for path,digest in freeze['pins'].items():assert sha(ROOT/path)==digest
pattern=re.compile(r'\b(new_axiom|mk_thm|mk_fthm|Obj\.(?:magic|obj)|Marshal\.(?:from_channel|from_bytes|from_string)|Dynlink|Toploop|external)\b')
findings=[];sources={}
for row in data['sources']:
 p=Path(row['source']);assert sha(p)==row['source_sha256'];sources[str(p)]=row['source_sha256']
 for i,line in enumerate(p.read_text().splitlines(),1):
  if pattern.search(line):findings.append({'source':str(p),'line':i,'text':line})
for name in ('remaining100_prestate.ml','remaining100_exports.ml','remaining100_ledger.ml'):
 p=C/name;sources[str(p)]=sha(p)
 for i,line in enumerate(p.read_text().splitlines(),1):
  if pattern.search(line):findings.append({'source':str(p),'line':i,'text':line})
scan={'scope':'Raw-text scan of all100 exact mathematical sources and3 audit controls for named unsafe/admission primitives; supplementary source evidence, not a complete semantic admission-bypass proof.',
 'pattern':pattern.pattern,'inputs':sources,'findings':findings,'proof_execution':False,'proof_acceptance':False,'full_port_complete':False}
with (HERE/'source-admission-name-scan.json').open('x')as f:json.dump(scan,f,indent=2,sort_keys=True);f.write('\n')
assert not findings
controls=['freeze.json','interpreter-chain.json','observe-interpreters.py','isolated-tests.json','isolated-tests.log','test-isolated.py','source-admission-name-scan.json','scan-source-and-bind.py','prepare-data.py','prepare-data-failed-path.py','prepare-plan.py','freeze-candidate.py','draft-plan-01.json','rejected-terminal-order-draft/hol_remaining100_snapshot_v1.py','rejected-terminal-order-draft/reproduce.py','rejected-terminal-order-draft/diagnostic.json']
record={'schema':'hol_remaining100_source_implementation_delivery_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'status':'frozen_source_implementation_and_isolated_checks_pending_independent_review',
 'source_pins':freeze['pins'],'evidence_pins':{str((HERE/n).relative_to(ROOT)):sha(HERE/n)for n in controls},
 'tests':46,'failures':0,'errors':0,'exact_sources':100,'exact_exports':516,'concrete_commands':106,'prospective_math_prefix_if_all_future_checks_pass':342,
 'actual_remaining100_result_sha256':None,'actual_remaining100_ledger_sha256':None,'ready':False,'authorized':False,'accepted':False,'full_port_complete':False,
 'producer_proof_kernel_native_or_lock_job_executed':False,'whole_selected_prefix_scanned':False,
 'allowed_binary_observation':'Only the six selected identity/shebang files; Camlp5r selects the pinned prefix/bin/ocamlrun, other five canonical targets are native ELF64. OS loaders/libraries not read or attested.',
 'unchanged_old_static32':{'producer_sha256':sha(C/'rebuild_hol_static32.py'),'completed_auditor_v3_sha256':sha(C/'review_hol_static32_v3.py')},
 'required_review':'Independent exact100-source/516-binding/ML controls, absence of unsafe theorem construction/admission bypass, complete producer/auditor provenance/environment/resource/state scope, terminal prebyte/identity/inventory guards and isolated counterexamples.'}
assert record['unchanged_old_static32']=={'producer_sha256':'14a6cdb9e1c90d07eb51cb0bcb5389f8152d3ac2b803772d0cf155b8ae290445','completed_auditor_v3_sha256':'8633f0f5f81c4aa229cc16d5a0177e35a7233c69a89a2a272f2058009697cc8f'}
with (HERE/'delivery.json').open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'delivery_sha256':sha(HERE/'delivery.json'),'test_report_sha256':sha(HERE/'isolated-tests.json'),'scan_sha256':sha(HERE/'source-admission-name-scan.json'),'snapshot_sha256':freeze['pins']['verification/cloud/hol_remaining100_snapshot_v1.py']}))
