"""Read-only exact source/import-order review; no Rocq compiler or kernel is run."""
from pathlib import Path
import argparse,hashlib,json,re
R=Path(__file__).resolve().parents[3];P=R/'port';L=P/'verification/logs'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def load(p):return json.loads(Path(p).read_text())
def pin(p):return dict(path=str(p),sha256=sha(p))
ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);a=ap.parse_args();out=Path(a.output);assert not out.exists()
V2=L/'rocq-parallel-post-commit-eight-source-plan-v2.json';V3=L/'rocq-parallel-post-commit-eight-source-plan-v3.json';V4=L/'rocq-parallel-post-commit-eight-source-plan-v4.json';E=L/'rocq-parallel-post-commit-import-granularity-experiment.json'
assert sha(V4)=='150db75a6274d3be2c4c115eed06c92c0ce570a68eef58e2de322159878fb1ca'
assert sha(E)=='23b97271bcb00eff1888d131c13d5fe9e81ed091f7ccccc6a29839375299d96a'
v2=load(V2);v3=load(V3);v4=load(V4);e=load(E)
assert sha(V3)==e['prior_plan_sha256']=='b59a6d882fef9e9e8aae55e1d1040d78b1815656857108e049ab67596b9a01fd'
assert sha(V2)=='7d4ec214f2197cd56b364880f00ab7e2e3f6bca39c1336f9e8573a309f8e661d'
assert v2['new_modules']==v3['new_modules']==v4['new_modules']and len(v4['sources'])==8
assert set(e['edits'])=={'SourceParallelPostCommitFoundation','SourceParallelPostCommitProgramFoundation'}
pattern=re.compile(r'^From ConLeche Require Import ([A-Za-z0-9_\s]+)\.$',re.M)
rows=[];total_removed_prints=0
for name,old in v3['sources'].items():
 new=v4['sources'][name];source=P/new['path'];oldtext=old['source'];newtext=new['source'];assert source.read_text()==newtext and sha(source)==new['sha256']
 assert hashlib.sha256(oldtext.encode()).hexdigest()==old['sha256']
 repaired=v2['sources'][name]['source'];prints=re.findall(r'^Print Assumptions[^\n]*\n',repaired,re.M);total_removed_prints+=len(prints)
 assert re.sub(r'^Print Assumptions[^\n]*\n','',repaired,flags=re.M)==oldtext
 old_commands=list(pattern.finditer(oldtext));new_commands=list(pattern.finditer(newtext));old_modules=[w for m in old_commands for w in m.group(1).split()];new_modules=[w for m in new_commands for w in m.group(1).split()]
 assert old_modules==new_modules
 if name in e['edits']:
  edit=e['edits'][name];assert len(old_commands)==1
  m=old_commands[0];modules=m.group(1).split();assert modules==edit['exact_same_import_order']and len(modules)==(25 if name=='SourceParallelPostCommitFoundation'else 26)
  assert all(len(x.group(1).split())==1 for x in new_commands)and len(new_commands)==len(modules)
  replacement='\n'.join('From ConLeche Require Import '+u+'.'for u in modules)
  assert oldtext[:m.start()]+replacement+oldtext[m.end():]==newtext
  assert edit['old_source']==oldtext and edit['new_source']==newtext and edit['old_sha256']==old['sha256']and edit['new_sha256']==new['sha256']
  assert edit['remaining_declarations_and_proofs_byte_identical']
  assert not re.search(r'\b(?:Definition|Theorem|Lemma|Context|Hypothesis|Variable|Axiom|Parameter|Proof|Qed|Set|Unset|Import|Export)\b',replacement.replace('Require Import','RequireImport'))
 else:assert oldtext==newtext
 assert 'Print Assumptions'not in newtext and 'CounterProgram'not in newtext and 'CounterEquivalence'not in newtext
 rows.append(dict(module=name,current_source=pin(source),v3_source_sha256=old['sha256'],ordered_required_modules=old_modules,changed_import_command_count=1 if name in e['edits']else 0,split_into_commands=len(new_commands)if name in e['edits']else None,all_other_source_bytes_identical=True))
assert total_removed_prints==9
pres=L/'rocq-parallel-post-commit-attempt04-artifact-preservation.json';assert sha(pres)==e['attempt04_artifacts_sha256']=='928d79dc3806503d71a221f6c55f236de3286c5e7beac8f4d7c69a6d39f4efc2'
receipt=L/'rocq-parallel-post-commit-firstcheck-attempt05.json';c=load(receipt);log=L/'rocq-parallel-post-commit-firstcheck-attempt05.log';assert sha(log)==c['log_sha256']=='652953a3f48768d54178719898ce91efb3120ca0e66513d7dab2b532898faca0'
assert c['plan_sha256']==sha(V4)and c['helper_exit_code']==0 and c['helper_exited_and_reaped']and c['independent_kernel_audit_required']and not c['full_port_complete']
assert c['unchanged_compiler_rss_limit_kib']==12582912 and c['unchanged_compiler_free_percentage_floor']==20 and c['prelaunch_free_floor_kib']is None
strict=P/'verification/compile_rocq_native_increment_strict.py';assert sha(strict)==c['builder_sha256']=='5d5f4fc2fa0cb9830101d0e866c76fe90a46bf6a2cc88de13fc1774aae88d5cb'
prior=P/v4['prior_checkpoint'];cp=load(prior);assert sha(prior)==v4['prior_checkpoint_sha256']==v3['prior_checkpoint_sha256']and cp['module_count']==4410 and cp['assumption_categories']=='all four empty'and cp['final_recursive_audit_required']
assert e['all_limits_and_full_independent_audit_requirement_unchanged']and not e['full_port_complete']
result=dict(status='eight_source_same_order_import_split_review_passed_no_compiler_or_kernel',reviewer_sha256=sha(__file__),inputs=[pin(p)for p in [V2,V3,V4,E,pres,receipt,log,strict,prior]],sources=rows,sources_reviewed=8,sources_changed_by_import_split=2,other_six_sources_byte_identical_to_v3=True,ordered_import_counts=[25,26],imported_modules_and_order_and_ConLeche_prefix_unchanged=True,source_command_changes_only_grouping=True,no_interleaved_declaration_or_option_or_proof_command=True,declarations_statements_premises_proof_bodies_and_local_options_byte_identical=True,prior_print_removal_still_exact_nine_commands=True,speculative_counter_interface_references_absent=True,source_safety_assessment='The only new source difference fromv3 is command grouping of the same qualified Require Import list in the same order, contiguously before any declaration. It does not add/remove/reorder dependencies, change namespaces, insert options or alter theorem statements, hypotheses or proof scripts. This is a source-level semantic-preservation assessment; independent kernel audit of actual outputs remains mandatory.',recorded_firstchecks=dict(receipt_sha256=sha(receipt),helper_exit_code=0,helper_reaped=True,status=c['status'],compiler_limits_unchanged=True,not_an_independent_kernel_check=True),memory_claim='Attempt05 completed under unchanged guards. This source review does not attribute an isolated peak reduction to Print removal or prove a repeatable memory bound; combined-import attempt04 failure remains preserved.',remaining_acceptance_gate='Controlled source/object identities and independent coqchk -o of all8 new targets, all four assumption categories empty, exact4410 prior reuse; final fully recursive audit still required.',no_compiler_audit_initializer_fifo_or_parent_action=True,full_port_complete=False)
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(dict(output=str(out),sha256=sha(out),status=result['status']),indent=2))
