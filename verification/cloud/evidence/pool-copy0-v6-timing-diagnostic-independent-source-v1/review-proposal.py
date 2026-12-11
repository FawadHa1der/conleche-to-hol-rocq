#!/usr/bin/env python3
"""Source/metadata only; selected CLI uses in-memory runner and signal stubs."""
import argparse,ast,contextlib,copy,hashlib,io,json,math,pathlib,types
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'pool-copy0-v6-timing-diagnostic-source-v1';O=E/'pool-copy0-v6-timing-diagnostic-independent-source-v1'
checked={};checks=[]
def check(v,label):
 if not v:raise AssertionError(label)
 checks.append(label)
def raw(p,h=None):
 p=Path(p);check(p.is_relative_to(C)and p.resolve(strict=True)==p and p.is_file()and p.stat().st_size<=16*1024**2,'bounded C source metadata '+str(p));b=p.read_bytes();d=hashlib.sha256(b).hexdigest()
 if h is not None:check(d==h,'exact source hash '+str(p))
 checked[str(p)]=d;return b
def obj(p,h=None):return json.loads(raw(p,h))
p=obj(H/'proposal.json','1191f27466947debd1578708c52cb552b17d1f63ce867440b617acaa26ae29ff');m=obj(H/'manifest.json','601409a69af961d64931827cb20dffdc10fbaddc9be1b670abe61f89c8ac3dd8')
for d in m['files']:check(len(raw(d['path'],d['sha256']))==d['bytes'],'proposal manifest byte size')
creation=obj(H/'source-creation-tool-collection.json');check(creation['compiler_or_runner_executed']is False,'source creation did not invoke runtime')
plan=obj(C/'persistent-string-promotion-linux-dependencies-v6.json','6af111ba39961a98a347bcfaa86c7795d48ab4f3cbacdf95f9dd3e2e73d1b1f9')
pins=obj(C/'persistent-string-promotion-linux-source-pins-v6.json','91599ccf9b8d00652b937ea8dbd6ff0812f7c57da22f9dda2b896d40922518d6')
failed=obj(E/'persistent-string-promotion-generation6-failure-independent-v1/retained/failed-build/evidence/20261211T032913-6120320c20b44887bc618da1bdda1340/receipt.json','7514f8eea667cc6a709c51f2daae7c619f49ee48e823fe11e16a7d7400a121f4')
marker_map=obj(E/'persistent-string-promotion-generation6-failure-independent-v1/marker-copy-metadata.json','a6363050af045baa728985275c86baab775208def087937d033a4c9deff03084')
target='AguaLArenaPoolCopy0';deps=set();todo=list(plan['modules'][target]['imports'])
while todo:
 n=todo.pop()
 if n not in deps:deps.add(n);todo.extend(plan['modules'][n]['imports'])
expected_objects=[n+'.vo'for n in plan['order']if n in deps]
check(len(deps)==586 and target not in deps,'exact586 transitive dependencies excludes target')
policy=p['future_copy_policy'];check(policy['transitive_object_names']==expected_objects and len(set(expected_objects))==586,'proposal exact586 topological object names')
check(policy['direct_imports']==plan['modules'][target]['imports'],'five exact direct imports')
check(all(n in marker_map['markers']for n in deps),'all586 dependencies have recorded successful markers')
check(all(marker_map['markers'][n]['record']['source_sha256']==pins[n]for n in deps),'recorded dependency marker sources match V6 plan')
check(p['canonical_source']['sha256']==p['known_completed_failure']['source']['sha256']==pins[target]==failed['inputs'][str(Path(p['original_failed_generation'])/(target+'.v'))],'unchanged repaired source5167 metadata joins')
check(p['same_policy_as_actual_failure']==failed['policy'],'exact same failed-run resource policy')
check(p['compiler_argv']==failed['command'][:2]+['-time']+failed['command'][2:] and p['only_compiler_argv_delta']==['-time'],'only compiler flag delta is -time')
check(p['exact_executable_expected']==failed['executable'],'exact compiler hash declared from actual failure')
for k in ('execution_authorization','proof_acceptance','full_port_complete','actual_copy_created','compiler_or_runner_executed','current_process_scan_performed','ready','resource_limits_changed'):check(p[k]is False,'inert source proposal '+k)
prereqs=p['preservation_required_before_any_actual_copy_or_diagnostic'];check(set(prereqs)=={'independent_preservation_review','readback_result','root_preservation_disposition','whole_failed_generation_manifest'}and all(v is None for v in prereqs.values()),'four explicit unresolved preservation prerequisite descriptors')
check(policy['all_copy_input_sha256_values_from_accepted_preservation_manifest']is None and policy['copy_manifest_sha256']is None,'future copied input pins intentionally unfilled')
for k in ('copy_from_authenticated_preserved_generation_only','fresh_exclusive_directory_required','source_bytes_unchanged','whole_original_generation_preserved_first','copy_pool_source_and_all586_transitive_vo_dependencies'):check(policy[k]is True,'explicit copy obligation '+k)
check(policy['diagnostic_context_or_outputs_reusable_for_proof_credit']is False and policy['original_or_canonical_file_modifications_permitted']is False,'no mutation or origin credit')
check(set(policy['omit_target_outputs_from_new_copy'])=={target+x for x in ('.vo','.vos','.vok','.glob')}|{'.'+target+'.aux'},'target outputs absent from initial copy')
cwd=Path(p['diagnostic_copy_cwd']);check(cwd.name=='pool-copy0-v6-timing-diagnostic-v1'and not cwd.is_relative_to(Path(p['original_failed_generation'])),'diagnostic destination distinct from failed generation')
argv=p['runner_argv_after_preservation_and_verified_copy'];check(argv[:4]==['/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','-I','-B',str(C/'linux_job.py')],'exact isolated pinned runner invocation prefix')
sep=argv.index('--');check(argv[sep+1:]==p['compiler_argv']and argv.count('--')==1,'closed compiler remainder')
options=argv[4:sep];check(len(options)%2==0,'runner options are exact pairs');pairs=list(zip(options[::2],options[1::2]));scalar={k:v for k,v in pairs if k not in ('--input','--output')};inputs=[v for k,v in pairs if k=='--input'];outputs=[v for k,v in pairs if k=='--output']
check(len(scalar)==6 and scalar=={'--cwd':str(cwd),'--evidence':p['diagnostic_evidence_root'],'--timeout':'300','--rss-gib':'4','--reserve-gib':'7','--lock':'/workspace/.proof-linux/proof.lock'},'exact six scalar runner options and shared lock')
check(inputs==[str(cwd/(target+'.v')),policy['copy_manifest']]+[str(cwd/n)for n in expected_objects] and len(set(inputs))==588,'exact588 closed copied-context runner inputs')
check(outputs==[str(cwd/(target+'.vo'))]and not set(outputs)&set(inputs),'single absent targetVO output disjoint from all inputs')
inventory=obj(C/'linux-rocq-toolchain-inventory-v1.json','98a6fc5995b3dcac79bd55969e2103d82be30d00ada2d50484304bcce918159f')
check(inventory['sha256']['bin/coqc']==p['exact_executable_expected']['sha256'],'compiler hash agrees with frozen inventory metadata')
for d in p['toolchain_source_cli_support']['source_files']:
 rel=str(Path(d['path']).relative_to(inventory['prefix']));check(inventory['sha256'][rel]==d['sha256'],'declared installed CLI source is inventory-authenticated '+rel)
runner=raw(C/'linux_job.py',p['existing_runner']['sha256']).decode();nodes={n.name:n for n in ast.parse(runner).body if isinstance(n,ast.FunctionDef)}
main=nodes['main'];run=nodes['run'];run_text=ast.get_source_segment(runner,run)
check(run.args.defaults[-1].value==0.1,'existing supervisor default sampling interval0.1s')
check("fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)"in run_text and "if initial['effective_headroom_bytes'] < rss_cap + reserve:"in run_text,'existing shared exclusive lock and measured admission')
check("record['status'] = 'resource_stopped'"in run_text and 'stop_owned(proc, leader, existing_children, known)'in run_text,'existing timeout/RSS/headroom stop path retained')
check("'proof_acceptance': False"in run_text and "'full_port_complete': False"in run_text and 'command_passed_not_proof_accepted'in run_text,'existing runner never grants proof acceptance')
# Exercise only the exact CLI parser with a stub runner and stub signal handler.
calls=[];signals=[]
def fake_run(*args):calls.append(args);return Path('/owned-fictional-attempt'),{'status':'command_passed_not_proof_accepted','failure':None}
g={'argparse':argparse,'Path':Path,'json':json,'GIB':1024**3,'DEFAULT_LOCK':Path('/workspace/.proof-linux/proof.lock'),'signal':types.SimpleNamespace(SIGTERM=15,signal=lambda *x:signals.append(x)),'run':fake_run,'__doc__':'owned fictional parser test'}
exec(compile(ast.Module([main],type_ignores=[]),'<selected-linux-job-main>','exec'),g)
import sys
old_argv=sys.argv
try:
 sys.argv=['linux_job.py',*argv[4:]]
 with contextlib.redirect_stdout(io.StringIO()):rc=g['main']()
finally:sys.argv=old_argv
check(rc==0 and len(calls)==1 and len(signals)==1,'actual CLI parser reaches only stub runner once')
a=calls[0];check(a[0]==p['compiler_argv']and a[1]==cwd and a[2]==Path(p['diagnostic_evidence_root']),'CLI preserves exact compiler cwd/evidence')
check(a[3]==list(map(Path,inputs))and a[4]==list(map(Path,outputs)),'CLI preserves complete input/output vectors')
check(a[5:]==(300.0,4*1024**3,7*1024**3,Path('/workspace/.proof-linux/proof.lock')),'CLI converts exact300s4GiB7GiB and shared lock')
# Invalid numeric cases fail before any Path/OS/filesystem operation.
def forbidden(*args,**kw):raise AssertionError('unexpected runtime access')
invalid={'math':math,'GIB':1024**3,'DEFAULT_LOCK':Path('/workspace/.proof-linux/proof.lock'),'Path':forbidden}
exec(compile(ast.Module([run],type_ignores=[]),'<selected-linux-job-run-precondition>','exec'),invalid)
for command,timeout,rss,reserve in [([],300,4*1024**3,7*1024**3),(['fiction'],float('nan'),4*1024**3,7*1024**3),(['fiction'],0,4*1024**3,7*1024**3),(['fiction'],300,0,7*1024**3),(['fiction'],300,4*1024**3,1024**3)]:
 try:invalid['run'](command,'unused','unused',[],[],timeout,rss,reserve)
 except ValueError:check(True,'invalid runner precondition rejected before filesystem')
 else:raise AssertionError('invalid runner precondition accepted')
for f in sorted(O.glob('*tool-return.json')):raw(f)
raw(Path(__file__).resolve())
result={'schema':'pool_copy0_v6_timing_diagnostic_independent_proposal_checks_v1','checks_passed':len(checks),'checks':checks,'checked_files':checked,'proposal':{'path':str(H/'proposal.json'),'sha256':checked[str(H/'proposal.json')]},'proposal_review_passed':True,'blocking_findings':[],'remaining_runtime_obligations':['Require actual whole-generation archive/readback and independent/root preservation acceptance before any copy or compiler invocation.','Isolated copy helper must verify all587 source/object contents against accepted archive manifest and emit an exact copied-input manifest; existing linux_job only records observed hashes.','Root handoff must pin copy manifest/current587 copied hashes and exact compiler binary before the unchanged supervisor command.','Retain all diagnostic outputs, including incidental glob/aux files on failure. Do not treat diagnostic objects or success as proof/origin credit.','No isolated-copy helper has been reviewed in this proposal-only packet yet.'],
 'scope':'Bounded C source/metadata only; no native/payload/binary reads, process scan, proof tool invocation or actual copy. Exact CLI exercised with in-memory runner/signal stubs; invalid resource preconditions reject before filesystem access. Installed -time source hashes checked against frozen inventory metadata; installed source bytes were not re-read here.',
 'execution_authorization':False,'compiler_or_runner_executed':False,'actual_copy_created':False,'source_copy_helper_reviewed':False,'proof_acceptance':False,'full_port_complete':False,'usable_as_origin':False}
b=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode();(O/'proposal-checks.json').open('xb').write(b);print(json.dumps({'checks_passed':len(checks),'checked_file_count':len(checked),'results_sha256':hashlib.sha256(b).hexdigest(),'full_port_complete':False},sort_keys=True))
