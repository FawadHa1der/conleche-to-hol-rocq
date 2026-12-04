#!/usr/bin/env python3
"""Independent finite source/metadata recipe audit; never proof/runtime execution."""
import argparse
import ast
import copy
import datetime
import hashlib
import json
from pathlib import Path
import re
from types import SimpleNamespace

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
P = C / 'evidence/persistent-string-promotion-launch-source-v4'
E = C / 'evidence/persistent-string-promotion-launch-independent-v4'
GENERATED = Path('/workspace/.proof-native/linux-generated')
GENERATED_NAMES = {'AguaCheckerSourceData.v', 'AguaCheckerSourcePart040.v', 'AguaCheckerSourcePart041.v'}
checked = {}
def read(path, expected=None):
    path = Path(path)
    path = path if path.is_absolute() else R / path
    assert '..' not in path.parts
    assert (path.is_relative_to(R) and path.suffix in {'.v','.json','.jsonl','.py','.md','.diff','.patch','.txt','.log'}) or (path.parent == GENERATED and path.name in GENERATED_NAMES), str(path)
    data = path.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    assert expected is None or digest == expected, str(path)
    assert str(path) not in checked or checked[str(path)] == digest, str(path)
    checked[str(path)] = digest
    return data
def J(path, expected=None): return json.loads(read(path, expected))
def pure(path, names, namespace):
    tree = ast.parse(read(path)); selected=[]; found=set()
    for node in tree.body:
        got = {node.name} if isinstance(node, ast.FunctionDef) else {n.id for n in node.targets if isinstance(n, ast.Name)} if isinstance(node, ast.Assign) else set()
        if got & set(names):
            assert got <= set(names)
            selected.append(node); found |= got
    assert found == set(names)
    exec(compile(ast.Module(body=selected,type_ignores=[]), str(path)+'#pure-selected', 'exec'), namespace)
    return namespace
def fail(message): raise RuntimeError(message)
def anchor(digest):
    if not re.fullmatch('[0-9a-f]{64}',digest): fail('invalid SHA256')

cpath=C/'persistent-string-promotion-launch-candidate-v4.json'
c=J(cpath,'cf5d7d517447a7f2e63e0b3446723532b7d2fd57fff28f2ffdf34f1801f240e1')
m=J(P/'manifest.json','94d42abc61464dfb071cc2ca6638aaec0820ca8e61e6751978b35f3a71c59e38')
for path,digest in m['files'].items(): read(path,digest)
for path,digest in c['reviewed_controls_sha256'].items(): read(path,digest)
assert J(P/'reviewed-controls-before.json') == J(P/'reviewed-controls-after.json') == c['reviewed_controls_sha256']
old=J(C/'persistent-string-promotion-launch-candidate-v3.json','b1648a6a4f33918d39322c8709b8c41fcaae8f850d129d17dfbe3dc7a432b2a5')
assert all(c['reviewed_controls_sha256'].get(p)==h for p,h in old['reviewed_controls_sha256'].items())
plan=J(C/'persistent-string-promotion-linux-dependencies-v4.json','1bac165f379a12d67878c060f8731a9023489d5ec461cce73150391254044e60')
pins=J(C/'persistent-string-promotion-linux-source-pins-v4.json','5dd906301b54f5d271391e002d2471485c68bd9e7e9eec42193cdea551c7d187')
oldplan=J(C/'persistent-string-promotion-linux-dependencies-v3.json',old['plan_sha256'])
oldpins=J(C/'persistent-string-promotion-linux-source-pins-v3.json',old['source_pins_sha256'])
NAME='AguaLArenaTypedNamePersistentOps'
BEFORE='805e7aaf0b864bbbebafe7e19dac2c90dfbd36c84af9e524b2be1891e8f785a9'
AFTER='7c53986f3a8f471ec65aa63705cbcbf99858dfd045bfdc79306bc3c738f44349'
reverted=copy.deepcopy(plan); reverted['modules'][NAME]['sha256']=BEFORE
assert reverted == oldplan
reverted=dict(pins); reverted[NAME]=BEFORE
assert reverted == oldpins and pins[NAME] == AFTER
assert pins == {n:row['sha256'] for n,row in plan['modules'].items()}
assert c['plan_sha256']==checked[str(C/'persistent-string-promotion-linux-dependencies-v4.json')]
assert c['source_pins_sha256']==checked[str(C/'persistent-string-promotion-linux-source-pins-v4.json')]
repair=J(C/'name-persistent-append-proof-repair-root-v1.json','e20044671cd2777da64d5a5949f243adb52a672b57d082af0df5d6435cad829a')
presroot=J(C/'evidence/persistent-string-promotion-generation3-preservation-actual-v1/root-terminal-observation.json','8d0eff187ccea7bdee754e17af6342e5decf75cfc420fa6ac7cca24f8c331070')
assert repair['before_sha256']==BEFORE and repair['after_sha256']==AFTER
assert repair['preservation_root_sha256']==checked[str(C/'evidence/persistent-string-promotion-generation3-preservation-actual-v1/root-terminal-observation.json')]
assert repair['whole_failed_generation_preserved_before_repair'] and repair['all_nonproof_bytes_unchanged']
assert not repair['actual_elaboration_or_kernel_of_repair']
before=read(P/'proof-before.v',BEFORE).decode(); after=read(P/'proof-after.v',AFTER).decode()
assert after==read(R/'rocq/AguaLArenaTypedNamePersistentOps.v',AFTER).decode()
erase=lambda text: re.sub(r'\bProof\..*?\bQed\.', '<PROOF>', text, flags=re.S)
assert erase(before)==erase(after)
assert before.count('Proof.')==before.count('Qed.')==after.count('Proof.')==after.count('Qed.')==23

read(C/'rocq_extend.py','d68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa')
read(C/'rocq_dependencies.py','e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c')
ext=pure(C/'rocq_extend.py',{'validate_plan','select_reuse'},{'re':re})
dep=pure(C/'rocq_dependencies.py',{'uncomment','imports','PUSH','WRITER'},{'re':re})
ext['validate_plan'](plan)
mods=plan['modules']; order=plan['order']; at={n:i for i,n in enumerate(order)}
assert len(mods)==len(order)==len(at)==694 and set(mods)==set(order)
assert sum(len(row['imports']) for row in mods.values())==6675
assert all(d in mods and at[d]<at[n] for n,row in mods.items() for d in row['imports'])
seen=set(); reconstructed=[]
def visit(name):
    if name in seen:return
    for dependency in mods[name]['imports']: visit(dependency)
    seen.add(name); reconstructed.append(name)
for target in plan['targets']:visit(target)
assert reconstructed==order and seen==set(mods)
assert c['targets']==old['targets']==plan['targets']
source_before=J(P/'current-source-hashes-before.json')
assert source_before==J(P/'current-source-hashes-after.json')
source_paths={}; generated=[]
class TextSource:
    def __init__(self,text):self.text=text
    def read_text(self):return self.text
for name,row in mods.items():
    path=Path(row['path']);path=path if path.is_absolute() else R/path
    data=read(path,row['sha256'])
    assert dep['imports'](TextSource(data.decode()))==row['imports'],name
    source_paths[str(path)]=row['sha256']
    if not path.is_relative_to(R): generated.append(str(path))
assert source_paths==source_before and len(generated)==3

deriv=J(c['reuse_derivation']['path'],c['reuse_derivation']['sha256'])
oldderiv=J(old['reuse_derivation']['path'],old['reuse_derivation']['sha256'])
origin=J(deriv['reviewed_origin_metadata'],deriv['reviewed_origin_metadata_sha256'])
assert deriv['reviewed_origin_metadata_sha256']==c['original_partial583_independent_review_sha256']=='83513e12f0a1c6be369c5250eb8d4f07266a078b26bca1af81a158d1b24ed332'
chains=origin['all_source_object_copy_compilation_chains']; assert len(chains)==583
inv=J(C/'evidence/name-physical-reflag-launch-source-v2/verified-origin-source-object-hashes.json')
assert inv==J(C/'evidence/name-physical-reflag-launch-source-v1/verified-origin-source-object-hashes.json') and len(inv)==1154
ORIGIN='/workspace/.proof-native/linux-push-writer-partial583-v1'
rows={}
for name,row in chains.items():
    if name not in mods:continue
    rows[name]={'source_sha256':row['source_sha256'],'object_sha256':row['object_sha256'],'imports':oldplan['modules'][name]['imports']}
    for suffix,key in [('.v','source_sha256'),('.vo','object_sha256')]:assert inv[ORIGIN+'/'+name+suffix]==row[key]
assert rows==deriv['origin_candidate_metadata']==oldderiv['origin_candidate_metadata']
reuse=set()
for name in order:
    row=rows.get(name)
    if row and row['source_sha256']==pins[name] and set(row['imports'])==set(mods[name]['imports']) and set(row['imports'])<=reuse:reuse.add(name)
assert reuse==ext['select_reuse'](rows,plan)
fresh=[n for n in order if n not in reuse]
assert len(reuse)==577 and len(fresh)==117 and len(set(chains)-set(mods))==6
assert sorted(reuse)==c['source_topology_reuse_candidates']==old['source_topology_reuse_candidates']
assert fresh==c['fresh_compile_in_order']==old['fresh_compile_in_order']==deriv['fresh_compile_in_order']
assert NAME in fresh

driver=C/'rocq_extend_partial_v3.py'
read(driver,'0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417')
policy=pure(driver,{'EXCEPTION','LINUX_PENDING_SOURCE_PINS','PROFILE','runner_policy','compile_policy','resource_contract'},
    {'linux_job':SimpleNamespace(GIB=2**30),'partial':SimpleNamespace(anchor=anchor),
     'ext':SimpleNamespace(fresh=SimpleNamespace(PUSH=dep['PUSH'],WRITER=dep['WRITER']))})
contract=policy['resource_contract']()
assert contract==c['resource_contract']==old['resource_contract']
schedule={n:{'source_sha256':pins[n],'policy':policy['compile_policy'](n,pins[n])} for n in fresh}
assert schedule==J(c['fresh_compile_policy']['per_source_schedule'],c['fresh_compile_policy']['per_source_schedule_sha256'])
baseline=policy['runner_policy'](300,4*2**30)
exceptions={n:row for n,row in schedule.items() if row['policy']!=baseline}
assert exceptions==c['fresh_compile_policy']['exceptions']==old['fresh_compile_policy']['exceptions'] and len(exceptions)==3
assert len(schedule)-len(exceptions)==c['fresh_compile_policy']['baseline_modules']==114
assert c['fresh_compile_policy']['baseline']==baseline
assert c['kernel_policy']==policy['runner_policy'](3600,4*2**30)==old['kernel_policy']
assert all(row['policy']==policy['runner_policy'](45,2**30) for row in exceptions.values())
argv=c['command_argv'];oldargv=old['command_argv']
assert len(argv)==len(oldargv)==26 and argv[:2]==oldargv[:2]
assert [argv[i] for i in range(2,len(argv),2) if argv[i+1]!=oldargv[i+1]]==['--plan','--source-pins','--build']
assert all(argv[i]==oldargv[i] for i in range(2,len(argv),2))
request={'source_root':[]}; numeric={'compile_seconds','compile_rss_gib','audit_seconds','audit_rss_gib','reserve_gib'}
for i in range(2,len(argv),2):
    key=argv[i][2:].replace('-','_');value=argv[i+1]
    if key=='source_root':request[key].append(value)
    else:assert key not in request;request[key]=float(value) if key in numeric else value
request['resource_contract']=contract
assert request==c['outer_request_expected']
assert all(type(request[key])is float and request[key]==policy['PROFILE'][key] for key in numeric)
assert request['partial_result']==ORIGIN+'/partial-result.json'
assert request['partial_result_sha256']==c['partial_certificate_sha256']==old['partial_certificate_sha256']=='66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3'
raw_request=(json.dumps(request,sort_keys=True,indent=2)+'\n').encode()
assert raw_request==read(c['outer_request_expected_file'],'aa31fc63e6d7b879aea906f9ac97ee568842be267476eded5e54bf7f5d260405')
assert hashlib.sha256(raw_request).hexdigest()==c['outer_request_expected_sha256']
# Extract only producer argparse statements, stopping before parse_args and setup.
tree=ast.parse(read(driver)); main=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='main'); parser_nodes=[]
for node in main.body:
    if isinstance(node,ast.Assign) and any(isinstance(n,ast.Name) and n.id=='args' for n in node.targets):break
    parser_nodes.append(node)
ns={'argparse':argparse,'Path':Path,'__doc__':ast.get_docstring(tree)}
exec(compile(ast.Module(body=parser_nodes,type_ignores=[]),'pinned-parser-only','exec'),ns)
args=vars(ns['parser'].parse_args(argv[2:]))
parsed={k:str(v) if isinstance(v,Path) else [str(x) for x in v] if isinstance(v,list) else v for k,v in args.items()};parsed['resource_contract']=contract
assert parsed==request
read(C/'review_rocq_extension_v3.py','35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281')
review=pure(C/'review_rocq_extension_v3.py',{'NUMERIC','PATHS','BASE_KEYS','FULL_KEYS','PARTIAL_KEYS','path_arg','parse_launch_argv'},
    {'Path':Path,'ROOT':R,'CLOUD':C,'fail':fail,'partial':SimpleNamespace(resource_contract=policy['resource_contract'])})
assert review['parse_launch_argv'](argv,True)==request
recipe=J(c['concrete_launch_recipe']['path'],c['concrete_launch_recipe']['sha256'])
assert recipe['producer_argv']==argv and recipe['cwd']==c['cwd']==str(R)
assert recipe['environment']==c['launcher_environment']==old['launcher_environment']
assert recipe['python_historical_identity']==c['python']==old['python']
assert not recipe['python_identity_rechecked_now'] and recipe['root_must_check_python_at_launch']
assert recipe['fresh_build']==request['build']=='/workspace/.proof-native/linux-persistent-string-promotion-v4'
assert recipe['proposed_outer_log']=='/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v4.log'
for key in ['execution_authorization','ready','outer_launcher_created','serial_slot_assigned','fresh_paths_inspected_or_created']:
    assert recipe[key]is False
for key in ['execution_authorization','ready','actual_job_started','proof_lock_acquired','proof_tools_executed','proof_acceptance','full_port_complete','F8_F9_authorized']:
    assert c[key]is False

prior=J(c['prior_failure_context']['path'],c['prior_failure_context']['sha256'])
assert prior['root_preservation']['sha256']==repair['preservation_root_sha256']
assert presroot['session_id']==2664 and presroot['outer_exit_code']==0 and presroot['whole_generation_preservation_verified']
assert presroot['source_before_sha256']==BEFORE and not presroot['usable_as_origin']
prescollect=J(C/'evidence/persistent-string-promotion-generation3-preservation-actual-v1/outer-session-collection.json','d457a4917097f8348e66bd50d332aa2ee3255965b97fd09453bc7d8987a11f22')
assert prescollect['session_id']==2664 and prescollect['tool_result']['exit_code']==0
archive_metadata=J(presroot['manifest']['path'],presroot['manifest']['sha256'])
assert archive_metadata['archive']==presroot['archive']==prior['archive_reference_only_not_opened']
assert archive_metadata['successful_markers']==614 and archive_metadata['original_partial_reuse']==577 and archive_metadata['fresh_compiles']==37
assert not archive_metadata['kernel_executed'] and not archive_metadata['usable_as_origin']
terminal=J(prior['copied_terminal_manifest']['path'],prior['copied_terminal_manifest']['sha256'])
copied={row['source']:path for path,row in terminal['files'].items()}
for path,row in terminal['files'].items():assert len(read(path,row['sha256']))==row['bytes']
result=J(C/'evidence/persistent-string-promotion-failure-v3-terminal-metadata/generation/partial-extension-result.json','45ba90d911710defa0b8ade80f61721e1361e2b9a7d93c0e61e5e56465d6a791')
assert result['status']=='not_passed' and len(result['commands'])==40 and result['resource_contract']==contract
observed=[]; oldbuild='/workspace/.proof-native/linux-persistent-string-promotion-v3'
for index,row in enumerate(result['commands']):
    receipt=J(copied[row['receipt']],row['receipt_sha256'])
    assert receipt['cwd']==oldbuild and 'kernel' not in row['label']
    assert receipt['exit_code']==(1 if index==39 else 0)
    assert receipt['status']==('command_failed' if index==39 else 'command_passed_not_proof_accepted')
    if index<39:assert receipt['failure'] is None
    if index<2:
        assert row['label']==['coqdep_sort','coqdep_adjacency'][index]
        assert receipt['policy']==contract['dependency_policy'] and receipt['expected_outputs']==[]
    else:
        name=row['label'].removeprefix('compile_');assert row['label']=='compile_'+name and name in fresh
        assert receipt['command']==['/workspace/.proof-native/opam/conleche-linux/bin/coqc','-q','-R','.','ConLeche',name+'.v']
        assert receipt['inputs'][oldbuild+'/'+name+'.v']==oldpins[name]
        assert receipt['policy']==policy['compile_policy'](name,oldpins[name])
        assert receipt['expected_outputs']==[oldbuild+'/'+name+'.vo']
    observed.append({'label':row['label'],'copy':copied[row['receipt']],'sha256':row['receipt_sha256'],'exit_code':receipt['exit_code']})
assert result['commands'][-1]['label']=='compile_'+NAME
assert observed==prior['copied_receipts'] and prior['fresh_successes']==37
assert not prior['kernel_executed'] and not prior['current_artifact_verification_performed']

# Meaningful pure adversarial boundaries: malformed graph/launch and exact-source policies.
negative=[]
variants={}
q=copy.deepcopy(plan);q['order'].append(q['order'][0]);variants['duplicate_module']=q
q=copy.deepcopy(plan);q['order'].pop();variants['missing_module']=q
q=copy.deepcopy(plan);q['modules'][order[0]]['imports']=[order[-1]];variants['dependency_cycle']=q
q=copy.deepcopy(plan);q['targets']=[order[0]];variants['outside_target_closure']=q
q=copy.deepcopy(plan);q['proof_acceptance']=True;variants['premature_acceptance']=q
for label,q in variants.items():
    try:ext['validate_plan'](q)
    except RuntimeError:negative.append(label)
    else:raise AssertionError(label)
for label,invalid in [('duplicate_option',argv+['--build','/not-used']),('unknown_option',argv+['--unknown','x']),('missing_value',argv[:-1]),('wrong_interpreter',['unreviewed-python',*argv[1:]])]:
    try:review['parse_launch_argv'](invalid,True)
    except RuntimeError:negative.append(label)
    else:raise AssertionError(label)
for name in exceptions:
    assert policy['compile_policy'](name,'0'*64)==policy['runner_policy'](45,384*1024**2)

read(Path(__file__))
snapshot=dict(checked)
for path,digest in snapshot.items():read(path,digest)
assert snapshot==checked
E.mkdir(exist_ok=False)
report={'schema':'persistent_string_promotion694_v4_independent_source_audit_v1',
    'status':'passed_source_only_pending_root_runtime_preflight_and_outer_review',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'checked_file_count':len(checked),'source_review_pass':True,'blocking_findings':[],
    'current_source_modules_rehashed_and_import_parsed':694,'repository_source_modules':691,
    'explicit_generated_source_files':generated,'dependency_edges':6675,
    'exact_proof_only_changed_module':NAME,'before_source_sha256':BEFORE,'after_source_sha256':AFTER,
    'other693_sources_and_all_imports_order_paths_targets_unchanged':True,'proof_blocks':23,
    'historical_control_pins_preserved':len(old['reviewed_controls_sha256']),
    'original_partial_metadata_modules':583,'original_source_object_metadata_entries':1154,
    'derived_original_reuse':577,'derived_fresh_compiles':117,'fresh_baseline':114,'fresh_exact_source_exceptions':3,
    'resource_contract_unchanged':True,'producer_and_reviewer_parsers_match':True,
    'expected_request_sha256':c['outer_request_expected_sha256'],'plan_sha256':c['plan_sha256'],'pins_sha256':c['source_pins_sha256'],
    'source_candidate_sha256':checked[str(cpath)],'source_manifest_sha256':checked[str(P/'manifest.json')],
    'preservation_session':2664,'preservation_collected_exit_code':0,
    'preservation_payload_verification_attributed_to_root_pinned_run':True,
    'historical_v3_copied_receipts_checked':40,'historical_v3_fresh_successes':37,
    'historical_v3_final_compile_failed':NAME,'historical_v3_kernel_executed':False,
    'pure_negative_cases_refused':negative,'exact_source_exception_fallbacks_checked':3,
    'current_python_identity_checked':False,'current_origin_artifacts_replayed':False,
    'runtime_prefix_or_objects_or_archive_payloads_read':False,'fresh_destination_existence_checked':False,
    'proof_tools_or_lock_or_live_process_checks':False,'actual_execution_authorized':False,
    'ready':False,'F8_F9_authorized':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
for name,value in [('checked-inputs.json',checked),('audit.json',report)]:
    with (E/name).open('x') as stream:json.dump(value,stream,sort_keys=True,indent=2);stream.write('\n')
print(json.dumps({'status':report['status'],'checked_files':len(checked),'modules':694,'edges':6675,'reuse':577,'fresh':117,
    'audit_sha256':hashlib.sha256((E/'audit.json').read_bytes()).hexdigest(),'pure_negative_cases':len(negative)},sort_keys=True))
