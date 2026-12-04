#!/usr/bin/env python3
"""Prepare only finite source/metadata controls for the fresh 694-module V4."""
import argparse
import ast
import copy
import datetime
import difflib
import hashlib
import json
from pathlib import Path
import re
import shlex
from types import SimpleNamespace

ROOT=Path('/workspace/conleche-to-hol-rocq')
CLOUD=ROOT/'verification/cloud'
DEST=CLOUD/'evidence/persistent-string-promotion-launch-source-v4'
PLAN=CLOUD/'persistent-string-promotion-linux-dependencies-v4.json'
PINS=CLOUD/'persistent-string-promotion-linux-source-pins-v4.json'
CANDIDATE=CLOUD/'persistent-string-promotion-launch-candidate-v4.json'
SCOPE=CLOUD/'PERSISTENT_STRING_PROMOTION_LAUNCH_V4_SCOPE.md'
BUILD='/workspace/.proof-native/linux-persistent-string-promotion-v4'
LOG='/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v4.log'
GENERATED=Path('/workspace/.proof-native/linux-generated')
NAME='AguaLArenaTypedNamePersistentOps'
BEFORE='805e7aaf0b864bbbebafe7e19dac2c90dfbd36c84af9e524b2be1891e8f785a9'
AFTER='7c53986f3a8f471ec65aa63705cbcbf99858dfd045bfdc79306bc3c738f44349'
controls={}
created=[]

def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def allowed(path):
    return (path.is_relative_to(ROOT)and path.suffix in {'.json','.jsonl','.v','.py','.md','.txt','.log','.diff','.patch'})or(path.parent==GENERATED and path.suffix=='.v')
def bind(path,expected=None):
    path=Path(path)
    if not path.is_absolute():path=ROOT/path
    assert '..'not in path.parts and allowed(path),path
    value=sha(path)
    assert expected is None or value==expected,(str(path),expected,value)
    assert str(path)not in controls or controls[str(path)]==value,path
    controls[str(path)]=value
    return path
def read(path,expected=None):return json.loads(bind(path,expected).read_bytes())
def ref(path):return {'path':str(path),'sha256':sha(path)}
def raw(path,value):
    with path.open('xb')as out:out.write(value)
    created.append(path)
def write(path,value):raw(path,(json.dumps(value,indent=2,sort_keys=True)+'\n').encode())
def manifest(path,expected=None,local=False):
    result=read(path,expected)
    for file,value in result['files'].items():
        bind(Path(path).parent/file if local else file,value if isinstance(value,str)else value['sha256'])
    return result
def pure(path,names,namespace):
    """Execute only pinned selected function/constant ASTs, never module setup."""
    tree=ast.parse(bind(path).read_text());selected=[];found=set()
    for node in tree.body:
        node_names={node.name}if isinstance(node,ast.FunctionDef)else \
          {n.id for n in node.targets if isinstance(n,ast.Name)}if isinstance(node,ast.Assign)else set()
        if node_names&set(names):
            assert node_names<=set(names);selected.append(node);found|=node_names
    assert found==set(names),(path,found,set(names))
    exec(compile(ast.Module(body=selected,type_ignores=[]),str(path)+'#selected-pure-AST','exec'),namespace)
    return namespace
def fail(message):raise RuntimeError(message)

def main():
    for p in (DEST,PLAN,PINS,CANDIDATE):assert not p.exists()and not p.is_symlink(),p
    oldpath=CLOUD/'persistent-string-promotion-launch-candidate-v3.json'
    old=read(oldpath,'b1648a6a4f33918d39322c8709b8c41fcaae8f850d129d17dfbe3dc7a432b2a5')
    for p,h in old['reviewed_controls_sha256'].items():bind(p,h)
    for version in (1,2,3):
        manifest(CLOUD/f'evidence/persistent-string-promotion-launch-source-v{version}/manifest.json')
        read(CLOUD/f'evidence/persistent-string-promotion-failure-v{version}/archive-manifest.json')
    for stage in ('reader-f5','recursion-f6','control-f7'):
        manifest(CLOUD/f'evidence/name-promotion-{stage}-source-v1/manifest.json')
    for suffix in ('dependencies','source-pins'):
        bind(CLOUD/f'name-promotion-reader-f5-linux-{suffix}-v2.json')
    manifest(CLOUD/'evidence/name-persistent-append-proof-repair-proposal-v1/manifest.json',
             '40904a89763c2642abc10d80257cc681b578dbdb1d2ff356f5cb52538a3df8d3',local=True)
    repair=read(CLOUD/'name-persistent-append-proof-repair-root-v1.json',
                'e20044671cd2777da64d5a5949f243adb52a672b57d082af0df5d6435cad829a')
    preservation=read(CLOUD/'evidence/persistent-string-promotion-generation3-preservation-actual-v1/root-terminal-observation.json',
                      '8d0eff187ccea7bdee754e17af6342e5decf75cfc420fa6ac7cca24f8c331070')
    assert repair['before_sha256']==BEFORE and repair['after_sha256']==AFTER
    assert repair['whole_failed_generation_preserved_before_repair']and repair['all_nonproof_bytes_unchanged']
    assert preservation['whole_generation_preservation_verified']and not preservation['usable_as_origin']
    assert preservation['manifest']['sha256']=='5e7682d353d95ee6bd94adbc14bfaba3c948e9908632ead37c2ecbb1f4e9a2d5'
    preserved=read(preservation['manifest']['path'],preservation['manifest']['sha256'])
    assert preserved['archive']==preservation['archive']
    assert preserved['successful_markers']==614 and preserved['original_partial_reuse']==577 and preserved['fresh_compiles']==37
    assert preserved['kernel_executed']is False and preserved['usable_as_origin']is False
    terminal=manifest(CLOUD/'evidence/persistent-string-promotion-failure-v3-terminal-metadata/manifest.json',
                      '687fd1f1fa5113a8d3f19171ed43e8e1ce87ff2d821eb1c6d740f4868ed411c3')
    result=read(CLOUD/'evidence/persistent-string-promotion-failure-v3-terminal-metadata/generation/partial-extension-result.json',
                '45ba90d911710defa0b8ade80f61721e1361e2b9a7d93c0e61e5e56465d6a791')
    assert result['status']=='not_passed'and len(result['commands'])==40
    copied={row['source']:p for p,row in terminal['files'].items()}
    receipts=[]
    for index,command in enumerate(result['commands']):
        receipt=read(copied[command['receipt']],command['receipt_sha256'])
        assert receipt['exit_code']==(1 if index==39 else 0)
        assert 'kernel'not in command['label']
        receipts.append({'label':command['label'],'copy':copied[command['receipt']],
                         'sha256':command['receipt_sha256'],'exit_code':receipt['exit_code']})
    assert result['commands'][-1]['label']=='compile_'+NAME
    assert len([r for r in receipts[:-1]if r['label'].startswith('compile_')])==37
    for p in (Path(__file__),SCOPE):bind(p)
    for name in ('draft1-preparation.py','draft1-failure.json'):
        bind(CLOUD/'evidence/persistent-string-promotion-launch-v4-development-v1'/name)

    prior=read(CLOUD/'persistent-string-promotion-linux-dependencies-v3.json',old['plan_sha256'])
    priorpins=read(CLOUD/'persistent-string-promotion-linux-source-pins-v3.json',old['source_pins_sha256'])
    assert priorpins=={n:r['sha256']for n,r in prior['modules'].items()}
    assert priorpins[NAME]==BEFORE
    source=ROOT/prior['modules'][NAME]['path'];bind(source,AFTER)
    proposal=CLOUD/'evidence/name-persistent-append-proof-repair-proposal-v1'
    oldtext=bind(proposal/'AguaLArenaTypedNamePersistentOps.baseline-805e.v',BEFORE).read_text()
    newtext=bind(proposal/'AguaLArenaTypedNamePersistentOps.proposed.v',AFTER).read_text()
    assert source.read_text()==newtext
    strip=lambda s:re.sub(r'\bProof\..*?\bQed\.','<PROOF>',s,flags=re.S)
    assert strip(oldtext)==strip(newtext)
    assert oldtext.count('Proof.')==oldtext.count('Qed.')==newtext.count('Proof.')==newtext.count('Qed.')==23
    plan=copy.deepcopy(prior);plan['modules'][NAME]['sha256']=AFTER
    restored=copy.deepcopy(plan);restored['modules'][NAME]['sha256']=BEFORE;assert restored==prior
    pins={n:r['sha256']for n,r in plan['modules'].items()}
    assert len(pins)==plan['module_count']==694
    assert sum(len(r['imports'])for r in plan['modules'].values())==6675

    deps=pure(CLOUD/'rocq_dependencies.py',{'PUSH','WRITER','uncomment','imports'},{'re':re})
    ext=pure(CLOUD/'rocq_extend.py',{'validate_plan','select_reuse'},{'re':re})
    ext['validate_plan'](plan)
    before={}
    for name in plan['order']:
        row=plan['modules'][name];p=Path(row['path']);p=p if p.is_absolute()else ROOT/p
        assert p.suffix=='.v'and allowed(p);assert sha(p)==row['sha256']
        assert deps['imports'](p)==row['imports'],name
        before[str(p)]=row['sha256']
    seen=set();order=[]
    def visit(name):
        if name in seen:return
        for dependency in plan['modules'][name]['imports']:visit(dependency)
        seen.add(name);order.append(name)
    for target in plan['targets']:visit(target)
    assert order==plan['order']and set(order)==set(pins)

    oldreuse=read(ROOT/old['reuse_derivation']['path'],old['reuse_derivation']['sha256'])
    origin=read(oldreuse['reviewed_origin_metadata'],oldreuse['reviewed_origin_metadata_sha256'])
    originrows=origin['all_source_object_copy_compilation_chains'];assert len(originrows)==583
    candidates={n:{'source_sha256':r['source_sha256'],'object_sha256':r['object_sha256'],
                   'imports':prior['modules'][n]['imports']}for n,r in originrows.items()if n in pins}
    assert candidates==oldreuse['origin_candidate_metadata']
    reused=ext['select_reuse'](candidates,plan);independent=set()
    for name in order:
        if name in candidates and candidates[name]['source_sha256']==pins[name]and set(plan['modules'][name]['imports'])<=independent:
            independent.add(name)
    fresh=[n for n in order if n not in reused]
    assert reused==independent==set(old['source_topology_reuse_candidates'])and len(reused)==577
    assert fresh==old['fresh_compile_in_order']and len(fresh)==117 and NAME in fresh
    assert len(set(originrows)-set(pins))==6

    driver=CLOUD/'rocq_extend_partial_v3.py';bind(driver,old['driver_sha256'])
    policy=pure(driver,{'EXCEPTION','LINUX_PENDING_SOURCE_PINS','PROFILE','runner_policy','compile_policy','resource_contract'},
      {'linux_job':SimpleNamespace(GIB=1024**3),'partial':SimpleNamespace(anchor=lambda h:None if re.fullmatch('[0-9a-f]{64}',h)else fail('bad SHA')),
       'ext':SimpleNamespace(fresh=SimpleNamespace(PUSH=deps['PUSH'],WRITER=deps['WRITER']))})
    assert policy['resource_contract']()==old['resource_contract']==result['resource_contract']
    policies={n:{'source_sha256':pins[n],'policy':policy['compile_policy'](n,pins[n])}for n in fresh}
    oldpolicies=read(ROOT/old['fresh_compile_policy']['per_source_schedule'],old['fresh_compile_policy']['per_source_schedule_sha256'])
    normalized=copy.deepcopy(policies);normalized[NAME]['source_sha256']=BEFORE;assert normalized==oldpolicies
    baseline=policy['runner_policy'](300,4*1024**3)
    exceptional={n:r for n,r in policies.items()if r['policy']!=baseline}
    assert exceptional==old['fresh_compile_policy']['exceptions']and len(exceptional)==3
    argv=copy.deepcopy(old['command_argv'])
    for flag,value in (('--plan',str(PLAN)),('--source-pins',str(PINS)),('--build',BUILD)):argv[argv.index(flag)+1]=value
    # The pinned parser prefix contains only argparse construction/add_argument.
    mainnode=next(n for n in ast.parse(driver.read_text()).body if isinstance(n,ast.FunctionDef)and n.name=='main')
    parsernodes=[]
    for node in mainnode.body:
        if isinstance(node,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='args'for t in node.targets):break
        parsernodes.append(node)
    ns={'argparse':argparse,'Path':Path,'__doc__':ast.get_docstring(ast.parse(driver.read_text()))}
    exec(compile(ast.Module(body=parsernodes,type_ignores=[]),str(driver)+'#argparse-only','exec'),ns)
    args=ns['parser'].parse_args(argv[2:])
    request={k:str(v)if isinstance(v,Path)else[str(p)for p in v]if isinstance(v,list)else v for k,v in vars(args).items()}
    request['resource_contract']=policy['resource_contract']()
    reviewer=pure(CLOUD/'review_rocq_extension_v3.py',{'NUMERIC','PATHS','BASE_KEYS','FULL_KEYS','PARTIAL_KEYS','path_arg','parse_launch_argv'},
                  {'Path':Path,'ROOT':ROOT,'CLOUD':CLOUD,'fail':fail,'partial':SimpleNamespace(resource_contract=policy['resource_contract'])})
    assert reviewer['parse_launch_argv'](argv,True)==request
    assert all(type(request[k])is float for k in reviewer['NUMERIC'])
    normalized=copy.deepcopy(request)
    for key in ('plan','source_pins','build'):normalized[key]=old['outer_request_expected'][key]
    assert normalized==old['outer_request_expected']

    DEST.mkdir(exist_ok=False)
    write(PLAN,plan);write(PINS,pins)
    raw(DEST/'proof-before.v',oldtext.encode());raw(DEST/'proof-after.v',newtext.encode())
    raw(DEST/'proof.diff',''.join(difflib.unified_diff(oldtext.splitlines(True),newtext.splitlines(True),fromfile='PersistentOps.805e.v',tofile='PersistentOps.7c53.v')).encode())
    write(DEST/'current-source-hashes-before.json',before)
    write(DEST/'reviewed-controls-before.json',controls)
    write(DEST/'fresh-source-compile-policies.json',policies);write(DEST/'expected-request.json',request)
    delta={'schema':'persistent_string_promotion694_v4_proof_only_delta_v1','old_plan':ref(CLOUD/'persistent-string-promotion-linux-dependencies-v3.json'),
      'old_pins':ref(CLOUD/'persistent-string-promotion-linux-source-pins-v3.json'),'changed_module':NAME,'before_sha256':BEFORE,'after_sha256':AFTER,
      'root_repair':ref(CLOUD/'name-persistent-append-proof-repair-root-v1.json'),'proposal_manifest':ref(proposal/'manifest.json'),
      'all_nonproof_bytes_unchanged':True,'proof_qed_pairs':23,'all694_imports_paths_order_and_targets_unchanged':True,
      'all_other693_source_hashes_unchanged':True,'actual_repaired_compilation_or_kernel_check_performed':False,
      'historical_F5_F6_F7_maps_and_V1_V2_V3_inputs_preserved':True,'proof_acceptance':False,'full_port_complete':False}
    write(DEST/'source-delta.json',delta)
    reuse=copy.deepcopy(oldreuse);reuse['schema']='persistent_string_promotion_source_only_original583_reuse_derivation_v4'
    reuse['import_provenance']='577 original source/object metadata rows and all imported source rows unchanged from reviewed V3; independently rederived with pinned select_reuse and finite topological computation. No origin artifacts or receipts reopened.'
    reuse['prior_derivation']=old['reuse_derivation'];write(DEST/'original583-reuse-derivation.json',reuse)
    failure={'schema':'persistent_string_promotion_v3_copied_failure_context_v1','root_preservation':ref(CLOUD/'evidence/persistent-string-promotion-generation3-preservation-actual-v1/root-terminal-observation.json'),
      'copied_terminal_manifest':ref(CLOUD/'evidence/persistent-string-promotion-failure-v3-terminal-metadata/manifest.json'),
      'copied_receipts':receipts,'archive_reference_only_not_opened':preservation['archive'],'success_markers_from_root_record':614,
      'original_reuse_from_root_record':577,'fresh_successes':37,'recorded_commands':40,'kernel_executed':False,'usable_as_origin':False,
      'current_artifact_verification_performed':False,'proof_acceptance':False,'full_port_complete':False}
    write(DEST/'prior-failure-context.json',failure)
    recipe={'schema':'persistent_string_promotion_v4_inert_recipe_v1','cwd':str(ROOT),'environment':old['launcher_environment'],
      'producer_argv':argv,'producer_shell_rendering_for_review_only':shlex.join(argv),'fresh_build':BUILD,'proposed_outer_log':LOG,
      'producer':ref(driver),'plan':ref(PLAN),'pins':ref(PINS),'expected_request':ref(DEST/'expected-request.json'),
      'python_historical_identity':old['python'],'python_identity_rechecked_now':False,'root_must_check_python_at_launch':True,
      'outer_launcher_created':False,'serial_slot_assigned':False,'fresh_paths_inspected_or_created':False,
      'independent_candidate_and_separate_root_outer_review_required':True,'execution_authorization':False,'ready':False,
      'proof_acceptance':False,'full_port_complete':False}
    write(DEST/'concrete-launch-recipe.json',recipe)
    after={p:sha(p)for p in before};aftercontrols={p:sha(p)for p in controls}
    assert before==after and controls==aftercontrols
    write(DEST/'current-source-hashes-after.json',after);write(DEST/'reviewed-controls-after.json',aftercontrols)
    candidate=copy.deepcopy(old)
    candidate.update(schema='persistent_string_promotion_partial583_launch_candidate_v4',
      status='source_only694_v4_proof_repair_successor_pending_independent_and_root_launch_review',
      recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),command_argv=argv,
      plan_sha256=sha(PLAN),source_pins_sha256=sha(PINS),outer_request_expected=request,
      outer_request_expected_file=str((DEST/'expected-request.json').relative_to(ROOT)),outer_request_expected_sha256=sha(DEST/'expected-request.json'),
      reviewed_controls_sha256=controls,preparation_script_sha256=sha(__file__),
      reuse_derivation={'path':str((DEST/'original583-reuse-derivation.json').relative_to(ROOT)),'sha256':sha(DEST/'original583-reuse-derivation.json')},
      fresh_compile_policy={**old['fresh_compile_policy'],'per_source_schedule':str((DEST/'fresh-source-compile-policies.json').relative_to(ROOT)),
                            'per_source_schedule_sha256':sha(DEST/'fresh-source-compile-policies.json')},
      queue_proposal={'root_only_serial_assignment':True,'supersedes_failed694v3_after_independent_and_root_review':True,
        'preserved694v3_candidate_path':str(oldpath),'preserved694v3_candidate_sha256':sha(oldpath),
        'candidate_does_not_assign_or_acquire_serial_slot':True,'fresh_destination':BUILD,'proposed_outer_log':LOG,
        'destination_absence_not_inspected_in_source_only_preparation':True},
      python_identity_status='historical V3 identity copied; no current interpreter/prefix read; mandatory root prelaunch recheck',
      concrete_launch_recipe=ref(DEST/'concrete-launch-recipe.json'),prior_failure_context=ref(DEST/'prior-failure-context.json'),F8_F9_authorized=False)
    del candidate['source_delta_from694v2']
    candidate['source_delta_from694v3']={'path':str((DEST/'source-delta.json').relative_to(ROOT)),
      'sha256':sha(DEST/'source-delta.json'),'only_changed_module':NAME,'historical_plan_and_source_packets_preserved':True}
    candidate['preparation_checks'].update(source_directory_walk_performed=False,selected_pure_AST_only=True,
      copied_V3_receipts_checked_without_artifact_replay=True,current_python_identity_rechecked=False)
    candidate['prelaunch_requirements']=[s.replace('new v3 packet','new v4 packet').replace('failed694v2 or any','failed694v2, failed694v3 or any')for s in old['prelaunch_requirements']]
    write(CANDIDATE,candidate)
    files=[Path(__file__),SCOPE,*created]
    write(DEST/'manifest.json',{'schema':'persistent_string_promotion_launch_source_freeze_v4',
      'files':{str(p.relative_to(ROOT)):sha(p)for p in files},'source_plan_sha256':sha(PLAN),'source_pins_sha256':sha(PINS),
      'source_modules':694,'import_edges':6675,'expected_reuse':577,'expected_compile':117,'bound_controls':len(controls),
      'proof_tools_executed':False,'proof_lock_acquired':False,'execution_authorization':False,'ready':False,
      'proof_acceptance':False,'full_port_complete':False})
    for p in [Path(__file__),SCOPE,*created]:p.chmod(0o444)
    print(json.dumps({'candidate':ref(CANDIDATE),'plan':ref(PLAN),'pins':ref(PINS),'manifest':ref(DEST/'manifest.json'),
      'recipe':ref(DEST/'concrete-launch-recipe.json'),'expected_request':ref(DEST/'expected-request.json'),
      'source_modules':694,'import_edges':6675,'expected_reuse':577,'expected_compile':117,'bound_controls':len(controls),
      'proof_tools_executed':False,'full_port_complete':False},indent=2))

if __name__=='__main__':main()
