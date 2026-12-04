#!/usr/bin/env python3
"""Freeze one tactic-only explicit-argument correction; no proof execution."""
import copy
import datetime
import difflib
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[3]
CLOUD=ROOT/'verification/cloud'
OLD=Path('/workspace/.proof-native/linux-x64-decline-unified-v2')
TARGET=ROOT/'rocq/X64DeclineUnified.v'
DEST=CLOUD/'evidence/x64-decline-unified-repair-v3'

def sha(path):
    with Path(path).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def digest(raw):return hashlib.sha256(raw).hexdigest()
def need(ok,message):
    if not ok:raise RuntimeError(message)
def read(path):return json.loads(Path(path).read_bytes())
def write(path,value):
    with Path(path).open('x') as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')

def main():
    failure=CLOUD/'evidence/x64-decline-unified-failure-v2/manifest.json'
    need(sha(failure)=='1777372f104fbf4f9909a07e4c81dc57f32e39945cabb50f3682f18b4056c40a','failure manifest changed')
    saved=read(failure);need(sha(ROOT/saved['archive'])==saved['archive_sha256'],'failure archive changed')
    old_source=OLD/TARGET.name
    need(sha(old_source)=='7f6636e84a736439add2ea16685a28d210d67f543ab38803724fec4bb8f31204','old source changed')
    need(sha(TARGET)=='c8bfc30986a75abaafc11d7351b3957cd509a18f79003bf6937655e9fcbecc0d','new source changed')
    before=old_source.read_text();after=TARGET.read_text()
    old='pose proof (readonly_interp_frame ReadOnlyInstruction Next) as Framed.'
    new='pose proof (@readonly_interp_frame (imageLabels loadBias) successor i (machine s) Q ReadOnlyInstruction Next) as Framed.'
    need(before.count(old)==1 and after==before.replace(old,new),'not exact single authorized replacement')
    proofs=re.compile(r'\bProof\.(.*?)\bQed\.',re.S)
    bp=proofs.findall(before);ap=proofs.findall(after)
    need(len(bp)==len(ap)==22,'wrong proof count')
    changed=[i for i,(b,a) in enumerate(zip(bp,ap),1) if b!=a]
    need(changed==[16],'wrong changed proof')
    outside=proofs.sub('Proof. <body omitted> Qed.',before)
    need(outside==proofs.sub('Proof. <body omitted> Qed.',after),'nonproof bytes changed')
    statements=re.compile(r'^(?:Lemma|Theorem)\s+(\w+)\b(.*?)\bProof\.',re.S|re.M)
    bs=statements.findall(before);need(bs==statements.findall(after) and len(bs)==22,'statements changed')
    need(bs[15][0]=='unified_step_preserves_code','wrong theorem body')
    need(not re.search(r'\b(?:Admitted|admit|Axioms?|Parameters?|Abort)\b',after),'unsafe declaration')
    deps_path=CLOUD/'rocq_dependencies.py';need(sha(deps_path)=='e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c','parser changed')
    spec=importlib.util.spec_from_file_location('pinned_deps',deps_path);deps=importlib.util.module_from_spec(spec);spec.loader.exec_module(deps)
    old_plan_path=CLOUD/'x64-decline-unified-linux-dependencies-v2.json';old_pins_path=CLOUD/'x64-decline-unified-linux-source-pins-v2.json'
    need(sha(old_plan_path)=='b31820c4e26e2d282dea955df83068c75e1a62459072a1dcd6752b2e7eb5b65a','old map changed')
    need(sha(old_pins_path)=='b1003560c7e17909c941eb48f5df60def9ea89a511b7a9df62fa0b81e810407f','old pins changed')
    plan=deps.plan(['X64DeclineUnified'],root=ROOT);expected=copy.deepcopy(read(old_plan_path));expected['modules']['X64DeclineUnified']['sha256']=sha(TARGET)
    need(plan==expected and plan['module_count']==8 and sum(len(r['imports']) for r in plan['modules'].values())==21,'unexpected map change')
    pins={n:r['sha256'] for n,r in plan['modules'].items()};need(pins==dict(read(old_pins_path),X64DeclineUnified=sha(TARGET)),'unexpected pin change')
    seen=set()
    for n in plan['order']:
        row=plan['modules'][n];p=ROOT/row['path'];need(sha(p)==row['sha256'] and deps.imports(p)==row['imports'],'source/import mismatch');need(set(row['imports'])<=seen,'non-topological map');seen.add(n)
    DEST.mkdir(exist_ok=False);files=[Path(__file__)]
    for p,name in [(old_source,'before-X64DeclineUnified.v'),(TARGET,'after-X64DeclineUnified.v'),(old_plan_path,'before-dependencies-v2.json'),(old_pins_path,'before-source-pins-v2.json')]:
        dest=DEST/name
        with dest.open('xb') as f:f.write(p.read_bytes())
        files.append(dest)
    diff=DEST/'tactic-only.diff'
    with diff.open('x') as f:f.writelines(difflib.unified_diff(before.splitlines(True),after.splitlines(True),fromfile='failed-v2/X64DeclineUnified.v',tofile='candidate-v3/X64DeclineUnified.v'))
    files.append(diff)
    pp=CLOUD/'x64-decline-unified-linux-dependencies-v3.json';sp=CLOUD/'x64-decline-unified-linux-source-pins-v3.json';write(pp,plan);write(sp,pins);files.extend([pp,sp])
    prior_launch=CLOUD/'x64-decline-unified-root-launch-plan-v3.json'
    need(sha(prior_launch)=='3ed7e95d830d2b7f30ac048563b0d1cd876e2eb1f9aa6c1c0e0b397d908f077f','root launch changed')
    launch=read(prior_launch);argv=list(launch['command_argv']);request=copy.deepcopy(launch['expected_request'])
    need(digest((json.dumps(request,indent=2,sort_keys=True)+'\n').encode())==launch['expected_request_sha256'],'request serialization not exact')
    for flag,value in [('--plan',str(pp.relative_to(ROOT))),('--source-pins',str(sp.relative_to(ROOT))),('--build','/workspace/.proof-native/linux-x64-decline-unified-v3')]:
        argv[argv.index(flag)+1]=value;request[flag[2:].replace('-','_')]=value
    need(not Path(request['build']).exists(),'retry destination exists')
    sys.path.insert(0,str(CLOUD));import review_rocq_extension_v3 as reviewer
    need(reviewer.sha(CLOUD/'review_rocq_extension_v3.py')=='35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281','reviewer changed')
    parsed=reviewer.parse_launch_argv(argv,False);need(parsed==request,'frozen35c parser differs from expected request')
    candidate={k:launch[k] for k in ['driver_sha256','origin_result_sha256','origin_identity_sha256']}
    candidate.update({'schema':'x64_decline_unified_explicit_argument_launch_candidate_v3','status':'prepared_for_root_review_not_execution','command_argv':argv,'plan_sha256':sha(pp),'source_pins_sha256':sha(sp),'target_sha256':sha(TARGET),'source_modules':8,'expected_reuse':6,'expected_compile':2,'expected_request':request,'expected_request_sha256':digest((json.dumps(request,indent=2,sort_keys=True)+'\n').encode()),'failed_v2_preservation_manifest_sha256':sha(failure),'failed_v2_archive_sha256':saved['archive_sha256'],'prior_root_launch_sha256':sha(prior_launch),'frozen35c_launch_parser_passed':True,'actual_job_started':False,'proof_acceptance':False,'full_port_complete':False})
    for k in ['driver_sha256','origin_result_sha256','origin_identity_sha256','plan_sha256','source_pins_sha256']:reviewer.anchor(candidate[k])
    cp=CLOUD/'x64-decline-unified-launch-candidate-v3.json';write(cp,candidate);files.append(cp)
    source_plan=read(CLOUD/'x64-decline-unified-source-plan-v2.json')
    source_plan.update({'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'explicit_argument_tactic_repair_source_only_pending_review_and_actual_execution','target_sha256':sha(TARGET),'plan_sha256':sha(pp),'source_pins_sha256':sha(sp),'failed_v2_preservation_manifest_sha256':sha(failure),'failed_v2_archive_sha256':saved['archive_sha256'],'preserved_old_source_sha256':sha(old_source),'changed_proof_only':'unified_step_preserves_code: explicit labels/successor/instruction/data/postcondition arguments to readonly_interp_frame','proposed_command_argv_not_executed':argv,'launch_candidate_sha256':sha(cp),'statements_unchanged':22,'repaired_source_has_not_been_compiled':True,'proof_tools_run':False,'proof_acceptance':False,'full_port_complete':False})
    source_plan['pending'][0]='independent explicit-argument-only repair and source preservation review'
    proposal=CLOUD/'x64-decline-unified-source-plan-v3.json';write(proposal,source_plan);files.append(proposal)
    preservation={'count':22,'all_statement_headers_equal':True,'statement_sha256':{name:digest((name+body).encode()) for name,body in bs},'all_nonproof_bytes_equal':True,'nonproof_bytes_sha256':digest(outside.encode()),'changed_proof_ordinal':16,'changed_proof':'unified_step_preserves_code','single_exact_replacement':True}
    st=DEST/'statement-preservation.json';write(st,preservation);files.append(st)
    report={'schema':'x64_decline_unified_explicit_argument_repair_v3','status':'frozen_source_only_pending_independent_review_and_root_launch','source_before_sha256':sha(old_source),'source_after_sha256':sha(TARGET),'failure_manifest_sha256':sha(failure),'failure_archive_sha256':saved['archive_sha256'],'source_plan_sha256':sha(proposal),'dependency_plan_sha256':sha(pp),'source_pins_sha256':sha(sp),'launch_candidate_sha256':sha(cp),'statement_preservation_sha256':sha(st),'all22_statements_and_nonproof_bytes_unchanged':True,'change':'Only readonly_interp_frame application now uses @ and its five existing labels/successor/instruction/data/postcondition arguments. No extra premise, conclusion or definition.','implicit_argument_diagnosis':'Set Implicit Arguments is present. It does not make labels implicit here; old first supplied argument is ReadOnlyInstruction, but explicit first binder requires string->word. @ application removes inference ambiguity.','other_calls_inspected':'Only one direct application of readonly_interp_frame. decline_fetch_readonly application already elaborated before failure; subsequent helper applications use eapply. No further source-signature-proven incorrect direct call identified.','module_count':8,'import_edges':21,'only_changed_source_pin':'X64DeclineUnified','driver_and_origin_and_limits_unchanged':True,'failed_extension_reuse_permitted':False,'pool_inputs_modified':False,'compiler_executed':False,'kernel_executed':False,'proof_lock_acquired':False,'proof_acceptance':False,'full_port_complete':False}
    rp=DEST/'source-preparation.json';write(rp,report);files.append(rp)
    write(DEST/'manifest.json',{'schema':'x64_decline_unified_explicit_argument_freeze_v3','files':{str(p.relative_to(ROOT)):sha(p) for p in files},'proof_acceptance':False,'full_port_complete':False})
    print(json.dumps({'source_sha256':sha(TARGET),'plan_sha256':sha(pp),'pins_sha256':sha(sp),'candidate_sha256':sha(cp),'source_plan_sha256':sha(proposal),'manifest_sha256':sha(DEST/'manifest.json'),'request_sha256':candidate['expected_request_sha256']},indent=2))

if __name__=='__main__':main()
