#!/usr/bin/env python3
"""Explicitly scheduled fresh100-source HOL replay; no execution on import."""
import argparse
import json
from pathlib import Path
import sys
import traceback

import linux_job
import hol_evidence
from hol_remaining100_snapshot_v2 import Snapshot
import hol_remaining100_contract_v1 as contract
import hol_remaining100_evidence_v3 as evidence
import hol_remaining100_toolchain_frame_v1 as toolchain

PLAN_SHA = 'ded34f2e5ebca4530f85a2d726be09531d1e3fe101abc5571d471c9652037ca1'


def prepare(snapshot,build):
    plan=snapshot.json(contract.CLOUD/'remaining100-linux-plan-v3.json',PLAN_SHA)
    contract.require(plan['toolchain_frame']==toolchain.boundary(),'wrong selected toolchain frame binding')
    for path,digest in plan['source_and_helper_pins'].items():snapshot.file(path,digest)
    data=contract.load_contract(snapshot)
    sources,expected=contract.source_contract(snapshot,data)
    previous,core,prior_summary=evidence.predecessor(snapshot,data)
    commands=contract.recipe(data,build,core)
    contract.require(commands==plan['recipe'] and str(build)==plan['build_dir'],'wrong reviewed build/recipe')
    prior_log=Path(previous['replay_attempt'])/'command.log'
    prior=contract.read_prior(snapshot,prior_log)
    snapshot.finish()
    return plan,data,sources,expected,previous,commands,prior,prior_summary


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build-dir',type=Path,required=True)
    parser.add_argument('--evidence',type=Path,required=True)
    parser.add_argument('--execute',action='store_true',required=True)
    args=parser.parse_args();sys.setrecursionlimit(10000)
    build=args.build_dir.absolute();destination=args.evidence.absolute()
    contract.require(not build.exists() and not destination.exists(),'fresh absent build and evidence roots required')
    before=Snapshot();plan,data,sources,expected,previous,commands,prior,prior_summary=prepare(before,build)
    contract.require(str(destination)==plan['evidence_dir'],'wrong reviewed evidence root')
    build.mkdir(parents=True)
    (build/'runtime-home').mkdir();(build/'runtime-tmp').mkdir()
    stage={r['compiled_filename']:Path(r['source'])for r in sources}
    stage.update({n:contract.CLOUD/n for n in contract.CONTROL_NAMES})
    inputs=toolchain.merge_inputs(previous['inputs'],prior_summary['toolchain_frame_inputs'])
    inputs.update({str(Path(p).resolve()):h for p,h in data['pin_paths'].items()})
    inputs.update({str(Path(p).resolve()):h for p,h in plan['source_and_helper_pins'].items()})
    for p in [Path(__file__),contract.CLOUD/'remaining100-linux-plan-v3.json']:
        inputs[str(p.resolve())]=linux_job.sha(p)
    for name,path in stage.items():
        # No post-validation unguarded copy: compare bytes again with the
        # already observed source digest, then write an exclusive staged file.
        guard=Snapshot();content=guard.read(path,before.files[str(path.absolute())]);guard.finish()
        with (build/name).open('xb')as out:out.write(content)
        inputs[str((build/name).resolve())]=linux_job.sha(build/name)
    initial={
        'status':'not_passed','full_port_complete':False,'port_proof_acceptance':False,
        **toolchain.boundary(),
        'historical_registry_identity_claimed':False,'historical_mathematical_compile_argv_recovered':False,
        'baseline_project_units_replayed_if_passed':342,'new_mathematical_units':100,'new_exact_exports':516,
        'source_contract_sha256':contract.CONTRACT_SHA,'plan_sha256':PLAN_SHA,'scope':contract.SCOPE,
        'prefix':data['prefix'],'static32_build':data['static32_build'],'build_dir':str(build),'evidence_dir':str(destination),
        'static32_result_sha256':data['pin_paths'][str(Path(data['static32_build'])/'static32-result.json')],
        'static32_ledger_sha256':data['pin_paths'][str(Path(data['static32_build'])/'static32-ledger.json')],
        'fresh_mathematical_compiler_opens':{r['unit']:r['opens']for r in sources},
        'child_environment':contract.child_environment(data,build),'inputs':inputs,'commands':[]}
    linux_job.exclusive_json(build/'inputs.json',initial)
    result=dict(initial);result['commands']=[]
    try:
        for row in commands:
            guard=Snapshot()
            contract.check_tool_identities(guard,data)
            contract.require(toolchain.authenticate(guard,data)==prior_summary['toolchain_frame_inputs'],'toolchain frame changed before command')
            for path,digest in inputs.items():guard.file(path,digest)
            guard.finish()
            attempt,receipt=linux_job.run(row['command'],build,destination,list(inputs),[Path(p)for p in row['outputs']],row['seconds'],2**30,7*2**30)
            result['commands'].append(hol_evidence.command_record(row['label'],attempt,receipt))
            contract.require(receipt['status']=='command_passed_not_proof_accepted','command failed: '+row['label'])
            after=Snapshot();contract.check_tool_identities(after,data)
            contract.require(toolchain.authenticate(after,data)==prior_summary['toolchain_frame_inputs'],'toolchain frame changed after command')
            after.finish()
            inputs.update(receipt['outputs'])
        attempt=Path(result['commands'][-1]['attempt'])
        guard=Snapshot();ledger=contract.audit_log(guard,attempt/'command.log',expected,prior,initial['static32_ledger_sha256']);guard.finish()
        linux_job.exclusive_json(build/'remaining100-ledger.json',ledger)
        result.update(status=contract.STATUS,ledger_sha256=linux_job.sha(build/'remaining100-ledger.json'),
                      replay_attempt=str(attempt),objinfo_attempt=result['commands'][-2]['attempt'])
    except BaseException:
        result['exception']=traceback.format_exc();raise
    finally:
        linux_job.exclusive_json(build/'remaining100-result.json',result)


if __name__=='__main__':main()
