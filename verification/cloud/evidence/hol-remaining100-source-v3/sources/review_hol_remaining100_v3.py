#!/usr/bin/env python3
"""Read-only strict completed review of remaining100; never imports producers.

Acceptance requires exact prior242 anchors and immutable receipt chains, the
same-process prior raw audited lines, 516 exact closed exports, typed state and
registry preservation, fresh new command/environment/resource evidence, and
one terminal shared observation after all validation functions return.
"""
import argparse
import json
from pathlib import Path
import stat
import sys

from hol_remaining100_snapshot_v2 import Snapshot, absolute, same_json
import hol_remaining100_contract_v1 as contract
import hol_remaining100_evidence_v3 as evidence
import hol_remaining100_toolchain_frame_v1 as toolchain

PLAN_SHA = 'ded34f2e5ebca4530f85a2d726be09531d1e3fe101abc5571d471c9652037ca1'
PRODUCER_SHA = '1852e383b43603108164c4af5525afd8f4b6d0d233d0e562cec87645f4a9f011'


def expected_members(files, directories=()):
    result=set(directories)
    for path in files:
        p=Path(path);result.add(str(p))
        result.update(str(q)for q in p.parents if str(q)!='.')
    return result


def check_old_build_membership(snapshot,data,previous):
    for item in data['ancestor_builds']:
        build=Path(item['build'])
        files=[str(Path(p).relative_to(build))for p in previous['inputs']if Path(p).is_relative_to(build)]
        files += ['inputs.json',Path(item['result']).name,item['ledger_stem']+'-ledger.json']
        contract.require(set(snapshot.trees[str(build)])==expected_members(files),'unrecorded inherited build directory member')


def boundary(data,build,evidence_dir,plan):
    return {**toolchain.boundary(),'full_port_complete':False,'port_proof_acceptance':False,'historical_registry_identity_claimed':False,
        'historical_mathematical_compile_argv_recovered':False,'baseline_project_units_replayed_if_passed':342,
        'new_mathematical_units':100,'new_exact_exports':516,'source_contract_sha256':contract.CONTRACT_SHA,
        'plan_sha256':PLAN_SHA,'scope':contract.SCOPE,'prefix':data['prefix'],'static32_build':data['static32_build'],
        'build_dir':str(build),'evidence_dir':str(evidence_dir),
        'static32_result_sha256':data['pin_paths'][str(Path(data['static32_build'])/'static32-result.json')],
        'static32_ledger_sha256':data['pin_paths'][str(Path(data['static32_build'])/'static32-ledger.json')],
        'fresh_mathematical_compiler_opens':{r['unit']:r['opens']for r in data['sources']},
        'child_environment':contract.child_environment(data,build)}


def verify(build,evidence_dir):
    snapshot=Snapshot()
    snapshot.bind(build);snapshot.bind(evidence_dir)
    build=Path(build).resolve(strict=True);evidence_dir=Path(evidence_dir).resolve(strict=True)
    snapshot.file(__file__)
    plan=snapshot.json(contract.CLOUD/'remaining100-linux-plan-v3.json',PLAN_SHA)
    contract.require(plan['toolchain_frame']==toolchain.boundary(),'wrong selected toolchain frame binding')
    snapshot.file(contract.CLOUD/'rebuild_hol_remaining100_v3.py',PRODUCER_SHA)
    for path,digest in plan['source_and_helper_pins'].items():snapshot.file(path,digest)
    # Verify every imported local pure helper; no dynamic producer import or
    # producer-owned parser, recipe builder, callback, or acceptance function.
    for name in ('hol_remaining100_snapshot_v2.py','hol_remaining100_contract_v1.py',
                 'hol_remaining100_evidence_v3.py','hol_remaining100_toolchain_frame_v1.py','hol_export_ownership_v1.py'):
        path=contract.CLOUD/name
        contract.require(str(path)in plan['source_and_helper_pins'],'unbound imported pure helper')
        snapshot.file(path,plan['source_and_helper_pins'][str(path)])
    contract.require(str(build)==plan['build_dir'] and str(evidence_dir)==plan['evidence_dir'],'unreviewed completed generation paths')
    snapshot.tree(build);snapshot.tree(evidence_dir)
    data=contract.load_contract(snapshot)
    sources,expected=contract.source_contract(snapshot,data)
    previous,core,prior_summary=evidence.predecessor(snapshot,data)
    check_old_build_membership(snapshot,data,previous)
    result=snapshot.json(build/'remaining100-result.json')
    requiredboundary=boundary(data,build,evidence_dir,plan)
    for key,value in requiredboundary.items():
        contract.require(result.get(key)==value and type(result.get(key))is type(value),'wrong completed scope/boundary: '+key)
    contract.require(result.get('status')==contract.STATUS and 'exception'not in result,'generation failed')
    stage={r['compiled_filename']:Path(r['source'])for r in sources}
    stage.update({n:contract.CLOUD/n for n in contract.CONTROL_NAMES})
    base=toolchain.merge_inputs(previous['inputs'],prior_summary['toolchain_frame_inputs'])
    base.update({str(Path(p).resolve()):h for p,h in data['pin_paths'].items()})
    base.update({str(Path(p).resolve()):h for p,h in plan['source_and_helper_pins'].items()})
    base[str((contract.CLOUD/'rebuild_hol_remaining100_v3.py').resolve())]=PRODUCER_SHA
    base[str((contract.CLOUD/'remaining100-linux-plan-v3.json').resolve())]=PLAN_SHA
    for name,path in stage.items():
        digest=snapshot.file(path);snapshot.file(build/name,digest);base[str(build/name)]=digest
    initial=snapshot.json(build/'inputs.json')
    contract.require(same_json(initial,{**requiredboundary,'status':'not_passed','inputs':base,'commands':[]}), 'wrong initial immutable inventory/boundary')
    commands=contract.recipe(data,build,core)
    contract.require(commands==plan['recipe'] and len(result['commands'])==106,'wrong exact106 recipe')
    generated=[p for row in commands for p in row['outputs']]
    newfiles=list(stage)+[str(Path(p).relative_to(build))for p in generated]+['inputs.json','remaining100-result.json','remaining100-ledger.json']
    contract.require(set(snapshot.trees[str(build)])==expected_members(newfiles,['runtime-home','runtime-tmp']),'unexpected build/home/temp file or directory')
    growing=dict(base);receipts=[];samples=0;attempts=[]
    for entry,row in zip(result['commands'],commands):
        attempt=Path(entry['attempt'])
        contract.require(attempt.parent==evidence_dir and attempt not in attempts,'attempt outside selected evidence or repeated')
        attempts.append(attempt)
        receipt,n=evidence.verify_command(snapshot,entry,row,growing,build)
        growing.update(receipt['outputs']);receipts.append(receipt);samples+=n
    requiredevidence=expected_members([str(a.name+'/'+n)for a in attempts for n in ('request.json','admission.json','command.log','samples.jsonl','final-memory.json','receipt.json')])
    contract.require(set(snapshot.trees[str(evidence_dir)])==requiredevidence,'extra or missing command evidence member')
    contract.require(result['inputs']==growing and result['replay_attempt']==str(attempts[-1]) and result['objinfo_attempt']==str(attempts[-2]),'final artifact or runtime chain differs')
    # Explicit underlying binary pins include compiler, objinfo, runtime and
    # parser/preprocessor runtime. Env is also pinned via original lexical
    # path, canonical target, recorded wrapper identity and exact request argv.
    for tool in ('ocamlc','ocamlobjinfo','ocamlrun','camlp5r'):
        p=Path(data['prefix'])/'bin'/tool
        contract.require(str(p.resolve())in growing,'underlying selected tool unpinned')
        snapshot.file(p,growing[str(p.resolve())])
    prior=contract.read_prior(snapshot,Path(previous['replay_attempt'])/'command.log')
    ledger=contract.audit_log(snapshot,attempts[-1]/'command.log',expected,prior,requiredboundary['static32_ledger_sha256'])
    recorded=snapshot.json(build/'remaining100-ledger.json',result['ledger_sha256'])
    contract.require(same_json(recorded,ledger),'recorded theorem ledger differs from raw runtime')
    # No reads, callbacks, imports or lazy iterators after this final shared
    # observation. Report values below derive only from already retained data.
    bindings=snapshot.finish()
    return {'status':'actual_remaining100_exact516_exports_and_strict_chain_verified',
        'full_port_complete':False,'port_proof_acceptance':False,'historical_registry446_or_stage2_acceptance':False,
        'scope':contract.SCOPE,'new_source_count':100,'prospective_math_prefix_replayed':342,
        'new_command_count':len(receipts),'exact_closed_exports':len(ledger['exports']),
        'state_counts':{k:len(v)for k,v in ledger['terms'].items()},'new_definitions_observed':ledger['new_definitions_observed'],
        'registry_counts':{k:len(v)for k,v in ledger['state'].items()},
        'prior242_audit_lines_sha256':ledger['prior_audit_lines_sha256'],'prior242_audit_line_count':ledger['prior_audit_line_count'],
        'result_sha256':snapshot.files[str(build/'remaining100-result.json')],'ledger_sha256':result['ledger_sha256'],
        'producer_sha256':PRODUCER_SHA,'reviewer_sha256':snapshot.files[str(Path(__file__).absolute())],'plan_sha256':PLAN_SHA,
        'prior_chain':{k:v for k,v in prior_summary.items()if k!='toolchain_frame_inputs'},
        'selected_toolchain_frame_sha256':requiredboundary['selected_toolchain_frame_sha256'],
        'selected_toolchain_installation_inventory_sha256':requiredboundary['selected_toolchain_installation_inventory_sha256'],
        'new_resource_samples':samples,'terminal_observations':bindings,
        'all_new_receipt_hashes':[e['receipt_sha256']for e in result['commands']],
        'maximum_sampled_group_rss_bytes':max(r['sampled_peak_group_rss_bytes']for r in receipts),
        'minimum_effective_headroom_bytes':min(r['minimum_headroom_bytes']for r in receipts),
        'runtime_seconds':receipts[-1]['elapsed_seconds'],
        'runtime_scope':'Pinned exact env -i/OCaml/preprocessor command chain and recorded process-group samples; not independent tracing of every exec, unsampled peak, or resource reservation.',
        'source_scope':'100 unchanged selected sources; first96 filtered historical opens, last4 historical implicit/literal opens. No old CMI/CMO reuse for the100 new sources.'}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('build-dir','evidence','report'):parser.add_argument('--'+name,type=Path,required=True)
    args=parser.parse_args();sys.setrecursionlimit(10000)
    if args.report.exists():raise FileExistsError('fresh report path required')
    contract.require(absolute(args.report).is_relative_to(contract.CLOUD/'evidence'),'report must be outside proof/toolchain generations')
    report=verify(args.build_dir,args.evidence)
    with args.report.open('x')as stream:json.dump(report,stream,indent=2,sort_keys=True);stream.write('\n')
    print(json.dumps({k:report[k]for k in ('status','new_command_count','exact_closed_exports','state_counts','runtime_seconds')}))


if __name__=='__main__':main()
