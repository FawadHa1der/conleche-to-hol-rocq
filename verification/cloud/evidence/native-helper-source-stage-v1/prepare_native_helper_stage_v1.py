#!/usr/bin/env python3
"""Read-only helper SOURCE-staging preflight; does not launch or write plans."""
import sys
sys.dont_write_bytecode=True
import argparse
import hashlib
from pathlib import Path
import types

PATH=Path(__file__).with_name('native_helper_stage_contract_v1.py')
# The externally hashed plan binds this loader and the exact contract bytes.
CONTRACT_SHA='84559942a3000d2c50d71c43147222d889b50e62601bfd291e2a104b894d7575'
raw=PATH.read_bytes()
if hashlib.sha256(raw).hexdigest()!=CONTRACT_SHA:raise RuntimeError('reviewed helper staging contract changed')
c=types.ModuleType('helper_staging_contract_coordinator');c.__file__=str(PATH)
exec(compile(raw,str(PATH),'exec'),c.__dict__)

def prepare(path,digest):
    c.r.reject_overrides(__import__('os').environ)
    plan,path=c.read_plan(path,digest)
    for name,value in c.inputs(plan,path,digest).items():c.r.verified_file(name,value)
    c.verify_git_tools(plan)
    run,evidence=c.validate_plan(plan,path,digest)
    c.r.safe(run);c.r.safe(evidence)
    c.require(not run.exists() and not evidence.exists(), 'fresh absent staging/evidence roots required')
    # No directory, plan, receipt or clone is created by this function.
    prerequisites=c.prerequisite_gate(plan)
    return {'schema':'native_helper_source_stage_preflight_v1','plan':str(path),'plan_sha256':digest,
            'prerequisites':prerequisites,'command_argv':c.runner_argv(plan,path,digest),
            'creates_outputs':False,'launches_processes_other_than_readonly_default_git_probes':False,
            'resource_caps_approved':False,'ready_for_execution':False,
            'helper_builds_started':False,'proof_acceptance':False,'full_port_complete':False}

def main():
    parser=argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('--plan',type=Path,required=True);parser.add_argument('--plan-sha256',required=True)
    args=parser.parse_args()
    print(__import__('json').dumps(prepare(args.plan,args.plan_sha256),indent=2,sort_keys=True))

if __name__=='__main__':main()
