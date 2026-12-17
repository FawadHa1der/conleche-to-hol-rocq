#!/usr/bin/env python3
"""Independent check of the one staged repair for HOL rows 568 through 715.

The offline check reads the source catalogue, reviewed code and published
evidence only. The live review requires checked-replay.json and rechecks
the complete command chain and raw mathematical audit. Neither mode
launches the driver or prover.
"""
import argparse
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
CLOUD = HERE.parents[1]
REFERENCE = HERE.parent/'hol-rows-568-715-v1'
BUILD = Path('/workspace/.proof-native/hol-rows-568-715-v2')
ORIGINAL = BUILD.with_name(REFERENCE.name)
BASE_SHA = '5c8fb514948e6338eee3ba6d853fded2ced207e6613f1c11067b89fe1196fc29'
CONTROL_SHA = 'ed9d2d4dbd9c588e609fcee26f6298378c3dc803e2aaba2f32269d850bab9bd2'
CHECK_SHA = 'f45b284ebf3cc70282e489441b713a459692a84f2345ba4b67d469af1f417c13'
REQUEST_SHA = '4ca414674f13cc872c09d88905bdd2e40364faa042f148b9aa34030c6cea6cc5'
OLD_DRIVER = 'd73a6c7444dc1a5086583018bf79ab0f47652f45ad16e5b463ce992f588fb3f4'
DRIVER = CLOUD/'hol_knot_irun_retry.py'
MONITOR = CLOUD/'hol_irun_retry_exit.py'
TACTICS = CLOUD/'hol_irun_tactics.py'
EXTRA = {
    DRIVER: '695d3784ef24f3eb0618b5b8bee4e2288bb28ab8ddce7b63203b39ed287cc3ff',
    MONITOR: '9d3fcf2862ba0deab8373056f0a6ce8c3d98191c95fe634fde3fa999abb72583',
    TACTICS: '20fec4f1f0c58c65fc0b269d7b1cc09ef72cc2738edf5bba2c6b9ded67a79990',
}
NAME = 'source_fueled_run.ml'
SOURCE_SHA = 'df4b4ee197602b414e736aaeb400de4e681a57e99047f1b677a9f4f49486f3ea'
STAGED_SHA = '24a18914763baab9bb6846ab3d3150856d413f526ecbedb3f9fc3015a0fc031f'
CHANGES = ['SOURCE_FUELED_RUN_NIL','SOURCE_FUELED_RUN_CONS','SOURCE_FUELED_FIXED_FOLD']


def pinned(path, expected):
    raw = path.read_bytes()
    if path.resolve(strict=True) != path or hashlib.sha256(raw).hexdigest() != expected:
        raise ValueError('different reviewed input '+str(path))
    return raw


def load(name, path, expected):
    data = pinned(path, expected)
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    exec(compile(data, str(path), 'exec'), vars(module))
    return module


pinned(REFERENCE/'irun_review.py', CONTROL_SHA)
base = load('_original_irun_review', REFERENCE/'review.py', BASE_SHA)
change = load('_irun_repair', HERE/'hol_irun_repair_check.py', CHECK_SHA)
c, require = base.controls, base.require


def checker_pins():
    require(base.CLOUD == CLOUD and base.checker_pins() == OLD_DRIVER
            and base.HERE == REFERENCE and HERE == CLOUD/'evidence'/BUILD.name,
            'wrong review directory or original driver')
    for path, digest in EXTRA.items():
        pinned(path,digest)
    prior = pinned(base.MONITOR,base.MONITOR_SHA)
    require(pinned(MONITOR,EXTRA[MONITOR]) == prior.replace(b'hol_irun_exit.py',b'hol_irun_retry_exit.py')
            .replace(b'hol_knot_irun.py',b'hol_knot_irun_retry.py'), 'changed waitpid monitor')
    mod = load('_retry_monitor', MONITOR, EXTRA[MONITOR])
    require(mod.MONITOR == 'verification/cloud/'+MONITOR.name and
            mod.DRIVER == 'verification/cloud/'+DRIVER.name, 'wrong driver or monitor')
    pinned(CLOUD/'driver_exit.py',mod.BASE_HASH)
    return mod


def recipe(earlier):
    # The original reviewer authenticates all original sources, quotations,
    # registrations, visibility records and complete observer before staging.
    plan, files, units, opens, control = base.recipe(earlier, 715)
    staged = pinned(HERE/NAME, STAGED_SHA)
    details = change.inspect(files[NAME], staged, plan)
    require(details['changed_proofs'] == CHANGES and details['unit'] == c.UNIT
            and details['original_sha256'] == SOURCE_SHA and details['staged_sha256'] == STAGED_SHA
            and details['relation_sha256'] == c.RULE_SHA and details['statements_changed'] == 0,
            'wrong staged source or proof sites')
    c.relation_source(staged.decode('ascii'),plan)
    files[NAME] = staged
    return plan, files, units, opens, control


def summary():
    return dict(source_changes=1, changed_module=c.UNIT, tactic_changes=CHANGES,
                original_source_sha256=SOURCE_SHA, staged_source_sha256=STAGED_SHA)


def check_summary(checked):
    require(type(checked.get('source_changes')) is int and
            all(checked.get(k) == v for k,v in summary().items()), 'different staged repair summary')


def baseline():
    # The failed run grants no replay credit. Its pinned request provides
    # one extra comparison against our independently reconstructed inputs.
    request = json.loads(gzip.decompress(pinned(REFERENCE/'request.gz',REQUEST_SHA)))
    require(request['cwd'] == str(ORIGINAL) and request['runner_sha256'] == base.PARALLEL_SHA
            and request['full_port_complete'] is request['proof_acceptance'] is False
            and len(request['inputs']) == 6650 and request['expected_outputs'] == []
            and request['inputs'][str(ORIGINAL/NAME)] == SOURCE_SHA
            and request['inputs'][str(ORIGINAL/'knot-plan.json')] == c.PLAN_SHA
            and request['inputs'][str(base.DRIVER)] == OLD_DRIVER, 'different original request')
    return request


def inventory(expected,jobs):
    """Extend the authenticated inventory and compare with the v1 request.

    New compiler outputs are checked from the actual command receipts.
    All inherited and original inputs remain byte-identical.
    """
    request = baseline()
    def move(p):
        return p.replace(str(ORIGINAL),str(BUILD))
    runtime = [move(k) for k in request['command']]
    require(len(jobs) == 139 and jobs[-1] == ('ocamlrun',runtime,set()), 'different runtime request')
    outputs = [p for _,_,paths in jobs for p in paths]
    old = {move(k):h for k,h in request['inputs'].items()}
    generated = set(outputs)
    require(len(old) == 6650 and len(outputs) == len(generated) and generated <= old.keys()
            and str(BUILD/NAME) not in outputs, 'unexpected output roster')
    old[str(BUILD/NAME)] = STAGED_SHA
    require(expected == {k:v for k,v in old.items() if k not in generated}, 'different retry input map')
    extended = expected.copy()
    for path,pin in EXTRA.items():
        pinned(path,pin)
        require(str(path) not in old, 'duplicate retry control')
        extended[str(path)] = pin
    require(len(extended)+len(outputs) == 6653, 'different final inventory size')
    return extended


class RetryExit:
    """Keep the authenticated exit and receipt checks, using the new waitpid pair."""
    def __init__(self,prev,monitor):
        self.verifier, self.monitor = prev, monitor

    def __getattr__(self,key):
        return getattr(self.verifier,key)

    def exit_status(self,monitor,argv,digest):
        expected = ['verification/cloud/hol_knot_irun.py','--build',str(BUILD),*self.verifier.THROUGH,
                    '--through355',str(self.verifier.PRIOR),self.verifier.RESULT355,
                    '--through567',str(base.PRIOR),base.RESULT567,'--review-sha256',base.REV567,'--last','715']
        require(monitor is base.hol_irun_exit and argv == expected, 'different original launch')
        self.verifier.exit_status(self.monitor,[self.monitor.DRIVER,*argv[1:]],digest)


def offline():
    checker_pins()
    base.prior_checker()
    baseline()
    plan, files, units, opens, control = recipe(c.preview_prefix(715))
    preview = c.source_fixture(715)
    prior = pinned(REFERENCE/'offline.json','ccb050a131307aa7c70cdb1f5266663a42351984aac7bb47f4882231d89a9568')
    require(preview == json.loads(prior) and c.digest(files['knot-plan.json']) == preview['plan_sha256']
            and len(opens) == 148 and preview['expected_commands'] == 139, 'different offline plan')
    return dict(preview, **summary(), statements_changed=0, staged_source_bytes=sum(len(files[u.lower()+'.ml']) for u in opens))


def review():
    monitor = checker_pins()
    prev = base.prior_checker()
    prior, old_log, log_hash, boot = base.predecessor(prev)
    earlier = prior['baseline_units']+prior['loaded_units']
    plan, files, units, opens, control = recipe(earlier)
    files[base.ext.BOOT] = boot+control
    jobs = base.schedule(prior,units,opens,BUILD)
    expected = base.inventory(prev,prior,old_log,log_hash,BUILD,plan,files,OLD_DRIVER)
    checked, result, audit, log = base.verify_evidence(RetryExit(prev,monitor), prior, earlier,
                BUILD,plan,files,units,jobs,inventory(expected,jobs))
    check_summary(checked)
    middle,state,formulas = base.raw_review(old_log,log,earlier,units,audit,plan,prev.prior_equations)
    semantic = base.mathematical_review(middle,state,plan,audit,checked,formulas)
    return dict(first=568, last=715, commands=len(jobs), previous_review_sha256=base.REV567,
                component_replay_accepted=True, mathematical_prefix_before=908,
                mathematical_sources_added=checked['sources'], mathematical_prefix_after=908+checked['sources'],
                closed_exports=checked['exports'], declarations=checked['declarations'],
                new_type_operators=len(checked['new_types']), type_witnesses=checked['type_witnesses'],
                registered_units_after=checked['registered_units'], registered_units_before=1019,
                new_constants=checked['new_constants'], new_basic_definitions=checked['new_definitions'],
                abbreviations=audit['abbreviations'], preserved_axioms=3, preserved_rewrites=34,
                snapshots=dict(LFP=base.BASE, IRUN=base.after_counts(plan)), statements_changed=0, **summary(),
                command_inputs=len(result['inputs']), **semantic, review_sha256=prev.sha(HERE/'checked-replay.json'),
                result_sha256=checked['result_sha256'], runtime_log_sha256=checked['runtime_log_sha256'],
                audit_sha256=checked['audit_sha256'], plan_sha256=checked['plan_sha256'],
                bootstrap_sha256=c.digest(files[base.ext.BOOT]), observer_sha256=c.digest(files[c.AUDITOR.lower()+'.ml']),
                full_port_complete=False, proof_acceptance=False)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument('--last',type=int,choices=(715,),default=715)
    parser.add_argument('--version',type=int,choices=(2,),default=2)
    parser.add_argument('--offline',action='store_true')
    args = parser.parse_args(argv)
    print(json.dumps(offline() if args.offline else review(),sort_keys=True,indent=2))


if __name__ == '__main__':
    main()
