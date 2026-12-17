#!/usr/bin/env python3
"""Independent HOL review of the consecutive sources starting at row 568.

--offline checks original source bindings and independently renders the
observer, monitor and plan. Live checking requires original verified receipt
chains and checked-replay.json. This script never starts a proof process.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
sys.setrecursionlimit(10000)
HERE = Path(__file__).resolve().parent
CLOUD = (HERE.parents[1] if HERE.parent.name == 'evidence'
         else Path('/workspace/conleche-to-hol-rocq/verification/cloud'))
sys.path.insert(0, str(CLOUD))
sys.path.insert(0, str(HERE))
import hol_knot_extension as ext
import hol_irun_exit
import irun_review as controls
from irun_review import (AUDITOR, TERMINAL, FIRST, LAST, BASE, HEAD, PREVIOUS, after_counts,
                         digest, mathematical_review, raw_review, recipe, require, source_fixture)


# Fill these two values only after the actual LFP review has passed.
RESULT567 = '2b313825a8239a44d9a581de83a55e59905d23f9dd123d8629761f973fc0ea24'
REV567 = 'bd9530609e64ee04ceaa4f9867f06b79540296a1c689f21430f56ded7c591d7f'
NATIVE = Path('/workspace/.proof-native')
PRIOR = NATIVE / 'hol-rows-356-567-v2'
FOLDER = CLOUD / 'evidence' / PRIOR.name
OLD = FOLDER / 'component-review.json'
LFP_REVIEW = '2159954b05d659fdbbf15f5b0afdfaec7fad4222d337796207ba9bb93ddba94e'
DRIVER_TEMPLATE = '8fb4b90222126e62057afc7a769285a99a858f9f2c8706779438ea428e08cfa3'
CONTROL_SHA = 'ed9d2d4dbd9c588e609fcee26f6298378c3dc803e2aaba2f32269d850bab9bd2'
PARALLEL_SHA = '660522709059b1d6f20ecad7053bcee098923a872f2defff7e86ff02af1b5586'
MONITOR_SHA = '7a2589d49d9aef76c8e6c157a577be70db5328d5e4114834d74e2ef5dd6ddfb3'
DRIVER = CLOUD / 'hol_knot_irun.py'
MONITOR = CLOUD / 'hol_irun_exit.py'


def original_driver(result, review):
    """Rebuild the approved driver source with just the two pinned digests."""
    require((result is None and review is None) or
            all(type(h) is str and re.fullmatch('[a-f0-9]{64}', h) for h in (result, review)),
            'invalid or partial LFP pins')
    require(DRIVER.resolve(strict=True) == DRIVER, 'aliased IRUN driver')
    data = DRIVER.read_bytes()
    expected = data
    for name, pin in [('RESULT567', result), ('REV567', review)]:
        line = f'\n{name} = {pin!r}\n'.encode()
        require(expected.count(line) == 1, 'missing or changed '+name)
        expected = expected.replace(line, f'\n{name} = None\n'.encode())
    require(digest(expected) == DRIVER_TEMPLATE, 'unexpected IRUN driver change')
    return digest(data)


def prior_checker():
    """Load only the exact reviewed independent LFP checker."""
    path = FOLDER / 'review.py'
    controls.read(path, LFP_REVIEW)
    spec = importlib.util.spec_from_file_location('_lfp_checkpoint', path)
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    require(verifier.CLOUD == CLOUD and verifier.DRIVERS['linux_job_parallel.py'] == PARALLEL_SHA,
            'wrong inherited checker or supervisor')
    return verifier


def checker_pins():
    path = HERE / 'irun_review.py'
    require(Path(controls.__file__).resolve() == path and Path(hol_irun_exit.__file__).resolve() == MONITOR,
            'unexpected reviewer modules')
    controls.read(path, CONTROL_SHA)
    controls.read(MONITOR, MONITOR_SHA)
    return original_driver(RESULT567, REV567)


def predecessor(prev):
    """Require all six accepted predecessors and the latest authenticated replay."""
    require(RESULT567 is not None and REV567 is not None, 'row 567 still unverified')
    os.chdir(CLOUD.parents[1])
    record = prev.read(OLD, REV567)
    checked = prev.read(FOLDER / 'checked-replay.json', record['review_sha256'])
    prev.flags(record, checked)
    require(record['component_replay_accepted'] is True and record['previous_review_sha256'] == prev.REV355
            and record['mathematical_prefix_before'] == 696 and record['mathematical_prefix_after'] == 908
            and record['mathematical_sources_added'] == checked['sources'] == 212
            and record['registered_units_before'] == 805
            and record['registered_units_after'] == checked['registered_units'] == 1019
            and record['closed_exports'] == checked['exports'] == 810
            and record['declarations'] == checked['declarations'] == 107
            and record['bodies'] == dict(new_definition=78, new_recursive_definition=29)
            and record['new_type_operators'] == 1 and checked['new_types'] == {'source_lfp_datum': 0}
            and record['type_witnesses'] == checked['type_witnesses'] == 2
            and record['new_basic_definitions'] == checked['new_definitions'] == 109
            and record['new_constants'] == checked['new_constants'] == 111
            and record['preserved_axioms'] == 3 and record['preserved_rewrites'] == 34
            and record['snapshots'] == dict(NAT=list(prev.BASE), LFP=list(BASE))
            and record['checked_projections'] == prev.ACCESSORS
            and len(record['generated_type_renamings']) == checked['renamings']
            and record['source_changes'] == 0 and record['abbreviations'] == dict(
                snapshots=215, added=[], final_names=['nat_pin_set', 'source_promise_payload', 'string'],
                full_port_complete=False), 'incomplete LFP component review')
    require((record['first'], record['last']) == (checked['first'], checked['last']) == (356, 567)
            and checked['result_sha256'] == RESULT567 and checked['audit_reproduced'] is True
            and checked['plan_sha256'] == prev.PLAN567 and checked['commands'] == 194
            and all(record[k] == checked[k] for k in ('result_sha256', 'audit_sha256',
                         'plan_sha256', 'runtime_log_sha256', 'commands')), 'wrong row 567 replay')
    # Recheck the prior boot bytes, job schedule, full source inventory,
    # process exits, content maps and per-command policy under the pinned
    # v2 checker. Its 355 and 567 receipts have distinct runner identities.
    parent, log, log_hash = prev.predecessor()
    earlier = parent['baseline_units'] + parent['loaded_units']
    plan, files, units, opens, control = prev.recipe(earlier, 567)
    boot = controls.read(prev.PRIOR / ext.BOOT, prev.OLD_BOOT)
    files[ext.BOOT] = boot + control
    jobs = prev.schedule(parent, units, opens, PRIOR)
    inventory = prev.inventory(parent, log, log_hash, PRIOR, plan, files)
    replay, prior, audit, old_log = prev.verify_evidence(parent, earlier, PRIOR, plan, files, units,
                                                        jobs, inventory)
    require(replay == checked and len(jobs) == 194 and len(prior['inputs']) == record['command_inputs']
            and len(prior['baseline_units']) == 428 and len(prior['loaded_units']) == 591
            and prior['loaded_units'][-2:] == PREVIOUS and record['bootstrap_sha256'] == digest(files[ext.BOOT])
            and record['observer_sha256'] == prev.OBSERVER567
            and audit['abbreviations'] == record['abbreviations'], 'wrong LFP evidence')
    return prior, old_log, checked['runtime_log_sha256'], files[ext.BOOT]


def schedule(prior, units, opens, build):
    """Rebase the exact compiler argv. Group only adjacent equal templates."""
    old = prior['commands']
    def move(xs):
        return [str(x).replace(str(PRIOR), str(build)) for x in xs]
    def fixed(i):
        job = old[i]
        return job['label'], move(job['command']), set(move(job['outputs']))
    groups = []
    for u in units:
        prefix = move(old[-4 if u == TERMINAL else -5]['command'][:-4])
        if u not in (AUDITOR, TERMINAL):
            idx = prefix.index('-pp')
            prefix[idx:idx] = [a for name in opens[u] for a in ('-open', name)]
        if u in (AUDITOR, TERMINAL) or not groups or prefix != groups[-1][0] or len(groups[-1][1]) == 16:
            groups.append((prefix, []))
        groups[-1][1].append(u)
    jobs = [fixed(0)]
    for prefix, names in groups:
        label = 'compile_'+names[0]
        args = ['-c', *(u.lower()+'.ml' for u in names)]
        if len(names) == 1:
            args.extend(['-o', names[0].lower()+'.cmo'])
        else:
            label += '_through_'+names[-1]
        outputs = {str(build/(u.lower()+x)) for u in names for x in ('.cmi', '.cmo')}
        jobs.append((label, prefix+args, outputs))
    jobs.extend(map(fixed, [-3, -2, -1]))
    return jobs


def inventory(prev, prior, old_log, log_hash, build, plan, files, driver_hash):
    """Derive the next input set from the authenticated, complete row 567 map."""
    old = prior['inputs']
    expected = {}
    def put(path, h):
        require(expected.setdefault(str(path), h) == h, 'input conflict '+str(path))
    for path, h in old.items():
        k = Path(path)
        if k.parent != PRIOR:
            put(k, h)
        elif k.suffix == '.ml' and k.name != ext.BOOT:
            put(build/k.name, h)
    for i, u in enumerate(prior['loaded_units']):
        for suffix in ('.cmi', '.cmo'):
            f = u.lower()+suffix
            put(build/f, old[str(PRIOR/f)])
            if i >= 377:  # Only these 214 object pairs were first produced by LFP.
                put(PRIOR/f, old[str(PRIOR/f)])
    for k, h in plan['inputs'].items():
        put(k, h)
    for name, h in {**prev.DRIVERS, **controls.CHECKERS}.items():
        controls.read(CLOUD/name, h)
        put(CLOUD/name, h)
    put(DRIVER, driver_hash)
    put(MONITOR, MONITOR_SHA)
    put(PRIOR/'knot-result.json', RESULT567)
    put(PRIOR/'knot-audit.json', prior['audit_sha256'])
    put(old_log, log_hash)
    put(OLD, REV567)
    names = ['checked-replay.json', 'driver-start.json', 'driver-exit.json', 'launch-tool-return.json', 'driver.log']
    if (FOLDER/'terminal-tool-return.json').exists():
        names.append('terminal-tool-return.json')
    for name in names:
        p = FOLDER/name
        require(p.resolve(strict=True) == p, 'aliased LFP receipt')
        put(p, prev.sha(p))
    for name, data in files.items():
        put(build/name, digest(data))
    return expected


def verify_evidence(prev, prior, earlier, build, plan, files, units, jobs, expected):
    folder = CLOUD/'evidence'/build.name
    last = plan['last']
    checked = prev.read(folder/'checked-replay.json')
    result = prev.read(build/'knot-result.json', checked['result_sha256'])
    audit = prev.read(build/'knot-audit.json', checked['audit_sha256'])
    require(set(audit) == {'exports', 'declarations', 'renamings', 'witnesses', 'registrations',
                           'abbreviations', 'proof_acceptance', 'full_port_complete', 'ordinary_registrations',
                           'auxiliary_witnesses', 'combined_registrations'}, 'unknown IRUN audit fields')
    prev.flags(checked, result, audit, plan)
    origins = dict(prev.PRIOR_ORIGINS, knot355_result_sha256=prev.RESULT355, knot355_review_sha256=prev.REV355,
                   knot567_result_sha256=RESULT567, knot567_review_sha256=REV567)
    prev.exit_status(hol_irun_exit, ['verification/cloud/hol_knot_irun.py', '--build', str(build), *prev.THROUGH,
                    '--through355', str(prev.PRIOR), prev.RESULT355, '--through567', str(PRIOR), RESULT567,
                    '--review-sha256', REV567, '--last', str(last)], checked['result_sha256'])
    require(all((x['first'], x['last']) == (FIRST, last) and all(x[k] == h for k, h in origins.items())
                for x in (checked, result)) and result['status'] == 'knot_mathematical_replay_passed_pending_review'
            and 'exception' not in result and checked['audit_reproduced'] is True
            and checked['plan_sha256'] == digest(files['knot-plan.json'])
            and checked['audit_sha256'] == result['audit_sha256']
            and prior['stage3_review_sha256'] == result['stage3_review_sha256'], 'wrong IRUN replay')
    require(checked['sources'] == last-FIRST+1 and checked['registered_units'] == len(earlier)+len(units)
            and prior['baseline_units'] == result['baseline_units']
            and result['loaded_units'] == prior['loaded_units']+units, 'wrong source inventory')
    for name, data in files.items():
        require(not (build/name).is_symlink() and (build/name).read_bytes() == data, 'wrong staged file '+name)
    for want, job in zip(jobs, result['commands'], strict=True):
        require(want == (job['label'], job['command'], set(job['outputs']))
                and not expected.keys() & job['outputs'].keys(), 'wrong job '+want[0])
        expected.update(job['outputs'])
    require(expected == result['inputs'], 'unexpected replay input or output')
    # The imported checker uses its compiled-in serial SHA only for row
    # 355, and its pinned parallel SHA for both row 567 and this build.
    require(build != prev.PRIOR and all(e['runner_sha256'] == PARALLEL_SHA for e in result['commands']),
            'unexpected supervisor')
    log = prev.receipts(build, result, checked, len(jobs))
    return checked, result, audit, log


def review(last, version):
    require(type(last) is int and FIRST <= last <= LAST and type(version) is int and version >= 1,
            'invalid review selection')
    build = NATIVE / f'hol-rows-568-{last}-v{version}'
    folder = CLOUD/'evidence'/build.name
    require(HERE == folder, 'wrong evidence directory')
    driver_hash = checker_pins()
    prev = prior_checker()
    prior, old_log, log_hash, boot = predecessor(prev)
    earlier = prior['baseline_units']+prior['loaded_units']
    plan, files, units, opens, control = recipe(earlier, last)
    files[ext.BOOT] = boot + control
    jobs = schedule(prior, units, opens, build)
    require(last != LAST or len(jobs) == 139, 'changed complete schedule')
    expected = inventory(prev, prior, old_log, log_hash, build, plan, files, driver_hash)
    checked, result, audit, log = verify_evidence(prev, prior, earlier, build, plan, files, units, jobs, expected)
    middle, state, formulas = raw_review(old_log, log, earlier, units, audit, plan, prev.prior_equations)
    semantic = mathematical_review(middle, state, plan, audit, checked, formulas)
    return dict(first=FIRST, last=last, commands=len(jobs), previous_review_sha256=REV567,
                component_replay_accepted=True, mathematical_prefix_before=908,
                mathematical_sources_added=checked['sources'], mathematical_prefix_after=908+checked['sources'],
                closed_exports=checked['exports'], declarations=checked['declarations'],
                new_type_operators=len(checked['new_types']), type_witnesses=checked['type_witnesses'],
                registered_units_after=checked['registered_units'], registered_units_before=1019,
                new_constants=checked['new_constants'], new_basic_definitions=checked['new_definitions'],
                abbreviations=audit['abbreviations'], preserved_axioms=3, preserved_rewrites=34,
                snapshots=dict(LFP=BASE, IRUN=after_counts(plan)), source_changes=0,
                command_inputs=len(result['inputs']), **semantic, review_sha256=prev.sha(folder/'checked-replay.json'),
                result_sha256=checked['result_sha256'], runtime_log_sha256=checked['runtime_log_sha256'],
                audit_sha256=checked['audit_sha256'], plan_sha256=checked['plan_sha256'],
                bootstrap_sha256=digest(files[ext.BOOT]), observer_sha256=digest(files[AUDITOR.lower()+'.ml']),
                full_port_complete=False, proof_acceptance=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--last', type=int, default=LAST)
    parser.add_argument('--version', type=int, default=1)
    parser.add_argument('--offline', action='store_true')
    args = parser.parse_args()
    if args.offline:
        checker_pins()
        prior_checker()
        output = source_fixture(args.last)
    else:
        output = review(args.last, args.version)
    print(json.dumps(output, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
