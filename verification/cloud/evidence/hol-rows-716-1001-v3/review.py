#!/usr/bin/env python3
"""Independent HOL review of the consecutive sources starting at row 716.

--offline checks original source bindings and independently renders the
observer, monitor and plan. Live checking requires original verified receipt
chains and checked-replay.json. This script never starts a proof process.
"""
import argparse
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
import hol_decoder_retry_exit
import decoder_review as controls
from decoder_review import (AUDITOR, TERMINAL, FIRST, LAST, BASE, LFP_BASE, PREVIOUS, after_counts,
                            digest, mathematical_review, raw_review, recipe, require, source_fixture)


# Fill these two values only after the actual IRUN review has passed.
RESULT715 = '2ccf0a4f2f74b9090a6226f0c29f436783bd02f9f6f00b2618803b7ff1c8713c'
REV715 = '63b7bbe877f962a1d72dd51b24a21e44045aa7696b6378b01c8829295a800697'
NATIVE = Path('/workspace/.proof-native')
PRIOR = NATIVE / 'hol-rows-568-715-v3'
FOLDER = CLOUD / 'evidence' / PRIOR.name
OLD = FOLDER / 'component-review.json'
IRUN_REVIEW = '1ecc70b1f9fe1ad7236893b09bd7f82145f04633aec84c75bf2e6694c4c5f729'
DRIVER_TEMPLATE = 'c4210da62811c46c19b356b56480dafe12be7fd6c14dd8c2e5459afb45a3a5f1'
ORIGINAL = {
    CLOUD / 'hol_knot_decoder_schedule.py': '092980faa6496e92084ab258b332ac06883974f7a12ea6736442a4895a127248',
    CLOUD / 'hol_decoder_schedule_exit.py': '4d7407d6d735b17c9f9236ff80a3a95b93a1d138c4516e6e89c74cf513121560',
    CLOUD / 'hol_decoder_fresh.py': controls.FRESH_SHA,
    CLOUD / 'hol_knot_decoder.py': 'b87eed4e0c7618983fc8272d46570e468e1dcb45dd50f42c98fdf1b5fd8ab514',
    CLOUD / 'hol_decoder_exit.py': 'b228e28e2ebafa5e020b11f3d174f12514974658bd4a56f7a09b40fcb567963d',
}
CONTROL_SHA = 'fe78326b355a97b3717628180bbdfbb6cba967960809820d10838a430ed312d9'
PARALLEL_SHA = '660522709059b1d6f20ecad7053bcee098923a872f2defff7e86ff02af1b5586'
MONITOR_SHA = '244b2c19d83751d1f9475c4220ab525e6426c42e8ddbc1cccf8d422906f125af'
SCHEDULED = CLOUD / 'hol_knot_decoder_schedule.py'
DRIVER = CLOUD / 'hol_knot_decoder_retry.py'
DRIVER_SHA = '3a5cfa8d846fc7f586376c98a5a08267dfccf21458a0a982f061e3f4be450195'
IRUN_DRIVER = 'd73a6c7444dc1a5086583018bf79ab0f47652f45ad16e5b463ce992f588fb3f4'
SEGMENT_SHA = '9d379e3792d00aba42e255bde89074c8d43fbd9fe09969520e7e6e2b20d61eb3'
SEGMENT = CLOUD / 'hol_knot_decoder_segment.py'
MONITOR = CLOUD / 'hol_decoder_retry_exit.py'


def original_driver(result, review):
    """Rebuild the approved driver source with just the two pinned digests."""
    require((result is None and review is None) or
            all(type(h) is str and re.fullmatch('[a-f0-9]{64}', h) for h in (result, review)),
            'invalid or partial IRUN pins')
    require(SCHEDULED.resolve(strict=True) == SCHEDULED, 'aliased decoder driver')
    data = SCHEDULED.read_bytes()
    expected = data
    for name, pin in [('RESULT715', result), ('REV715', review)]:
        line = f'\n{name} = {pin!r}\n'.encode()
        require(expected.count(line) == 1, 'missing or changed '+name)
        expected = expected.replace(line, f'\n{name} = None\n'.encode())
    require(digest(expected) == DRIVER_TEMPLATE, 'unexpected decoder driver change')
    return digest(data)


def prior_checker():
    """Load only the exact reviewed independent IRUN checker."""
    path = FOLDER / 'review.py'
    data = controls.read(path, IRUN_REVIEW)
    spec = importlib.util.spec_from_file_location('_irun_checkpoint', path)
    verifier = importlib.util.module_from_spec(spec)
    exec(compile(data, str(path), 'exec'), vars(verifier))
    verifier.checker_pins()
    prev = verifier.base
    require(verifier.CLOUD == CLOUD and verifier.BUILD == PRIOR and prev.PARALLEL_SHA == PARALLEL_SHA
            and verifier.retry.OLD_DRIVER == IRUN_DRIVER and verifier.DEFERRED == tuple(controls.DEFERRED) and prev.PRIOR.name == 'hol-rows-356-567-v2'
            and prev.controls.BASE == LFP_BASE and prev.HEAD == 'source_fueledRun',
            'wrong inherited checker or supervisor')
    return verifier


def checker_pins():
    path = HERE / 'decoder_review.py'
    require(Path(controls.__file__).resolve() == path and Path(hol_decoder_retry_exit.__file__).resolve() == MONITOR,
            'unexpected reviewer modules')
    controls.read(path, CONTROL_SHA)
    controls.read(MONITOR, MONITOR_SHA)
    controls.read(SEGMENT, SEGMENT_SHA)
    for name,pin in ORIGINAL.items():
        controls.read(name,pin)
    require(original_driver(RESULT715, REV715) == ORIGINAL[SCHEDULED], 'different scheduled driver')
    return digest(controls.read(DRIVER, DRIVER_SHA))


def check_previous(scheduled, record, checked, audit):
    """Cross-check the ordinary and inductive results against the first seven steps."""
    prev = scheduled.base
    scheduled.check_summary(record)
    scheduled.check_summary(checked)
    require(type(record['statements_changed']) is int and record['statements_changed'] == 0
            and type(record['command_inputs']) is int and record['command_inputs'] == 6643,
            'wrong IRUN retry scope or input count')
    require(record['component_replay_accepted'] is True and record['previous_review_sha256'] == prev.REV567
            and record['mathematical_prefix_before'] == 908 and record['mathematical_prefix_after'] == 943
            and record['mathematical_sources_after'] == 1052
            and record['mathematical_sources_added'] == checked['sources'] == 144
            and record['registered_units_before'] == 1019
            and record['registered_units_after'] == checked['registered_units'] == 1165
            and record['closed_exports'] == checked['exports'] == 447
            and record['declarations'] == checked['declarations'] == 42
            and record['bodies'] == dict(new_definition=39, new_recursive_definition=3)
            and record['new_type_operators'] == 0 and checked['new_types'] == {}
            and record['type_witnesses'] == checked['type_witnesses'] == 0
            and record['inductive_relations'] == checked['inductive_relations'] == [prev.HEAD]
            and record['relation_witnesses'] == checked['relation_witnesses'] == 3
            and record['new_basic_definitions'] == checked['new_definitions'] == 43
            and record['new_constants'] == checked['new_constants'] == 43
            and record['preserved_axioms'] == 3 and record['preserved_rewrites'] == 34
            and record['snapshots'] == dict(LFP=list(LFP_BASE), IRUN=list(BASE))
            and len(record['generated_type_renamings']) == checked['renamings']
            and record['abbreviations'] == audit['abbreviations'] == dict(
                snapshots=147, added=[], final_names=['nat_pin_set', 'source_promise_payload', 'string'],
                full_port_complete=False), 'incomplete IRUN component review')
    require((record['first'], record['last']) == (checked['first'], checked['last']) == (568, 715)
            and checked['result_sha256'] == RESULT715 and checked['audit_reproduced'] is True
            and checked['plan_sha256'] == scheduled.PLAN_SHA and checked['commands'] == 139
            and all(record[k] == checked[k] for k in ('result_sha256', 'audit_sha256',
                         'plan_sha256', 'runtime_log_sha256', 'commands')), 'wrong row 715 replay')
    proofs = audit['auxiliary_witnesses']
    require(set(proofs) == set(prev.controls.WITNESSES) and record['relation_witness_sha256'] ==
            {key: digest(bytes.fromhex(value)) for key, value in proofs.items()}, 'changed relation witnesses')


def predecessor(scheduled, lfp):
    """Authenticate the exact v3 driver, staged source, receipts and relation audit."""
    require(all(type(h) is str and re.fullmatch('[a-f0-9]{64}', h) for h in (RESULT715, REV715)),
            'row 715 still unverified')
    require(scheduled.BUILD == PRIOR, 'wrong scheduled IRUN build')
    prev = scheduled.base
    os.chdir(CLOUD.parents[1])
    record = lfp.read(OLD, REV715)
    checked = lfp.read(FOLDER / 'checked-replay.json', record['review_sha256'])
    lfp.flags(record, checked)
    parent, log, log_hash, boot = prev.predecessor(lfp)
    earlier = parent['baseline_units'] + parent['loaded_units']
    plan, files, units, opens, control = scheduled.recipe(earlier)
    files[ext.BOOT] = boot + control
    jobs = prev.schedule(parent, units, opens, PRIOR)
    expected = prev.inventory(lfp, parent, log, log_hash, PRIOR, plan, files, IRUN_DRIVER)
    replay, prior, audit, old_log = scheduled.verify_evidence(lfp, scheduled.checker_pins(), parent, earlier,
                    plan, files, units, jobs, scheduled.inventory(expected, jobs))
    check_previous(scheduled, record, checked, audit)
    require(replay == checked and len(jobs) == 139 and len(prior['inputs']) == record['command_inputs']
            and len(prior['baseline_units']) == 428 and len(prior['loaded_units']) == 737
            and prior['loaded_units'][-2:] == PREVIOUS and record['bootstrap_sha256'] == digest(files[ext.BOOT])
            and record['observer_sha256'] == scheduled.OBSERVER_SHA, 'wrong IRUN evidence')

    def verify_formulas(before, after, rows):
        values = prev.mathematical_review(before, after, plan, audit, checked, rows)
        require(all(record[key] == value for key, value in values.items()), 'different IRUN semantics')
        return controls.order_constant(audit, after)
    return prior, old_log, checked['runtime_log_sha256'], files[ext.BOOT], verify_formulas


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


def inventory(scheduled, lfp, prior, old_log, log_hash, build, plan, files, driver_hash):
    """Derive the next input set from the authenticated, complete row 715 map."""
    prev, retry = scheduled.base, scheduled.retry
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
            if i >= 591:  # Only these 146 object pairs were first produced by IRUN.
                put(PRIOR/f, old[str(PRIOR/f)])
    for k, h in plan['inputs'].items():
        put(k, h)
    for name, h in {**lfp.DRIVERS, **controls.CHECKERS}.items():
        controls.read(CLOUD/name, h)
        put(CLOUD/name, h)
    put(prev.DRIVER, IRUN_DRIVER)
    put(prev.MONITOR, prev.MONITOR_SHA)
    # Both original driver pairs and all scheduled retry controls remain inputs. The
    # inherited staged copy carries the repair. The source pin stays original.
    for path, pin in {**retry.EXTRA, **scheduled.ADDED}.items():
        controls.read(path, pin)
        require(old.get(str(path)) == pin, 'missing or changed retry control')
        put(path, pin)
    require(expected.get(str(build/retry.NAME)) == retry.STAGED_SHA
            and expected.get(str(CLOUD.parents[1]/'hol-light'/retry.NAME)) == retry.SOURCE_SHA,
            'wrong inherited IRUN source pair')
    for path,pin in ORIGINAL.items():
        controls.read(path,pin)
        put(path,pin)
    require(all(str(build/(u.lower()+ext)) not in expected for u in controls.DEFERRED.values()
                for ext in ('.ml','.cmi','.cmo')), 'staged deferred source or object')
    put(SEGMENT, SEGMENT_SHA)
    put(DRIVER, driver_hash)
    put(MONITOR, MONITOR_SHA)
    put(PRIOR/'knot-result.json', RESULT715)
    put(PRIOR/'knot-audit.json', prior['audit_sha256'])
    put(old_log, log_hash)
    put(OLD, REV715)
    names = ['checked-replay.json', 'driver-start.json', 'driver-exit.json', 'launch-tool-return.json', 'driver.log']
    if (FOLDER/'terminal-tool-return.json').exists():
        names.append('terminal-tool-return.json')
    for name in names:
        p = FOLDER/name
        require(p.resolve(strict=True) == p, 'aliased IRUN receipt')
        put(p, lfp.sha(p))
    for name, data in files.items():
        put(build/name, digest(data))
    return expected


def verify_evidence(prev, lfp, prior, earlier, build, plan, files, units, jobs, expected):
    folder = CLOUD/'evidence'/build.name
    last = plan['last']
    checked = lfp.read(folder/'checked-replay.json')
    require(checked['deferred_orders'] == list(controls.DEFERRED)
            and all(type(n) is int for n in checked['deferred_orders'])
            and type(checked['contiguous_through']) is int and checked['contiguous_through'] == 602,
            'wrong decoder source coverage')
    result = lfp.read(build/'knot-result.json', checked['result_sha256'])
    audit = lfp.read(build/'knot-audit.json', checked['audit_sha256'])
    require(set(audit) == {'exports', 'declarations', 'renamings', 'witnesses', 'registrations',
                           'abbreviations', 'proof_acceptance', 'full_port_complete',
                           'auxiliary_witnesses', 'combined_registrations'}, 'unknown decoder audit fields')
    lfp.flags(checked, result, audit, plan)
    origins = dict(lfp.PRIOR_ORIGINS, knot355_result_sha256=lfp.RESULT355, knot355_review_sha256=lfp.REV355,
                   knot567_result_sha256=prev.RESULT567, knot567_review_sha256=prev.REV567,
                   knot715_result_sha256=RESULT715, knot715_review_sha256=REV715)
    lfp.exit_status(hol_decoder_retry_exit, ['verification/cloud/hol_knot_decoder_retry.py', '--build', str(build), *lfp.THROUGH,
                    '--through355', str(lfp.PRIOR), lfp.RESULT355, '--through567', str(prev.PRIOR),
                    prev.RESULT567, '--through715', str(PRIOR), RESULT715,
                    '--review-sha256', REV715, '--last', str(last)], checked['result_sha256'])
    require(all((x['first'], x['last']) == (FIRST, last) and all(x[k] == h for k, h in origins.items())
                for x in (checked, result)) and result['status'] == 'knot_mathematical_replay_passed_pending_review'
            and 'exception' not in result and checked['audit_reproduced'] is True
            and checked['plan_sha256'] == digest(files['knot-plan.json'])
            and checked['audit_sha256'] == result['audit_sha256']
            and prior['stage3_review_sha256'] == result['stage3_review_sha256'], 'wrong decoder replay')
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
    # 355, and its pinned parallel SHA for all later parallel builds.
    require(build != lfp.PRIOR and all(e['runner_sha256'] == PARALLEL_SHA for e in result['commands']),
            'unexpected supervisor')
    log = lfp.receipts(build, result, checked, len(jobs))
    return checked, result, audit, log


def review(last, version):
    require(type(last) is int and last == LAST and type(version) is int and version == 3,
            'invalid review selection')
    build = NATIVE / f'hol-rows-716-{last}-v{version}'
    folder = CLOUD/'evidence'/build.name
    require(HERE == folder, 'wrong evidence directory')
    driver_hash = checker_pins()
    scheduled = prior_checker()
    prev = scheduled.base
    lfp = prev.prior_checker()
    prior, old_log, log_hash, boot, verify_prior = predecessor(scheduled, lfp)
    earlier = prior['baseline_units']+prior['loaded_units']
    plan, files, units, opens, control = recipe(earlier, last)
    files[ext.BOOT] = boot + control
    jobs = schedule(prior, units, opens, build)
    require(last != LAST or len(jobs) == 284, 'changed complete schedule')
    expected = inventory(scheduled, lfp, prior, old_log, log_hash, build, plan, files, driver_hash)
    checked, result, audit, log = verify_evidence(prev, lfp, prior, earlier, build, plan, files, units, jobs, expected)
    middle, state, formulas, less = raw_review(old_log, log, earlier, units, audit, plan,
                                              lfp.prior_equations, verify_prior)
    semantic = mathematical_review(middle, state, plan, audit, checked, formulas, less)
    return dict(first=FIRST, last=last, commands=len(jobs), previous_review_sha256=REV715,
                component_replay_accepted=True, mathematical_prefix_before=943, mathematical_prefix_after=943,
                mathematical_sources_before=1052, mathematical_sources_added=checked['sources'],
                mathematical_sources_after=1052+checked['sources'], deferred_orders=list(controls.DEFERRED),
                contiguous_through=602,
                closed_exports=checked['exports'], declarations=checked['declarations'],
                new_type_operators=len(checked['new_types']), type_witnesses=checked['type_witnesses'],
                registered_units_after=checked['registered_units'], registered_units_before=1165,
                new_constants=checked['new_constants'], new_basic_definitions=checked['new_definitions'],
                abbreviations=audit['abbreviations'], preserved_axioms=3, preserved_rewrites=34,
                snapshots=dict(IRUN=BASE, DECODER=after_counts(plan)), source_changes=0,
                command_inputs=len(result['inputs']), **semantic, review_sha256=lfp.sha(folder/'checked-replay.json'),
                result_sha256=checked['result_sha256'], runtime_log_sha256=checked['runtime_log_sha256'],
                audit_sha256=checked['audit_sha256'], plan_sha256=checked['plan_sha256'],
                bootstrap_sha256=digest(files[ext.BOOT]), observer_sha256=digest(files[AUDITOR.lower()+'.ml']),
                full_port_complete=False, proof_acceptance=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--last', type=int, default=LAST)
    parser.add_argument('--version', type=int, choices=(3,), default=3)
    parser.add_argument('--offline', action='store_true')
    args = parser.parse_args()
    if args.offline:
        checker_pins()
        prior_checker().base.prior_checker()
        output = source_fixture(args.last)
    else:
        output = review(args.last, args.version)
    print(json.dumps(output, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
