"""Verify a batch of additional assumption queries against a fixed earlier roster.

Use only with matched compiler origins. A preview checks the exact source
commands and manifests. Finish requires the original monitored build,
the pinned full plan, every old and new result, and independent checks of
grouped reports. No partial results are accepted. No proof tools are run.
"""
from pathlib import Path

import rocq_joint_review as joint
from rocq_group_report import NAME, checked_report, report
from rocq_incremental import need
from rocq_plan_delta import digest, encode
from rocq_trailing_queries import QUERY, review


def source(name):
    need(NAME.fullmatch(name), 'invalid report name')
    return (joint.EVIDENCE.parents[2] / 'rocq' / (name + '.v')).read_bytes()


def terminal(raw):
    matches = list(QUERY.finditer(raw))
    need(len(matches) == raw.count(b'Print Assumptions') == 1 and
         matches[0].end() == len(raw), 'not one terminal assumption query')
    names = matches[0][1].decode().split()
    need(names and len(names) == len(set(names)) and all(
        q.startswith('ConLeche.') and q.count('.') == 3 and
        all(NAME.fullmatch(part) for part in q.split('.')) for q in names), 'wrong query names')
    return names


def summary(groups):
    flat = [name for names in groups.values() for name in names]
    files = {name.split('.')[1] for name in flat}
    need(groups and all(groups.values()) and len(flat) == len(set(flat)), 'overlapping groups')
    return dict(distinct_names=len(flat), distinct_files=len(files),
                groups={key:len(qs) for key,qs in groups.items()},
                group_sha256=digest(encode(groups)), recursive_kernel_checked=False, **joint.FLAGS)


def inherited(prior, get=source):
    joint.provisional(prior)
    groups, bundles = {}, {}
    need(prior['source_only'] is False and prior['recursive_kernel_checked'] is False
         and type(prior['closed_commands']) is int
         and prior['closed_commands'] == len(prior['groups'])
         and prior['groups'].keys() == prior['reports'].keys(), 'expected prior compiler coverage')
    for key in prior['groups']:
        raw = get(key)
        sha = digest(raw)
        record = prior['reports'][key]
        need(set(record) == {'source_sha256','receipt_sha256','log_sha256','timing'} and
             sha == record['source_sha256'], 'different inherited source ' + key)
        groups[key] = names = terminal(raw)
        pairs = {}
        for name in names:
            pairs.setdefault(name.split('.')[1], []).append(name)
        if set(pairs) != {key}:
            need(raw == report(pairs), 'changed grouped report ' + key)
            bundles[key] = dict(report=key, files=len(pairs), names=len(names),
                                report_sha256=sha, queries=pairs, **joint.FLAGS)
    need(all(prior[k] == value for k,value in summary(groups).items()), 'different prior roster')
    return groups, bundles


def additions(catalogue, manifest, direct, get=source):
    joint.provisional(catalogue, manifest)
    groups = catalogue['groups']
    need(len(set(direct)) == len(direct) and list(groups)[:len(direct)] == list(direct),
         'direct command order')
    extra = {key:groups[key] for key in direct}
    paired = {key:qs for key,qs in groups.items() if key not in direct}
    for key, names in groups.items():
        need(NAME.fullmatch(key) and names and
             all(q.startswith('ConLeche.' + key + '.' + key + '.') for q in names),
             'wrong proof module')
    name = manifest['report']
    raw = get(name)
    combined = [q for group in paired.values() for q in group]
    need(name not in groups and list(paired) == list(manifest['queries']) and
         paired == manifest['queries'] and manifest['files'] == len(paired) and
         manifest['names'] == len(combined) and raw == report(paired) and
         digest(raw) == manifest['report_sha256'], 'changed paired report')
    extra[name] = combined
    for key, names in extra.items():
        need(terminal(get(key)) == names, 'different command ' + key)
    need(summary(extra)['distinct_names'] == catalogue['new_queries'], 'wrong number of queries')
    return extra


def verify_record(name, key, expected, pin, bundle):
    checked = review(name, key, pin, [expected])
    need(checked['closed'] == 1, 'unclosed assumption report')
    if bundle is not None:
        record = checked_report(joint.BASE / name, bundle)
        need(record['closed'] is True and record['names'] == len(expected) and
             record['receipt_sha256'] == checked['receipt_sha256'] and
             record['command_log_sha256'] == checked['log_sha256'] and
             checked['timings'] == [record['timing']], 'independent report mismatch')
    fields = ('source_sha256','receipt_sha256','log_sha256')
    return dict({k:checked[k] for k in fields}, timing=checked['timings'][0])


def retained(prior, reports):
    need(all(reports.get(k) == v for k,v in prior['reports'].items()), 'prior reports changed')


def verify(prior, catalogue, manifest, direct, expected, build=None, selection=None):
    """Pass documents only after checking their pins. Expected is groups, sources, names, digest."""
    groups, bundles = inherited(prior)
    extra = additions(catalogue, manifest, direct)
    need(not groups.keys() & extra.keys(), 'overlapping commands')
    groups.update(extra)
    bundles[manifest['report']] = manifest
    scope = summary(groups)
    need((len(groups), scope['distinct_files'], scope['distinct_names'], scope['group_sha256'])
         == tuple(expected), 'expected roster')
    if build is None:
        need(selection is None, 'preview has no compiler selection')
        return dict(scope, source_only=True)
    # The wrapper chooses a single published build and pins its comparison.
    # A retry has distinct proof bodies but keeps the initial report roster.
    need(selection is not None and selection[0] == build, 'wrong compiler build')
    comparison = selection[1]
    joint.provisional(comparison)
    selected = joint.project([build])
    origin, = selected.info['origins']
    need(origin['name'] == build and origin['plan_sha256'] == comparison['matched_plan_sha256'] and
         origin['source_pins_sha256'] == comparison['matched_pins_sha256'], 'wrong plan or source pins')
    checked, _ = joint.compiler_pin(origin)
    plan = selected.plan
    need(checked['compile_only'] and plan['targets'] == catalogue['roots'] == comparison['roots'] and
         groups.keys() <= set(plan['targets']) and
         all(k in plan['modules'] for k in catalogue['groups']), 'wrong targets')
    for key in catalogue['groups']:
        need(digest(source(key)) == plan['modules'][key]['sha256'], 'different proof source ' + key)
    records = {k:verify_record(build, k, qs, plan['modules'][k]['sha256'], bundles.get(k))
               for k,qs in groups.items()}
    retained(prior, records)
    return dict(scope, source_only=False, build=build, result_sha256=checked['result'],
                closed_commands=len(records), reports=records)
