"""Cross-check the combined selection against each original assumption command.

Use --preview for source coverage only. Use --finish NAME after the
incremental driver, archive and origin reviews, including for a retry.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from rocq_group_report import checked_report, report
from rocq_incremental import need
from rocq_joint_review import (BASE, EVIDENCE, FLAGS, compiler_pin, digest,
                               encode, pinned, project, provisional, read, sha)
from rocq_trailing_queries import QUERY, review

PINS = {
    "x64-rom-pair-report-v1/queries.json": "2a491bca7301f4beb9f19c39a5b4d76d61e4c1bd734dee5d7303b8e18a567c4a",
    "x64-rom-initial-source-v1/queries.json": "62d2d6b05ad38e17b3b68bd209145e53df42f4325b4e63dbb3ff5820b7b6be34",
    "x64-rom-front-audit-v1/queries.json": "2f17f237378cde430a6b1b248ea2fcb3f97a86d2f28f337bd134626776ba7c40",
    "x64-rom-check-return-v1/queries.json": "f665cf1eac9b4f7b8984d869372240bddcdca59882f4fad259dcf2fb30f4b070",
    "x64-rom-check-agreement-v1/queries.json": "ac23e93660c6ebe60c61c5cb7756d5f2c69a2364664a5f529144c5fdabe1be4b",
    "x64-rom-guard-prefix-v1/queries.json": "05c8d5882b258da3a2fc3b35bc894831acde843f6628ad57802f49d0eec50339",
    "x64-rom-store-prefix-v1/queries.json": "35cfb74fa1bf8fb5e82cfe235d2ec610a559c84fe73aa662f0e461a13bec9645",
    "x64-rom-check-a-prefix-v1/queries.json": "a7a0a157492cc1d5662ca4b9c0bb641b2a1b28d80379b6677d50e729eb36aae5",
    "agua-worker-rules-audit-v1/queries.json": "c4c3c83afee8196ccbc06e75ebb7ab0aff1ae38bf7a56a0063db9ad3fd938c94",
    "x64-rom-capacity-prefix-v1/queries.json": "46ab07939c061677f221a5a62e6223cce3ed4d8dbd4d204882b791873b019106",
    "agua-worker-rule-histories-v1/closed-queries.json": "e74bbecaed78f2e542aa17baa5017a2d05d4c63edaeec10b684252b9d22fb224",
    "agua-worker-rule-recursor-v1/comparison.json": "57e1fc64ca6d8bc536354e9503a93ce47fae7c4f2dc928fd3f1027e1e739a604"
}
WORKER = 'AguaLPendingRuleRecursor'
HISTORY = 'AguaLPendingRuleHistories'


def roster():
    bundles, groups = {}, {}
    for path, pin in PINS.items():
        record = pinned((EVIDENCE / path).read_bytes(), pin)
        provisional(record)
        if path.endswith('/queries.json'):
            name = record['report']
            source = (EVIDENCE.parents[2] / 'rocq' / (name + '.v')).read_bytes()
            need(name not in bundles and record['files'] == len(record['queries'])
                 and source == report(record['queries']) and digest(source) == record['report_sha256'],
                 'changed query group ' + name)
            bundles[name] = record
            queries = [q for row in record['queries'].values() for q in row]
            need(record['names'] == len(queries), 'inconsistent group size')
        elif path.endswith('/closed-queries.json'):
            name = HISTORY
            queries, = record['groups']
            need(len(queries) == 44 and record['module'] == name, 'history group')
        else:
            name = WORKER
            queries = record['queries']
            need(len(queries) == 36, 'recursor group')
        need(name not in groups, 'duplicate query source')
        groups[name] = queries
    return bundles, groups


def overview(groups):
    names = [name for members in groups.values() for name in members]
    files = {name.split('.')[1] for name in names}
    need(len(groups) == 12 and len(names) == len(set(names)) == 1505 and len(files) == 318,
         'unexpected or overlapping queries')
    return dict(distinct_names=len(names), distinct_files=len(files),
                groups={key:len(value) for key,value in groups.items()},
                group_sha256=digest(encode(groups)), recursive_kernel_checked=False, **FLAGS)


def run(name=None):
    bundles, groups = roster()
    summary = overview(groups)
    if name is None:
        for module, expected in groups.items():
            raw = (EVIDENCE.parents[2] / 'rocq' / (module + '.v')).read_bytes()
            matches = list(QUERY.finditer(raw))
            need(len(matches) == raw.count(b'Print Assumptions') == 1
                 and matches[0][1].decode().split() == expected and matches[0].end() == len(raw),
                 'query source ' + module)
        return dict(summary, source_only=True)
    selected = project([name])
    origin, = selected.info['origins']
    checked, _ = compiler_pin(origin)
    need(checked['compile_only'] and set(groups) <= set(selected.plan['targets']), 'driver or targets')
    build = BASE / name
    all_reports = {}
    for module, expected in groups.items():
        saved = review(name, module, selected.plan['modules'][module]['sha256'], [expected])
        need(saved['closed'] == 1, 'unclosed command')
        fields = ('source_sha256', 'receipt_sha256', 'log_sha256')
        if module in bundles:
            single = checked_report(build, bundles[module])
            need(single['closed'] is True and single['names'] == len(expected)
                 and single['receipt_sha256'] == saved['receipt_sha256']
                 and single['command_log_sha256'] == saved['log_sha256']
                 and single['timing'] == saved['timings'][0], 'independent report mismatch')
        if module == HISTORY:
            prior = read(EVIDENCE/'agua-worker-rule-histories-v1/closed-queries.json')
            need(prior == saved, 'history report changed')
        all_reports[module] = dict({k:saved[k] for k in fields}, timing=saved['timings'][0])
    return dict(summary, build=name, source_only=False, closed_commands=len(all_reports),
                result_sha256=checked['result'], reports=all_reports)


if __name__ == '__main__':
    need(sys.argv[1:] == ['--preview'] or (len(sys.argv) == 3 and sys.argv[1] == '--finish'),
         'expected --preview or --finish NAME')
    sys.stdout.buffer.write(encode(run(None if len(sys.argv) == 2 else sys.argv[2])))
