"""Measure Rocq's own command timings from the authenticated retry archive.

Generate an optional patch only for adjacent, individually qualified
reports at EOF. Never rewrite a working source or a build directory.
"""
import difflib
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import rocq_diagnostic_archive as retry

SINGLE = re.compile(rb'Print Assumptions ([A-Za-z][A-Za-z0-9_]*\.[A-Za-z][A-Za-z0-9_]*)\.\n')
GROUP = re.compile(rb'Print Assumptions\n((?:  [A-Za-z][A-Za-z0-9_]*\.[A-Za-z][A-Za-z0-9_]*\n?)+)\.\n')
TIMING = re.compile(rb'^Chars (\d+) - (\d+) \[Print~Assumptions[^\]]*\] ([0-9.]+) secs', re.M)


def proposal(source, spans):
    names = []
    start = spans[0][0]
    cursor = start
    for left, right in spans:
        match = SINGLE.match(source, cursor)
        retry.need(match and left == cursor and right == match.end() - 1, 'unexpected command range')
        names.append(match[1])
        cursor = match.end()
    retry.need(cursor == len(source) and len(names) >= 2, 'not a contiguous suffix')
    output = source[:start] + b'Print Assumptions\n  ' + b'\n  '.join(names) + b'.\n'
    checked = GROUP.fullmatch(output[start:])
    retry.need(checked and checked[1].split() == names, 'report list changed')
    return output, names


def main():
    meta = retry.parse((HERE / 'verify.json').read_bytes())
    base = HERE.parent / 'agua-pending-erec-suffix-v4/build.tar.gz'
    _, original = retry.read_base(retry.read_path(base, retry.V4))
    name, tree = retry.decode(original, retry.V4,
        retry.read_path(HERE / 'build.retry.xz', meta['archive_sha256']))
    retry.need(name == HERE.name, 'unexpected build')
    report = retry.validate(name, tree)
    retry.need(all(meta[k] == v for k, v in report.items()), 'retry summary mismatch')
    result = retry.parse(tree['result.json'].data)
    retry.need(result['status'] == 'compiled_diagnostic_not_kernel_checked', 'incomplete run')
    timings = []
    changes = {}
    patch = []
    for mod in result['compiled_modules']:
        marker = retry.parse(tree['compiled/' + mod + '.json'].data)
        folder = Path(marker['receipt']).parent.name
        receipt = retry.parse(tree['evidence/' + folder + '/receipt.json'].data)
        log = tree['evidence/' + folder + '/command.log'].data
        source = tree[mod + '.v'].data
        times = TIMING.findall(log)
        seconds = sum(float(s) for _, _, s in times)
        timings.append((receipt['elapsed_seconds'], len(times), seconds))
        if len(times) > 1 and seconds >= 30:
            updated, names = proposal(source, [(int(l), int(r)) for l,r,_ in times])
            key = 'rocq/' + mod + '.v'
            changes[mod] = dict(queries=[n.decode() for n in names],
                seconds=[float(s) for _, _, s in times],
                original_sha256=retry.digest(source), proposed_sha256=retry.digest(updated))
            patch.extend(difflib.unified_diff(source.decode().splitlines(True),
                updated.decode().splitlines(True), 'a/' + key, 'b/' + key, n=1))
    elapsed, queries, reported = map(sum, zip(*timings))
    print(json.dumps(dict(fresh_compiles=len(timings), compiler_seconds=round(elapsed, 3),
        assumption_reports=queries, report_seconds=round(reported, 3),
        percent_of_compiler_time=round(100 * reported / elapsed, 2), proposals=changes,
        proof_acceptance=False, full_port_complete=False), indent=2))
    proposal_bytes = ''.join(patch).encode()
    target = HERE / 'grouped-reports.patch'
    if target.exists():
        retry.need(target.read_bytes() == proposal_bytes, 'different proposal')
    else:
        with target.open('xb') as out:
            out.write(proposal_bytes)


if __name__ == '__main__':
    main()
