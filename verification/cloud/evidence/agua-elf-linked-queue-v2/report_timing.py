"""Summarize real -time reports for the fresh, successful compiles only."""
from decimal import Decimal
import hashlib
import json
from pathlib import Path
import re
import sys


def digest(data):
    return hashlib.sha256(data).hexdigest()


def checked(path, expected):
    data = path.read_bytes()
    if digest(data) != expected:
        raise RuntimeError('changed receipt input ' + str(path))
    return data


def query_times(log, source):
    times = []
    for m in re.finditer(rb'^Chars (\d+) - (\d+) \[Print~Assumptions[^\n]*?\] ([0-9.]+) secs ', log, re.M):
        start, end = int(m[1]), int(m[2])
        if not re.match(rb'Print\s+Assumptions\b', source[start:end]):
            raise RuntimeError('unexpected source span')
        times.append(Decimal(m[3].decode()))
    return times


def report(build):
    result = json.loads((build/'result.json').read_bytes())
    if not result['compile_only'] or result['recursive_kernel_checked'] or result['proof_acceptance']:
        raise RuntimeError('expected a compiler diagnostic')
    rows = []
    for name in result['compiled_modules']:
        marker = json.loads((build/'compiled'/(name+'.json')).read_bytes())
        origin = Path(marker['receipt'])
        record = json.loads(checked(origin, marker['receipt_sha256']))
        if (record['status'] != 'command_passed_not_proof_accepted' or
                '-time' not in record['command'] or record['command'][-1] != name+'.v' or
                record['cwd'] != str(build) or origin.parents[2] != build):
            raise RuntimeError('unexpected command ' + name)
        source = build/(name+'.v')
        data = checked(source, record['inputs'][str(source)])
        log = checked(origin.with_name('command.log'), record['evidence_files']['command.log'])
        times = query_times(log, data)
        rows.append(dict(module=name, timed_reports=len(times), seconds=float(sum(times)),
                         elapsed_seconds=record['elapsed_seconds']))
    multiple = [row for row in rows if row['timed_reports'] > 1]
    return dict(scope='Timed Print Assumptions commands in successful fresh compiles. Rounded Rocq timings.',
                fresh=len(rows), elapsed_seconds=round(sum(row['elapsed_seconds'] for row in rows),3),
                timed_reports=sum(row['timed_reports'] for row in rows),
                report_seconds=round(sum(row['seconds'] for row in rows),3),
                files_with_multiple_reports=len(multiple),
                seconds_in_those_reports=round(sum(row['seconds'] for row in multiple),3),
                most_seconds=sorted(rows,key=lambda row:-row['seconds'])[:12],
                proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    print(json.dumps(report(Path(sys.argv[1]).resolve(strict=True)), indent=2))
