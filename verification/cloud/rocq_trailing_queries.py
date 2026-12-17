"""Bind trailing Print Assumptions commands to a reviewed, timed compiler run.

Pass the ordered query groups from an independent source review. Run only
after origin verification. This check grants no recursive kernel credit.
"""
from pathlib import Path
import re

import rocq_joint_review as joint
from rocq_group_report import NAME
from rocq_incremental import need
from rocq_plan_delta import digest

QUERY = re.compile(rb'(?m)^Print Assumptions[ \n]+([A-Za-z0-9_. \n]+?)\.\n')
TIMING = re.compile(rb'Chars (\d+) - (\d+) \[Print~Assumptions~.*\] [0-9.]+ secs .*')
CLOSED = b'Closed under the global context'


def check_log(source, log, groups):
    """Require the closed answer and exact source range for each terminal query."""
    commands = list(QUERY.finditer(source))
    names = [q for group in groups for q in group]
    need(groups and all(groups) and len(set(names)) == len(names) and
         all(len(q.split('.')) >= 2 and all(NAME.fullmatch(part) for part in q.split('.'))
             for q in names), 'invalid query roster')
    need([c[1].decode().split() for c in commands] == groups and
         source.count(b'Print Assumptions') == len(groups) and
         source[commands[0].start():] == b''.join(c[0] for c in commands), 'different queries')
    lines = log.splitlines()
    count = len(commands)
    need(lines.count(CLOSED) == count and sum(b'[Print~Assumptions' in line for line in lines) == count
         and len(lines) >= 2*count and not any(
             line.startswith((b'Axioms:', b'Section Variables:', b'Error:')) for line in lines),
         'unexpected assumptions or log')
    timings = []
    for i, command in enumerate(commands):
        offset = len(lines)-2*(count-i)
        match = TIMING.fullmatch(lines[offset+1])
        need(lines[offset] == CLOSED and match and
             (int(match[1]), int(match[2])) == (command.start(), command.end()-1),
             'different answer or source range')
        timings.append(match[0].decode())
    return timings


def review(name, target, expected_sha256, groups):
    build = joint.BASE / joint.valid_name(name)
    need(NAME.fullmatch(target) and build.resolve(strict=True) == build, 'invalid build or target')
    source = target + '.v'
    obj = target + '.vo'
    data = (build / source).read_bytes()
    marker = joint.read(build / 'compiled' / (target + '.json'))
    need(marker['module'] == target and digest(data) == marker['source_sha256'] == expected_sha256
         and (Path('rocq') / source).read_bytes() == data
         and marker['object_sha256'] == joint.sha(build / obj), 'wrong compiler result')
    ref = marker.get('original_compile_receipt', marker)
    path = Path(ref['receipt'])
    need(path.resolve(strict=True) == path and path.name == 'receipt.json'
         and path.parents[2].parent == joint.BASE and path.parent.parent.name == 'evidence'
         and joint.sha(path) == ref['receipt_sha256'], 'different receipt')
    attempt = path.parents[2]
    receipt = joint.read(path)
    joint.provisional(marker, receipt)
    log = (path.parent / 'command.log').read_bytes()
    need(receipt['command'] == [str(joint.PREFIX / 'bin/coqc'), '-q', '-time', '-R', '.', 'ConLeche', source]
         and receipt['cwd'] == str(attempt)
         and receipt['inputs'][str(attempt / source)] == expected_sha256
         and receipt['outputs'] == {str(attempt / obj): marker['object_sha256']}
         and receipt['failure'] is None and receipt['exit_code'] == 0
         and receipt['status'] == 'command_passed_not_proof_accepted'
         and digest(log) == receipt['evidence_files']['command.log'], 'wrong compiler or log')
    timings = check_log(data, log, groups)
    return dict(module=target, groups=groups, closed=len(timings), timings=timings,
                source_sha256=expected_sha256, receipt_sha256=ref['receipt_sha256'],
                log_sha256=digest(log), **joint.FLAGS)
