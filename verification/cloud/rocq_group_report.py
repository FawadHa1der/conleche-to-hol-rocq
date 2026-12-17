"""Verify a single assumption report for every named theorem in a source selection.

Compare with the frozen pre-grouping plan. The proof files may change only
by moving their final Print Assumptions commands into the new report.
Explicitly preserved dependencies retain their entire original source,
including any separate assumption checks. Their hashes are verified too.
The existing targets remain roots. The report adds one target and must
compile successfully before the selection can be used.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess

import rocq_joint_review as joint
from rocq_dependencies import uncomment
from rocq_incremental import CLOUD, closure, need
from rocq_plan_delta import digest

ROOT = CLOUD.parents[1]
NAME = re.compile(r'[A-Za-z][A-Za-z0-9_]*')
QUERY = 'Print Assumptions '


def split_query(module, raw):
    """Accept only the exact, unambiguous trailing command of a module."""
    need(NAME.fullmatch(module) and raw.count(QUERY.encode()) == 1, 'unexpected query ' + module)
    prefix, query = raw.split(QUERY.encode())
    need(prefix.endswith(b'\n'), 'nonfinal command')
    need(prefix.rstrip().endswith(('End ' + module + '.').encode())
         and uncomment(prefix.decode()).count('Module ' + module + '.') == 1, 'wrong scope ' + module)
    need(re.fullmatch(rb'[A-Za-z0-9_. \n]+\.\n', query), 'unexpected command ' + module)
    names = query[:-2].decode().split()
    need(names and len(set(names)) == len(names), 'missing or duplicate name')
    qualified = []
    for name in names:
        owner, _, leaf = name.partition('.')
        need(module == owner and NAME.fullmatch(leaf), 'ambiguous name ' + name)
        qualified.append('ConLeche.' + module + '.' + name)
    return prefix, qualified


def report(entries):
    need(entries and all(names for names in entries.values()), 'empty report')
    for module, names in entries.items():
        need(NAME.fullmatch(module) and len(names) == len(set(names)) and all(
             name.startswith('ConLeche.' + module + '.' + module + '.') and
             name.count('.') == 3 and NAME.fullmatch(name.rsplit('.', 1)[1]) for name in names),
             'inconsistent report names')
    return ("""(** One assumption traversal for the whole selection. The report
    must print a closed context before any kernel review. *)
From ConLeche Require Import """ + '\n  '.join(entries) + '.\n\n' + QUERY + '\n  '.join(
        name for names in entries.values() for name in names) + '.\n').encode()


def verify(previous, origin, head, target, stage=False, preserve=()):
    need(re.fullmatch('[0-9a-f]{40}', head) and NAME.fullmatch(target), 'invalid commit or target')
    old = joint.project([previous]).plan
    prior = joint.project([origin]).plan
    modules = old['modules']
    need(all(modules[k] == entry for k, entry in prior['modules'].items() if k in modules),
         'compiler source disagreement')
    new = [n for n in old['order'] if n not in prior['modules']]
    need(target not in modules and set(new) <= closure(modules, old['targets']), 'wrong extension')
    untouched = set(preserve)
    need(len(untouched) == len(preserve) and untouched <= set(new), 'invalid preserved dependencies')
    names, prefixes, retained = {}, {}, {}
    for module in new:
        row = modules[module]
        relative = 'rocq/' + module + '.v'
        need(NAME.fullmatch(module) and row['path'] == relative, 'non-local source')
        raw = subprocess.check_output(['git', 'show', head + ':' + relative], cwd=ROOT)
        need(digest(raw) == row['sha256'], 'unmatched source: ' + module)
        path = ROOT / relative
        if module in untouched:
            need(not path.is_symlink() and path.read_bytes() == raw, 'preserved source changed: ' + module)
            retained[module] = row['sha256']
            continue
        prefix, names[module] = split_query(module, raw)
        need(not path.is_symlink() and path.read_bytes() == (raw if stage else prefix),
             'proof prefix changed: ' + module)
        prefixes[path] = prefix
    expected = report(names)
    destination = ROOT / 'rocq' / (target + '.v')
    if stage:
        with destination.open('xb') as out:
            out.write(expected)
        for path, prefix in prefixes.items():
            path.write_bytes(prefix)
    need(not destination.is_symlink() and destination.read_bytes() == expected and
         all(path.read_bytes() == expected for path, expected in prefixes.items()), 'report mismatch')
    return dict(previous=previous, origin=origin, commit=head, report=target, files=len(names),
                **({'preserved': retained} if retained else {}),
                names=sum(map(len, names.values())), queries=names, report_sha256=digest(expected),
                proof_acceptance=False, full_port_complete=False)


def closed_context(log):
    """Accept one unambiguous, closed grouped context in the timed report log."""
    lines = log.decode('utf-8').splitlines()
    # coqc -time emits a truncated (pretty-printed) command. Its source
    # is authenticated separately using the entire input file.
    hits = [i for i, line in enumerate(lines) if line == 'Closed under the global context']
    need(len(hits) == 1 and hits[0] == len(lines) - 2 and
         re.fullmatch(r'Chars \d+ - \d+ \[Print~Assumptions~.*\] [0-9.]+ secs .*', lines[-1])
         and not any(line.startswith(('Axioms:', 'Section Variables:', 'Error:')) for line in lines),
         'missing or open assumption report')
    return lines[-1]


def checked_report(build, record):
    """Join the exact query to its original successful compiler command after origin review."""
    target = record['report']
    need(NAME.fullmatch(target) and build.resolve() == build and build.parent == joint.BASE, 'wrong report')
    joint.provisional(record)
    expected = report(record['queries'])
    source = target + '.v'
    marker = joint.read(build / 'compiled' / (target + '.json'))
    need(marker['module'] == target and marker['source_sha256'] == record['report_sha256'] == digest(expected)
         and (build / source).read_bytes() == (ROOT / 'rocq' / source).read_bytes() == expected
         and set(marker['dependencies']) == set(record['queries'])
         and marker['object_sha256'] == joint.sha(build / (target + '.vo')), 'wrong report marker')
    ref = marker.get('original_compile_receipt', marker)
    path = Path(ref['receipt'])
    need(path.resolve(strict=True) == path and path.name == 'receipt.json'
         and path.parents[2].parent == joint.BASE and joint.sha(path) == ref['receipt_sha256'],
         'changed receipt')
    attempt = path.parents[2]
    receipt = joint.read(path)
    joint.provisional(marker, receipt)
    log = path.parent / 'command.log'
    need(receipt['command'] == [str(joint.PREFIX / 'bin/coqc'), '-q', '-time', '-R', '.', 'ConLeche', source]
         and receipt['cwd'] == str(attempt)
         and receipt['inputs'][str(attempt / source)] == digest(expected)
         and receipt['outputs'] == {str(attempt / (target + '.vo')): marker['object_sha256']}
         and receipt['failure'] is None and receipt['exit_code'] == 0
         and receipt['status'] == 'command_passed_not_proof_accepted'
         and joint.sha(log) == receipt['evidence_files']['command.log'], 'wrong compiler or log')
    need(record['files'] == len(record['queries']) and
         record['names'] == sum(map(len, record['queries'].values())), 'incorrect coverage')
    return dict(report=target, files=record['files'], names=record['names'], receipt_sha256=ref['receipt_sha256'],
                command_log_sha256=joint.sha(log), closed=True, timing=closed_context(log.read_bytes()),
                **joint.FLAGS)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for key in ('previous', 'origin', 'head', 'target'):
        parser.add_argument(key)
    parser.add_argument('--preserve', action='append', default=[], metavar='MODULE',
                        help='verify an unchanged dependency, retaining all of its commands')
    parser.add_argument('--stage', action='store_true', help='apply to pristine uncompiled drafts')
    print(json.dumps(verify(**vars(parser.parse_args())), indent=2))
