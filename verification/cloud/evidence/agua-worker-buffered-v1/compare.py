"""Compare grouped queries to the original files, including their proof terms."""
from collections import Counter
from pathlib import Path
import json
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parents[1]))
from rocq_incremental import need
from rocq_plan_delta import unpack, digest

PRIOR = 'f0cd040f5fc2b493e3108c90b75f6ee0d0398f75'
BASE = (HERE.parent / 'agua-elf-request-rows-v1/plan.json').read_bytes()
REPORTS = ['AguaLPendingIwAssumptions', 'AguaLPendingGraphAssumptions', 'AguaLELFBufferedAssumptions']


def read(folder):
    return json.loads(unpack(BASE, json.loads((folder / 'delta.json').read_bytes()))[0])


def query(data):
    m = re.fullmatch(rb'\s*Print Assumptions\s+((?:\w+\.\w+\s*)+)\.\s*', data)
    need(m is not None, 'unexpected trailing command')
    return m[1].decode().split()


def main():
    before = {}
    old = {}
    originals = ["AguaLPendingIwLayout","AguaLPendingIwRecAgreement","AguaLPendingIwRecCalls","AguaLPendingIwRecDrivers","AguaLPendingIwRecFields","AguaLPendingIwRecFilter","AguaLPendingIwRecMap","AguaLPendingIwRecMiddle","AguaLPendingIwRecNfs","AguaLPendingIwRecRecord"]
    for batch in ('agua-workspace-calls-v1', 'x64-buffered-entry-v1'):
        folder = HERE.parent / batch
        plan = read(folder)
        for n, entry in plan['modules'].items():
            need(old.setdefault(n, entry) == entry, 'selection conflict at ' + n)
        for n in json.loads((folder / 'forecast.json').read_bytes())['pending']:
            if n.startswith('AguaLArena'):
                continue
            originals.append(n)
    for n in originals:
        path = 'rocq/' + n + '.v'
        original = subprocess.check_output(['git', 'show', PRIOR + ':' + path], cwd=ROOT)
        only_body = (ROOT / path).read_bytes()
        need(original.startswith(only_body), 'changed body ' + n)
        need(only_body.endswith(('End ' + n + '.\n').encode()), 'end ' + n)
        before[n] = query(original[len(only_body):])
        need(all(name.startswith(n + '.') for name in before[n]), 'namespace ' + n)
    plan = read(HERE)
    entries = plan['modules']
    need(set(old) <= set(entries), 'lost dependency')
    for n, entry in old.items():
        expected = entry
        if n in before:
            expected = dict(entry, sha256=digest((ROOT / entry['path']).read_bytes()))
        need(entries[n] == expected, 'dependency changed ' + n)
    names = []
    imported = []
    for report in REPORTS:
        entry = entries[report]
        data = (ROOT / entry['path']).read_bytes()
        need(digest(data) == entry['sha256'], 'report changed ' + report)
        m = re.fullmatch(rb'\(\*\*[^*]+\*\)\s*From ConLeche Require Import\s+([\w\s]+)\.(.*)', data, re.S)
        need(m is not None, 'report syntax ' + report)
        modules = m[1].decode().split()
        need(sorted(modules) == entry['imports'], 'imports ' + report)
        roots = query(m[2])
        need(roots == [name for n in modules for name in before[n]], 'query ' + report)
        names.extend(roots)
        imported.extend(modules)
        print(report, len(modules), 'files,', len(roots), 'names')
    need(Counter(imported) == Counter(before.keys()), 'module coverage')
    need(len(imported) == 78 and len(names) == len(set(names)) == 226, 'counts')
    print(len(old), 'modules in the union of both previous plans')
    print('78 original bodies unchanged, 226 names in three assumption reports')
    print('Source comparison only. full_port_complete=false')


if __name__ == '__main__':
    main()
