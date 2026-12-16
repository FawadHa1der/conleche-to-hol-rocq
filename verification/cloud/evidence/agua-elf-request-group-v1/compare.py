"""Verify one combined assumptions query against the eleven previous sources."""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parents[3]
sys.path.insert(0, str(here.parents[1]))
from rocq_plan_delta import unpack
from rocq_incremental import need

prior = 'ad29c4da313f659fb8b92ed173c4c4497b06266d'
base = (here.parent / 'agua-elf-print-request-v1/plan.json').read_bytes()


def read(path):
    return json.loads(path.read_bytes())


def selection(directory):
    return json.loads(unpack(base, read(directory / 'delta.json'))[0])


old = selection(here.parent / 'agua-elf-request-image-v1')
new = selection(here)
names = []
changed = []
report = 'AguaLELFRequestAssumptions'
need(new['targets'] == old['targets'] + [report], 'targets')
need(set(new['modules']) == set(old['modules']) | {report}, 'modules')
for n in old['order']:
    entry = old['modules'][n]
    current = new['modules'][n]
    if current == entry:
        continue
    path = entry['path']
    need(path == 'rocq/' + n + '.v', path)
    before = subprocess.check_output(['git', 'show', prior + ':' + path], cwd=root)
    after = (root / path).read_bytes()
    need(hashlib.sha256(before).hexdigest() == entry['sha256'], n)
    need(dict(entry, sha256=hashlib.sha256(after).hexdigest()) == current, n)
    need(before.startswith(after) and after.endswith(('End ' + n + '.\n').encode()), n)
    match = re.fullmatch(r'Print Assumptions\s+((?:\w+\.\w+\s*)+)\.\s*', before[len(after):].decode())
    need(match is not None, n)
    changed.append(n)
    names.extend(match[1].split())
need(len(changed) == 11 and len(names) == len(set(names)) == 21, 'counts')
entry = new['modules'][report]
data = (root / entry['path']).read_bytes()
need(hashlib.sha256(data).hexdigest() == entry['sha256'], report)
need(sorted(entry['imports']) == sorted(changed), 'imports')
command = data.decode().split('Print Assumptions')
need(len(command) == 2 and command[-1].split() == names[:-1] + [names[-1] + '.'], 'queries')
verdict = read(here.parent / 'agua-pending-verdict-v10/plan.json')
need(all(new['modules'][n] == v for n, v in verdict['modules'].items()), 'audit selection')
print('Original revision', prior)
print(len(changed), 'files with unchanged bodies,', len(names), 'identical ordered names')
print(len(verdict['modules']), 'unchanged verdict entries in', len(new['modules']), 'modules')
print('Static comparison only. full_port_complete=false')
