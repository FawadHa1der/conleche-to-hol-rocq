"""Reproduce the two proof-body substitutions before the first compiler run."""
import json
from pathlib import Path

from rocq_plan_delta import digest, unpack
from rocq_incremental import need

folder = Path(__file__).resolve().parent
rocq = folder.parents[3] / 'rocq'
base = (folder.parent/'agua-elf-request-rows-v1/plan.json').read_bytes()
via, _ = unpack(base, json.loads((folder.parent/'agua-output-report-v1/delta.json').read_bytes()))


def read(path):
    plan, pins = unpack(via, json.loads((path/'delta.json').read_bytes()))
    return json.loads(plan), json.loads(pins)


def block(source, bits):
    prefix = 'Local Lemma signed_payload' + bits + ' '
    need(source.count(prefix) == 1, 'payload lemma')
    return source.split(prefix)[1].split('Qed.')[0]


name = 'X64CapNumericSeries'
first, pins = read(folder/'initial')
final, new_pins = read(folder)
old = (folder/'series-initial.v.txt').read_bytes()
need(pins[name] == digest(old) == '40d0d492ddd543ecb1b10d76797fb45f62bc81f4d792c8457996b73dfcf722f4', 'first draft')
changed = old.decode()
template = (rocq / 'X64StoreNumericBytes.v').read_bytes()
need(digest(template) == pins['X64StoreNumericBytes'], 'template')
for bits in ('32', '64'):
    original = block(changed, bits)
    replacement = block(template.decode(), bits).replace('unsigned_payload xs', 'payload xs')
    need(original != replacement and original.split('Proof.')[0] == replacement.split('Proof.')[0]
         and changed.count(original) == 1, 'only proof changed')
    changed = changed.replace(original, replacement)
    print('signed_payload' + bits, 'same statement and checked threshold proof template')
need(digest(changed.encode()) == new_pins[name] != pins[name], 'unexpected proof')
need(changed.encode() == (rocq / (name + '.v')).read_bytes(), 'candidate')
first['modules'][name]['sha256'] = pins[name] = new_pins[name]
need(first == final and pins == new_pins, 'other change')
print('All other source pins and the complete dependency graph match')
print('Source comparison only. proof_acceptance=false full_port_complete=false')
