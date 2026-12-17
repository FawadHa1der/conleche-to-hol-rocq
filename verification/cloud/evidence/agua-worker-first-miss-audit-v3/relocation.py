"""Reproduce the sole identity change from the previous kernel request."""
from pathlib import Path
import json
import sys

here = Path(__file__).resolve().parent
old = here.parent / 'agua-worker-first-miss-audit-v2'
base = Path('/workspace/.proof-native')
sys.path.insert(0, str(here.parents[1]))
from rocq_joint_review import need, pinned, digest, encode

original = (old/'origins.json').read_bytes()
before = pinned(original, '5d2045f47baf2387c5e13abe2ada7d85414ac4b9966f3ca038215c9fb9c9d954')
now = pinned((here/'origins.json').read_bytes(), '1caf996fa467726b1babea12eeb417b952a14425470bd597c3557b4e8e438403')
need((old/'delta.json').read_bytes() == (here/'delta.json').read_bytes(), 'plan difference')
source = (base/old.name/'identity.json').read_bytes()
need(before['controls'][str(base/old.name/'identity.json')] == digest(source), 'old identity')
identity = json.loads(source)
need(len(identity['helper_snapshots']) == source.count(old.name.encode()) == 5,
     'unexpected relocation')
expected = source.replace(old.name.encode(), here.name.encode())
need(expected == encode(json.loads(expected)), 'noncanonical identity')
revised = json.loads(original.replace(old.name.encode(), here.name.encode()))
revised['controls'][str(base/here.name/'identity.json')] = digest(expected)
need(revised == now, 'changed input, origin, driver or helper')
print('Identical selection and controls after relocation of five helper paths')
print('Identity', digest(source), 'to', digest(expected))
print('No kernel result. full_port_complete=false')
