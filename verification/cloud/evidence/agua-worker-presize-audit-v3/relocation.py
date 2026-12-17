"""Reproduce the sole identity change from the previous kernel request."""
from pathlib import Path
import json
import sys

here = Path(__file__).resolve().parent
old = here.parent / 'agua-worker-presize-audit-v2'
base = Path('/workspace/.proof-native')
sys.path.insert(0, str(here.parents[1]))
from rocq_joint_review import need, pinned, digest, encode

original = (old/'origins.json').read_bytes()
before = pinned(original, '3075e42c85b2b875b5ca90db94394030010dbd39f65d0dc2489011d3e6ae5022')
now = pinned((here/'origins.json').read_bytes(), '6961cbd4d113d37e0e61f0301e8469b4dd3709d8782418d61e515addcfb82db9')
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
