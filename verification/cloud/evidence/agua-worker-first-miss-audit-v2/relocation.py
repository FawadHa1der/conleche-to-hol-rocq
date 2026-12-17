"""Reproduce the expected relocation and driver change from the previous kernel request."""
from pathlib import Path
import json
import sys

here = Path(__file__).resolve().parent
old = here.parent / 'agua-worker-first-miss-audit-v1'
base = Path('/workspace/.proof-native')
sys.path.insert(0, str(here.parents[1]))
from rocq_joint_review import need, pinned, digest, encode

original = (old/'origins.json').read_bytes()
before = pinned(original, '44545982250a52006e951a21c6fb17b187cd6522861eda88f27b251af8cc281c')
now = pinned((here/'origins.json').read_bytes(), '5d2045f47baf2387c5e13abe2ada7d85414ac4b9966f3ca038215c9fb9c9d954')
need((old/'delta.json').read_bytes() == (here/'delta.json').read_bytes(), 'plan difference')
source = (base/old.name/'identity.json').read_bytes()
need(before['controls'][str(base/old.name/'identity.json')] == digest(source), 'old identity')
identity = json.loads(source)
need(len(identity['helper_snapshots']) == source.count(old.name.encode()) == 5,
     'unexpected relocation')
expected = source.replace(old.name.encode(), here.name.encode())
driver = 'rocq_incremental.py'
previous = (base/old.name/'controls'/driver).read_bytes()
prior_sha = digest(previous)
live_sha = digest((here.parents[1]/driver).read_bytes())
need(live_sha == 'f7f102e4d39376ac680e416a74a839960db9b78cdb090521f8d7055d98e59b62'
     and identity['driver_sha256'] == identity['helpers'][str(here.parents[1]/driver)]
     == identity['helper_snapshots'][str(base/old.name/'controls'/driver)]
     == prior_sha == before['controls'][str(base/old.name/'controls'/driver)]
     and expected.count(prior_sha.encode()) == 3, 'driver pins')
expected = expected.replace(prior_sha.encode(), live_sha.encode())
need(expected == encode(json.loads(expected)), 'noncanonical identity')
revised = json.loads(original.replace(old.name.encode(), here.name.encode()))
revised['controls'][str(base/here.name/'identity.json')] = digest(expected)
revised['controls'][str(base/here.name/'controls'/driver)] = live_sha
need(revised == now, 'changed input, origin, driver or helper')
print('Identical inputs, origins and limits after five path relocations and driver update')
print('Driver', prior_sha, 'to', live_sha)
print('Identity', digest(source), 'to', digest(expected))
print('No kernel result. full_port_complete=false')
