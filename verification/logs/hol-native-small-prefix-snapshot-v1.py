"""Snapshot exact fallback inputs only; never links, compiles, or loads them."""
from pathlib import Path
import hashlib
import io
import json
import subprocess
import tarfile

R = Path('/work/port')
L = R/'verification/logs'
inventory = L/'hol-native-small-prefix-inventory-v1.json'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert sha(inventory) == 'a006d01292df3afcbda9925a9e421a523239a220137ac5dd3b90b3ab5320d5da'
d = json.loads(inventory.read_text())
paths = {}
for key in ['original_archives_and_objects', 'original_source_snapshots']:
    for p, e in d[key].items():
        assert sha(p) == e['sha256']
        paths[p] = dict(sha256=e['sha256'], role=key)
O = Path('/usr/lib/aarch64-linux-gnu/ocaml/5.4.1')
H = Path('/usr/share/hol-light')
B = Path('/tmp/conleche-field-debug')
Z = Path(subprocess.check_output(['ocamlfind','query','zarith'],text=True).strip())
more = [H/'bignum.cmi',H/'hol_loader.cmi',H/'hol_fast.cmi',B/'debug_field.cmi',
        O/'stdlib.cmi',O/'unix/unix.cmi',O/'dynlink/dynlink.cmi',Z/'z.cmi',
        H/'bignum_zarith.ml']
for p in more:
    assert p.is_file(), str(p)
    paths[str(p)] = dict(sha256=sha(p), role='additional original interface/source, newly inventoried')
tar = Path('/tmp/conleche-hol-small-prefix-v1.tar')
assert not tar.exists()
with tarfile.open(tar,'x') as tf:
    for p, e in paths.items():
        data = Path(p).read_bytes()
        assert hashlib.sha256(data).hexdigest() == e['sha256']
        name = p.lstrip('/')
        ti = tarfile.TarInfo(name)
        ti.size = len(data)
        ti.mode = 0o644
        tf.addfile(ti,io.BytesIO(data))
        e['archive_member'] = name
        e['bytes'] = len(data)
out = L/'hol-native-small-prefix-snapshot-v1.json'
assert not out.exists()
out.write_text(json.dumps(dict(status='preserved_only_no_link_or_execution',
    inventory_sha256=sha(inventory), files=paths, tar=str(tar),tar_sha256=sha(tar),
    provenance_limit=d['provenance_limit'], linked_unit_count=d['closure_size'],
    old_kernel_implementation_identity_claimed=False,
    proof_or_compiler_launched=False),indent=2)+'\n')
print(json.dumps(dict(manifest=str(out),sha256=sha(out),tar_sha256=sha(tar),
    files=len(paths),bytes=sum(e['bytes'] for e in paths.values()))))
