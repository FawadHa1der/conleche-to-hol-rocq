"""Offline patch lineage and page boundary arithmetic. No proof execution."""
import hashlib
import json
import lzma
import subprocess
from pathlib import Path

here = Path(__file__).resolve().parent
stages = ['agua-open-workers-draft-v1', 'agua-open-install-draft-v1', here.name]
patches = []
previous = None
changed = set()
for stage in stages:
    folder = here.parent / stage
    meta = json.loads((folder / 'draft.json').read_bytes())
    patch = lzma.decompress((folder / 'pending.patch.xz').read_bytes())
    digest = hashlib.sha256(patch).hexdigest()
    assert digest == meta['patch_sha256']
    assert not meta['proof_acceptance'] and not meta['full_port_complete']
    if previous:
        assert (meta['depends_on'], meta['prior_patch_sha256']) == previous
    previous = stage, digest
    patches.append(patch)
    changed.update(meta['sources'])
    print(stage, len(meta['sources']), digest)

# Check in a detached index of source blobs at the reviewed base. This
# still works when the active tree has gone on to the next revision.
import os
import tempfile
with tempfile.TemporaryDirectory() as tmp:
    env = dict(os.environ, GIT_INDEX_FILE=str(Path(tmp) / 'index'))
    def git(*args, data=None):
        return subprocess.check_output(['git', *args], env=env, cwd=here.parents[3], input=data)
    git('read-tree', meta['base'])
    git('apply', '--cached', '--check', '--whitespace=error', '-', data=b''.join(patches))
    print('combined patch applies', len(changed), 'distinct sources')

page = 4096
region = 6253472382992
def ceil(x):
    return ((x + page - 1) // page) * page

cases = 0
for residue in range(page):
    start = 2642696 + 4194304 + residue
    near = ceil(start)
    for n in [0, 1, 2, page-1, page, page+1, 2**40+residue]:
        far = ceil(near + region + n)
        assert 0 <= far - (start + region + n) <= 8190
        if residue == 0 and n == 2:
            assert far == 6253479227392
        for ptr in [start, near, near+region-1, near+region, near+region+1]:
            base = near if near + region <= ptr else far
            assert base % page == 0 and start <= base <= far
            assert base+region <= ptr or ptr+n <= base
            cases += 1
print(cases, 'concrete boundary cases')
print('proof_acceptance=false full_port_complete=false')
