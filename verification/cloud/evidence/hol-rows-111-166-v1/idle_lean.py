"""Validate the idle distribution cache against the original Lean archives.

The installer restores both roots from the verified local archives.
Only use outside proof, native and installation jobs.
"""
import fcntl
import json
from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
native = Path('/workspace/.proof-native/native-tools')
records = native / 'install-20261215T150639Z-4vbba1ak'
root = native / 'lean'
install = runpy.run_path(str(HERE.parents[1] / 'install-native-tools.py'))
sha = install['sha']


def main():
    if not __debug__ or sys.argv[1:] not in ([], ['--release']):
        raise ValueError("Run without optimization. The default is verification only.")
    with (native / 'install.lock').open('rb') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        assert root.resolve() == root and records.resolve() == records
        pins = install['PINS']
        assert [p['directory'] for p in pins] == [
            'lean-4.35.0-linux', 'lean-4.37.0-nightly-2026-10-20-linux']
        report = json.loads((records / 'receipt.json').read_bytes())
        assert report['cc_wrapper_sha256'] == sha(native / 'bin/cc')
        assert shutil.rmtree.avoids_symlink_attacks
        print('free before', shutil.disk_usage(root).free, flush=True)
        checked = []
        for pin in pins:
            name = pin['directory']
            dest = root / name
            archive = native / 'downloads' / (name + '.tar.zst')
            inv = records / (pin['key'] + '-inventory.json')
            old = report['distributions'][pin['key']]
            assert all(p.resolve() == p for p in (dest, archive, inv))
            assert str(dest) == old['path'] and archive.stat().st_size == pin['size']
            assert sha(archive) == old['archive_sha256'] == pin['sha256']
            assert sha(inv) == old['inventory_sha256']
            inventory = install['verify_extraction'](archive, root, name)
            assert inventory == json.loads(inv.read_bytes())
            assert len(inventory) == old['inventory_entries']
            print(name, len(inventory), pin['sha256'], old['inventory_sha256'], flush=True)
            checked.append((dest, archive, pin['sha256']))
        if sys.argv[1:]:
            for dest, archive, digest in checked:
                assert archive.resolve() == archive and sha(archive) == digest
                shutil.rmtree(dest)
                print('released', dest, flush=True)
        print('free after', shutil.disk_usage(root).free)


if __name__ == '__main__':
    main()
