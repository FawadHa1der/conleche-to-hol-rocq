"""Simulate two consecutive origin restores without writing to any live build."""
from contextlib import ExitStack
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import restore_rocq_origins as r


def trial():
    install = r.install_origins
    with TemporaryDirectory(prefix='trial-shared-', dir=r.BASE) as shared_tmp:
        shared_root = Path(shared_tmp)

        def temporary_install(stage, names, shared):
            # Publish only in the temporary root, with the same paths inside
            # the receipts as a real restore. Keep only the common folders
            # between trials, so both large trees need not fit on disk.
            with patch.object(r, 'BASE', shared_root):
                install(stage, names, shared)
                for name in names - shared:
                    (shared_root / name).rename(stage / (name + '.reviewed'))
                assert {p.name for p in shared_root.iterdir()} == shared

        for group, flag in [('main', '--continuation'), ('agua', '--linked')]:
            print('Restoring in temporary folders only', group, flag, flush=True)
            with ExitStack() as context:
                context.enter_context(patch.object(sys, 'argv', ['restore_rocq_origins.py', group, flag]))
                context.enter_context(patch.object(r, 'verify_inputs', checked(r.verify_inputs, temporary_install)))
                r.main()


def checked(verify, publish):
    def validate(stage, targets, snapshot, prefixes):
        verify(stage, targets, snapshot, prefixes)
        shared = {s[0] for s in r.special('main')}
        publish(stage, {p.name for p in stage.iterdir()}, shared)
    return validate


if __name__ == '__main__':
    trial()
