"""Trial the 12 startup builds against the existing Linux parents.

Run from the checkout with the original parent directories in place.
No proof programs are executed and no restored object is published.
This checks compact restores, parent marker joins and startup plan deltas.
The full --startup trial additionally reconstructs older receipt inputs.
"""
import json
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import restore_rocq_origins as origins
import rocq_diagnostic_archive as retry


def main():
    ev, base = origins.EV, origins.BASE
    old, tree = retry.read_base(retry.read_path(
        ev / 'agua-pending-erec-suffix-v4/build.tar.gz', retry.V4))
    retry.validate(old, tree)
    with tempfile.TemporaryDirectory(dir=base, prefix='startup-check-') as tmp:
        stage = Path(tmp)
        for key, pin in origins.startup_archives().items():
            name, kind = key.split('/')
            if kind == 'build.retry.xz':
                item = retry.unpack(tree, retry.V4, ev / key, pin, destination=stage)
                origins.check(item['build'] == name and item['restored'], key)
                print(name, item['new'], 'fresh compiles')
            else:
                origins.unpack(stage, name, name, [ev / key], pin)
        # Only copy immutable metadata for parents outside the startup group.
        for name in origins.STARTUP_BASE:
            (stage / name / 'compiled').mkdir(parents=True)
            shutil.copyfile(base / name / 'identity.json', stage / name / 'identity.json')
        for name, parents in origins.STARTUP_PARENTS.items():
            result = json.loads((stage / name / 'result.json').read_bytes())
            for module in result['reused_modules']:
                marker = origins.driver_marker(stage / name, module)
                parent = Path(marker['origin_marker']['path']).parents[1].name
                origins.check(parent in parents, 'unexpected origin')
                if parent in origins.STARTUP_BASE:
                    key = Path(parent, 'compiled', module + '.json')
                    if not (stage / key).exists():
                        shutil.copyfile(base / key, stage / key)
        origins.startup_inputs(stage)
    print('Private trial only. No live origin directory changed. full_port_complete=false')


if __name__ == '__main__':
    main()
