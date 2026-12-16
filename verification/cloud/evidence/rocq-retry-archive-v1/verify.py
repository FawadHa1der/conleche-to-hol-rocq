"""Verify the five compact diagnostic archives, optionally against local full builds."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
EV = HERE.parent
sys.path.insert(0, str(EV.parent))
import rocq_diagnostic_archive as arc


def verify(live=None, full=None):
    summary = json.loads((HERE / 'summary.json').read_bytes())
    base_path = EV / 'agua-pending-erec-suffix-v4/build.tar.gz'
    root, base = arc.read_base(arc.read_path(base_path, arc.V4))
    arc.need(root == base_path.parent.name and summary['base_sha256'] == arc.V4, 'base changed')
    arc.validate(root, base)
    rows = summary['retries']
    arc.need([row['build'] for row in rows] ==
             [f'agua-pending-erec-suffix-v{v}' for v in range(5, 10)], 'unexpected retry selection')
    for row in rows:
        name = row['build']
        directory = EV / name
        path = directory / 'build.retry.xz'
        with TemporaryDirectory() as scratch:
            report = arc.unpack(base, arc.V4, path, row['archive_sha256'], Path(scratch),
                                live / name if live else None)
            arc.need(report['build'] == name and all(v == row[k] for k, v in report.items()
                                                     if k != 'compared'), 'archive statistics differ')
            rebuilt = Path(scratch) / name
            tree = arc.scan(rebuilt)[0]
            result = json.loads(tree['result.json'].data)
            diagnostic = json.loads((directory / 'diagnostics.json').read_bytes())
            arc.need(len(result['compiled_modules']) == diagnostic['compiled'] and
                     len(result['reused_modules']) == diagnostic['reused'] and
                     set(result['blocked_modules']) == set(diagnostic['blocked_by']) and
                     {k: v['receipt_sha256'] for k, v in result['failed_modules'].items()} ==
                     diagnostic['failed'], 'diagnostic mismatch')
            if full:
                source = full / name / 'build.tar.gz'
                digest = (HERE / 'full-archives.sha256').read_text().splitlines()
                pins = {Path(p).parent.name: h for h, p in (line.split() for line in digest)}
                folder, old = arc.read_base(arc.read_path(source, pins[name]))
                arc.need(folder == name and tree.keys() == old.keys() and
                         all((item.data, item.mode) == (old[key].data, old[key].mode)
                             for key, item in tree.items()), 'full archive mismatch')
                arc.need(source.stat().st_size == row['prior_archive_bytes'], 'tar size mismatch')
            print(name, report['files'], 'files verified', flush=True)
    old_bytes = sum(row['prior_archive_bytes'] for row in rows)
    new_bytes = sum(row['archive_bytes'] for row in rows)
    arc.need((old_bytes, new_bytes, old_bytes - new_bytes) ==
             (summary['full_bytes'], summary['retry_bytes'], summary['saved_bytes']), 'size total mismatch')
    print(old_bytes, 'to', new_bytes, 'bytes')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--live', type=Path, help='parent directory of the live Linux builds')
    parser.add_argument('--full', type=Path, help='parent of the original five full archive directories')
    options = parser.parse_args()
    verify(options.live, options.full)
