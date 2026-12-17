"""Small, synthetic tests. No live attempt or compiler access."""
import gzip
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
import append_snapshot as recorder


def sample(i, pid=1):
    return (json.dumps(dict(elapsed_seconds=i, members=[
        dict(pid=pid, ppid=0, pgrp=1, rss_bytes=10*i, start_ticks=22)],
        memory=dict(utc=str(i), effective_headroom_bytes=100-i))) + '\n').encode()


class AppendTests(unittest.TestCase):
    def setUp(self):
        root = TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.live = Path(root.name) / 'attempt'
        self.out = Path(root.name) / 'saved'
        self.live.mkdir()
        self.out.mkdir()
        contents = {'request.json': b'{}', 'admission.json': b'{"ok":true}',
                    'command.log': b'Checking library: ConLeche.A\n', 'samples.jsonl': sample(1)}
        files = {}
        for name, data in contents.items():
            leaf = '000-' + name + '.gz'
            (self.live/name).write_bytes(data)
            (self.out/leaf).write_bytes(gzip.compress(data))
            files[name] = dict(bytes=len(data), sha256=hashlib.sha256(data).hexdigest(), new_chunk=leaf)
        self.request = files['request.json']['sha256']
        row = dict(attempt=self.live.name, files=files, samples=1,
                   recursive_kernel_checked=False, full_port_complete=False)
        (self.out/'index.jsonl').write_text(json.dumps(row)+'\n')
        self.more('samples.jsonl', sample(2))

    def more(self, name, data):
        with (self.live/name).open('ab') as out:
            out.write(data)

    def run_append(self):
        return recorder.append(self.out, self.live, self.request, {'A', 'B'})

    def reject(self):
        expected = {p.name: p.read_bytes() for p in self.out.iterdir()}
        with self.assertRaises(ValueError):
            self.run_append()
        self.assertEqual(expected, {p.name: p.read_bytes() for p in self.out.iterdir()})

    def test_complete_lines_and_two_appends(self):
        self.more('command.log', b'Checking library: ConLeche.B')
        self.more('samples.jsonl', sample(3)[:-1])
        saved = self.run_append()
        self.assertEqual((saved['samples'], saved['started']), (2, 1))
        self.assertNotIn('new_chunk', saved['files']['command.log'])
        for key in ('command.log', 'samples.jsonl'):
            self.more(key, b'\n')
        saved = self.run_append()
        self.assertEqual((saved['samples'], saved['started'], saved['last_started']), (3, 2, 'B'))
        self.assertEqual((saved['peak_rss'], saved['low_headroom']), (30, 97))
        for name in recorder.STREAMS:
            full = b''.join(gzip.decompress(p.read_bytes()) for p in sorted(self.out.glob('*-'+name+'.gz')))
            self.assertEqual(full, (self.live/name).read_bytes())
            self.assertEqual(saved['files'][name]['sha256'], hashlib.sha256(full).hexdigest())
        self.reject()

    def test_bad_request(self):
        self.request = '0'*64
        self.reject()

    def test_late_immutable_change(self):
        self.more('admission.json', b' ')
        self.reject()

    def test_changed_prefix(self):
        (self.live/'samples.jsonl').write_bytes(sample(1, 9) + sample(2))
        self.reject()

    def test_changed_chunk(self):
        (self.out/'000-command.log.gz').write_bytes(gzip.compress(b'changed\n'))
        self.reject()

    def test_unindexed_chunk(self):
        (self.out/'extra.gz').touch()
        self.reject()

    def test_duplicate_library(self):
        self.more('command.log', b'Checking library: ConLeche.A\n')
        self.reject()

    def test_unexpected_library(self):
        self.more('command.log', b'Checking library: ConLeche.Other\n')
        self.reject()

    def test_changed_leader(self):
        self.more('samples.jsonl', sample(3, 5))
        self.reject()

    def test_sample_order(self):
        self.more('samples.jsonl', sample(2))
        self.reject()

    def test_finished(self):
        (self.live/'receipt.json').touch()
        self.reject()


if __name__ == '__main__':
    unittest.main()
