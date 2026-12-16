"""Exercise a running compiler log without launching compilers."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import rocq_save_batch as batch


class Follow(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.build = Path(tmp.name)
        self.dest = self.build / 'evidence'
        self.dest.mkdir()
        self.order = list('ABCDE')
        self.lines = [f'{i}/5 {x}: compiled\n' for i,x in enumerate(self.order, 1)]
        self.lines[1] = '2/5 B: reused_successful_linux_compile\n'
        (self.build / 'source-plan.json').write_text('{}')
        (self.build / 'coqdep.json').write_text(json.dumps(dict(order=self.order)))

    def collect(self, lines):
        (self.dest / 'driver.log').write_text(''.join(lines))
        with patch.object(batch, 'save') as save:
            last = batch.follow(self.build, self.dest, 2)
            return last, [c.args[1:3] for c in save.call_args_list]

    def test_complete_and_remainder(self):
        self.assertEqual(self.collect(self.lines), (5, [(1,2), (3,4), (5,5)]))

    def test_started_line(self):
        data = ''.join(self.lines[:3]) + self.lines[3].rstrip()
        self.assertEqual(batch.completed(self.order, data), (3,False))

    def test_terminal_with_partial_batch(self):
        (self.build / 'result.json').write_text('{}')
        self.assertEqual(self.collect(self.lines[:3]), (3, [(1,2),(3,3)]))

    def test_initial_failure_and_gap(self):
        for line in ('2/5 B: failed log\n', '2/5 B: blocked by A\n', self.lines[2], '2/5 C: compiled\n'):
            self.assertEqual(self.collect([self.lines[0],line,*self.lines[2:]]), (1, [(1,1)]))

    def test_already_saved_range(self):
        p = self.dest / 'compiled-0001-0002.json'
        manifest = dict(start=1,end=2,last='B',file=p.stem+'.tar.gz',build=str(self.build.resolve()),
                        plan_sha256=batch.sha(self.build/'source-plan.json'), recursive_kernel_checked=False,
                        full_port_complete=False,proof_acceptance=False)
        p.write_text(json.dumps(manifest))
        self.assertEqual(self.collect(self.lines), (5,[(3,4),(5,5)]))
        for change in [dict(end=3),dict(full_port_complete=True),dict(last='Z'),dict(plan_sha256='changed')]:
            p.write_text(json.dumps(manifest | change))
            with self.assertRaisesRegex(ValueError, 'discontinuous'):
                self.collect(self.lines)

    def test_short_log_after_restart(self):
        with patch.object(batch, 'boundary', return_value=3):
            with self.assertRaisesRegex(ValueError, 'shorter'):
                self.collect(self.lines[:1])

    def test_refuse_empty_batch(self):
        with self.assertRaisesRegex(ValueError, 'interval'):
            batch.follow(self.build, self.dest, 0)


if __name__ == '__main__':
    unittest.main()
