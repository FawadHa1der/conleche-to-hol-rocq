"""Negative tests use synthetic records and immutable prior evidence. No proof commands."""
import json
from pathlib import Path
import unittest
from unittest.mock import patch

import review as r


def memory(room):
    return dict(host_available_bytes=30 * r.GIB, effective_headroom_bytes=room,
                cgroups=[dict(usage_bytes=32 * r.GIB - room,
                              limits_bytes={'memory.high': None, 'memory.max': 32 * r.GIB})])


class Tests(unittest.TestCase):
    def setUp(self):
        old = r.read(r.PREVIOUS / 'kernel-receipt.json')
        self.targets = r.read(r.PREVIOUS / 'plan.json')['targets'] + r.NEW[-1:]
        self.request = dict(old, status='not_started', exit_code=None, cwd=str(r.BUILD),
                            command=old['command'] + ['ConLeche.' + r.NEW[-1]])
        self.controls = {str(r.BUILD / 'controls/linux_job.py'): old['runner_sha256']}
        self.identity = {'tool_sha256': {'coqchk': old['executable']['sha256']}}

    def check(self, request, room=23 * r.GIB):
        r.request_check(request, self.targets, self.controls, self.identity, memory(room))

    def test_request(self):
        self.check(self.request)
        argv = self.request['command']
        for args in (argv[:-1], argv + [argv[-1]], argv[:1] + argv[2:], argv + ['-admit'],
                     argv[:-2] + argv[-2:][::-1]):
            with self.assertRaises(RuntimeError):
                self.check(dict(self.request, command=args))

    def test_limits(self):
        with self.assertRaises(RuntimeError):
            self.check(self.request, 23 * r.GIB - 1)
        for field, value in [('timeout_seconds', 21600), ('rss_cap_bytes', 14 * r.GIB),
                             ('reserve_bytes', 0), ('sampling_seconds', 1)]:
            with self.assertRaises(RuntimeError):
                self.check(dict(self.request, policy=dict(self.request['policy'], **{field: value})))

    def test_false_claims(self):
        for field in ('proof_acceptance', 'full_port_complete'):
            with self.assertRaises(RuntimeError):
                self.check(dict(self.request, **{field: True}))
        with self.assertRaises(RuntimeError):
            r.review('--origins')

    def test_summary(self):
        log = (r.PREVIOUS / 'kernel-summary.txt').read_bytes()
        result = dict(assumption_categories=r.fresh.kernel_summary(log.decode()))
        r.summary(log, result)
        for bad in (b'', log + log, log.replace(b'<none>', b'X'), b'Error\n' + log):
            with self.assertRaises(RuntimeError):
                r.summary(bad, result)
        with self.assertRaises(RuntimeError):
            r.summary(log, dict(assumption_categories={}))

    def test_samples(self):
        person = dict(pid=2, ppid=1, pgrp=2, start_ticks=100, rss_bytes=10)
        receipt = dict(leader=person, elapsed_seconds=2, sampled_peak_group_rss_bytes=10,
                       minimum_headroom_bytes=7 * r.GIB)
        sample = dict(members=[person], elapsed_seconds=1, memory=memory(7 * r.GIB))
        initial = memory(23 * r.GIB)
        self.assertEqual(r.samples([json.dumps(sample)], initial, receipt, 1), (1, 10, 7 * r.GIB))
        for values in ([], [sample, sample], [dict(sample, members=[])],
                       [dict(sample, members=[dict(person, start_ticks=99)])],
                       [dict(sample, memory=memory(7 * r.GIB - 1))], [dict(sample, elapsed_seconds=3)]):
            with self.assertRaises(RuntimeError):
                r.samples(map(json.dumps, values), initial, receipt, 1)
        with self.assertRaises(RuntimeError):
            r.samples([json.dumps(sample)], initial, receipt, 3)

    def test_wrong_copied_marker(self):
        plan = r.read(r.PREVIOUS / 'plan.json')
        module = plan['order'][0]
        original = r.read(r.ORIGIN / 'compiled' / (module + '.json'))
        fake = dict(original, origin_marker=dict(path='other', sha256='0' * 64))
        with patch.object(r, 'read', return_value=fake), self.assertRaisesRegex(RuntimeError, 'compiler lineage'):
            r.compiler_inputs([module], plan['modules'], {})

    def test_input_mutations(self):
        paths = [str(Path(__file__)), str(r.PREVIOUS / 'plan.json')]
        controls = {str(r.PREVIOUS / n): r.sha(r.PREVIOUS / n) for n in (
            'README.md', 'driver.log', 'kernel-receipt.json', 'kernel-summary.txt',
            'launch-tool-return.json', 'terminal-tool-return.json', 'pins.json', 'build.tar.gz.sha256')}
        files = {**controls, **{k: r.sha(Path(k)) for k in paths}}
        r.joint.check_inputs(files, controls, ['M'], dict(inputs=files))
        for bad in (dict(files, extra='x'), dict(list(files.items())[1:])):
            with self.assertRaises(RuntimeError):
                r.joint.check_inputs(files, controls, ['M'], dict(inputs=bad))
        files[paths[-1]] = '0' * 64
        with self.assertRaises(RuntimeError):
            r.joint.check_inputs(files, controls, ['M'], dict(inputs=files))


if __name__ == '__main__':
    unittest.main()
