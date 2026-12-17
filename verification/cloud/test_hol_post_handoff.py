"""Read-only checks for the row 197 boundary and successor recipes."""
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import hol_knot_post as stage
import hol_post_exit as monitor
import test_hol_pins_handoff as earlier


class Handoff(unittest.TestCase):
    root = Path('/workspace/.proof-native/hol-rows-167-197-v1')
    build = Path('/workspace/.proof-native/hol-rows-198-286-v1')

    def origins(self):
        return [(Path('/one'), 'first'), (Path('/two'), 'second'), (self.root, 'third')]

    def templates(self, b):
        jobs = earlier.Recipe().templates(b)
        for job, name in zip(jobs[1:3], [stage.previous.AUDITOR, stage.previous.TERMINAL]):
            stem = name.lower()
            job['label'] = 'compile_' + name
            job['command'][-4:] = ['-c', stem + '.ml', '-o', stem + '.cmo']
            job['outputs'] = [str(b / (stem + suffix)) for suffix in ('.cmo', '.cmi')]
        return jobs

    def test_relocated_schedule(self):
        original = self.templates(self.root)
        moved = stage.pins.relocate(original, self.root, self.build)
        units = ['First', 'Second', 'Third', stage.post.AUDITOR, stage.post.TERMINAL]
        opens = dict(First=['Foo'], Second=['Foo'], Third=[])
        a = stage.schedule(self.build, moved, units, opens)
        self.assertEqual(a, stage.schedule(self.build, self.templates(self.build), units, opens))
        self.assertEqual(len(a), 8)
        self.assertEqual(len(a[1]['outputs']), 4)
        self.assertEqual(a[-1], moved[-1])
        self.assertEqual(original, self.templates(self.root))
        for wrong in ({}, dict(opens, Unknown=[])):
            with self.assertRaises(ValueError):
                stage.schedule(self.build, moved, units, wrong)
        for pos in [-4, -5, -1]:
            altered = self.templates(self.build)
            altered[pos]['label'] = 'other'
            with self.assertRaises(ValueError):
                stage.schedule(self.build, altered, units, opens)

    def test_preserve_the_exact_origin_chain(self):
        self.assertEqual(stage.lineage(self.origins()), dict(
            knot110_result_sha256='first', knot166_result_sha256='second',
            knot197_result_sha256='third', knot166_review_sha256=stage.REV166,
            knot197_review_sha256=stage.REV197))
        for last, origins in [(197, []), (568, []), (286, self.origins()[:-1])]:
            with self.assertRaises(ValueError):
                stage.prepare(self.build, last, origins)

    def test_one_recipe_with_isolated_working_maps(self):
        old = ({}, self.templates(self.root), {'old.ml': b'original'}, {'/one': 'first'},
               {}, {self.root, Path('/lib')}, ['B'], ['C'], ['D'], Path('/log'), ('prefix',))

        def reconstruct(b, first, last, prepare, audit, args):
            self.assertEqual((b, first, last), (self.root, 167, 197))
            self.assertEqual(args, stage.lineage(self.origins()[:2]))
            self.assertIs(audit, stage.pins.audit_run)
            for wrong in ((self.build, last), (self.root, 196)):
                with self.assertRaises(ValueError):
                    prepare(*wrong)
            selected = prepare(b, last)
            selected[2]['knot-plan.json'] = b'prior plan'
            selected[3][str(self.root / 'old.cmo')] = 'should not leak'
            return {'audit_reproduced': True}

        with (patch.object(stage.pins, 'prepare', return_value=old) as planner,
              patch.object(stage, 'checked_bytes', return_value=b'x'),
              patch.object(stage.check, 'reconstruct', side_effect=reconstruct) as check,
              patch.object(stage, 'review_inputs', return_value={}),
              patch.object(stage, 'verified_objects', return_value=Path('/older'))):
            new = stage.reviewed_recipe(self.build, self.origins())
        planner.assert_called_once_with(self.root, 197, self.origins()[:2], stage.REV166)
        self.assertEqual(check.call_count, 1)
        self.assertEqual(new[1:3], ({'old.ml': b'original'}, {'/one': 'first'}))
        self.assertEqual(new[4], {self.build, Path('/lib')})
        self.assertEqual(new[6], ['C', 'D'])

    def test_monitor_isolation(self):
        args = [sys.executable, '-B', '-u', monitor.DRIVER, '--execute']
        loaded = monitor._execution(args)
        self.assertEqual(loaded.RESULT, {monitor.DRIVER: 'knot-result.json'})
        self.assertEqual(loaded.MONITOR, monitor.MONITOR)
        self.assertNotIn(monitor.DRIVER, stage.hol_pins_exit._load().RESULT)
        for bad in (args[:-1] + ['--check'], args + ['--execute'], args[:3] + ['other', '--execute']):
            with self.assertRaises(ValueError):
                monitor._execution(bad)

    def test_published_predecessor_and_changed_evidence(self):
        folder = stage.CLOUD / 'evidence' / self.root.name
        review = json.loads((folder / 'component-review.json').read_bytes())
        audit = json.loads((folder / 'checked-replay.json').read_bytes())
        origins = [(p, audit[k]) for (p, _), k in zip(self.origins(), (
            'knot110_result_sha256', 'knot166_result_sha256', 'result_sha256'))]
        success = dict(exit_code=0, wait_status=0, signal=None, result_sha256=audit['result_sha256'])
        with tempfile.TemporaryDirectory() as tmp:
            dest = Path(tmp) / 'evidence' / self.root.name
            dest.mkdir(parents=True)
            for name in ('checked-replay.json', 'driver-start.json', 'driver-exit.json',
                         'launch-tool-return.json', 'driver.log', 'terminal-tool-return.json'):
                (dest / name).write_bytes((folder / name).read_bytes())

            def verify(edited, code=success, replay=audit):
                raw = json.dumps(edited).encode()
                (dest / 'component-review.json').write_bytes(raw)
                with (patch.object(stage, 'CLOUD', Path(tmp)),
                      patch.object(stage, 'REV197', hashlib.sha256(raw).hexdigest()),
                      patch.object(stage.hol_pins_exit, 'verify', return_value=code)):
                    return stage.review_inputs(origins, replay)

            self.assertEqual(set(verify(review)), {dest / name for name in (
                'component-review.json', 'checked-replay.json', 'driver-start.json',
                'driver-exit.json', 'launch-tool-return.json', 'driver.log', 'terminal-tool-return.json')})
            for bad in (dict(component_replay_accepted=False), dict(registered_units_after=642),
                        dict(audit_sha256='other'), dict(full_port_complete=True),
                        dict(source_changes=1), dict(preserved_axioms=4), dict(previous_review_sha256='bad')):
                with self.assertRaises(ValueError):
                    verify(dict(review, **bad))
            for bad in (dict(wait_status=1), dict(signal=9), dict(result_sha256='other')):
                with self.assertRaises(ValueError):
                    verify(review, dict(success, **bad))
            with self.assertRaises(ValueError):
                verify(review, replay=dict(audit, commands=0))


if __name__ == '__main__':
    unittest.main()
