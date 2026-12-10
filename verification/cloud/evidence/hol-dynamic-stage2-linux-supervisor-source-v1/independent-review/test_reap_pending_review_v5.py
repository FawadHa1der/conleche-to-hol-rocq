"""Pure targeted review of the newly added held-zombie/reap-pending race."""
import ast
import io
import json
from pathlib import Path
import unittest

HERE = Path(__file__).resolve().parent
source = HERE / 'test_independent_supervisor_v5.py'
tree = ast.parse(source.read_text())
tree.body = [node for node in tree.body if not isinstance(node, ast.If)]
namespace = {'__name__': '__targeted_pure_review__', '__file__': str(source)}
exec(compile(tree, str(source), 'exec'), namespace)
BASE = namespace['BASE']
PROOF = namespace['PROOF']
NONCE = namespace['NONCE']
REQUEST = namespace['REQUEST']
process = namespace['process']
observe = namespace['observe']
memory = namespace['memory']


class PendingReapReview(unittest.TestCase):
    def test_zero_zombie_after_host_ack_may_disappear_before_parent_file(self):
        model = namespace['terminal_zombie']()
        observe(model, [BASE, PROOF])
        self.assertEqual(model.reap_pending, {'terminal'})
        self.assertNotIn('terminal', model.reaped)
        model.reaped_child('terminal', ['400', 'exit=0', NONCE, REQUEST], [BASE, PROOF])
        self.assertNotIn('terminal', model.reap_pending)
        self.assertIn('terminal', model.reaped)

    def test_unobserved_terminal_disappearance_still_rejects(self):
        model = namespace['ready_terminal']()
        with self.assertRaises(ValueError):
            observe(model, [BASE, PROOF])

    def test_zombie_without_host_reap_ack_cannot_disappear(self):
        model = namespace['ready_terminal']()
        observe(model, [BASE, PROOF, process(400, 300, 'Z')])
        with self.assertRaises(ValueError):
            observe(model, [BASE, PROOF])

    def test_pending_reap_does_not_hide_missing_other_parent(self):
        model = namespace['terminal_zombie']()
        with self.assertRaises(ValueError):
            observe(model, [BASE])

    def test_pending_reap_cannot_complete_without_parent_wait_report(self):
        model = namespace['terminal_zombie']()
        observe(model, [BASE, PROOF])
        with self.assertRaises(ValueError):
            model.finish([], memory(), 20 * 2 ** 30, model.elapsed + .05)

    def test_changed_zombie_status_after_reap_ack_rejects(self):
        model = namespace['terminal_zombie']()
        with self.assertRaises(ValueError):
            observe(model, [BASE, PROOF, process(400, 300, 'Z', status=256)])

    def test_wrong_parent_report_latches_failure(self):
        model = namespace['terminal_zombie']()
        with self.assertRaises(ValueError):
            model.reaped_child('terminal', ['400', 'exit=1', NONCE, REQUEST], [BASE, PROOF])
        self.assertIsNotNone(model.failure)

    def test_parent_report_before_zombie_disappearance_rejects(self):
        model = namespace['terminal_zombie']()
        with self.assertRaises(ValueError):
            model.reaped_child('terminal', ['400', 'exit=0', NONCE, REQUEST],
                               [BASE, PROOF, process(400, 300, 'Z')])


if __name__ == '__main__':
    buffer = io.StringIO()
    result = unittest.TextTestRunner(stream=buffer, verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(PendingReapReview))
    record = {'scope': 'pure fictional held-zombie/reap-pending review; no process observation or proof acceptance',
              'tests_run': result.testsRun, 'successful': result.wasSuccessful(),
              'failures': [{'test': str(test), 'traceback': trace} for test, trace in result.failures],
              'errors': [{'test': str(test), 'traceback': trace} for test, trace in result.errors],
              'source_pins': json.loads((HERE / 'reviewed-final-source-pins-v5.json').read_text()),
              'proof_acceptance': False}
    with (HERE / 'independent-reap-pending-results-v5.json').open('x') as stream:
        json.dump(record, stream, indent=2); stream.write('\n')
    with (HERE / 'independent-reap-pending-output-v5.txt').open('x') as stream:
        stream.write(buffer.getvalue())
    print(buffer.getvalue())
    raise SystemExit(0 if result.wasSuccessful() else 1)
