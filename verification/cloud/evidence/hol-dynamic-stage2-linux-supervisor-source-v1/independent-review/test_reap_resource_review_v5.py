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


class ReapResourceReview(unittest.TestCase):
    def test_reap_after_validated_absence_sample_is_allowed(self):
        model = namespace['terminal_zombie']()
        observe(model, [BASE, PROOF])
        model.reaped_child('terminal', ['400', 'exit=0', NONCE, REQUEST], [BASE, PROOF])
        self.assertIn('terminal', model.reaped)

    def test_reject_reap_table_exceeding_global_rss_cap(self):
        model = namespace['terminal_zombie']()
        observe(model, [BASE, PROOF])
        with self.assertRaises(ValueError):
            model.reaped_child('terminal', ['400', 'exit=0', NONCE, REQUEST],
                               [process(200, 100, rss=2 * 2 ** 30), PROOF])


if __name__ == '__main__':
    buffer = io.StringIO()
    result = unittest.TextTestRunner(stream=buffer, verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(ReapResourceReview))
    record = {'scope': 'pure fictional reap-table resource binding review; no process observation or proof acceptance',
              'tests_run': result.testsRun, 'successful': result.wasSuccessful(),
              'failures': [{'test': str(test), 'traceback': trace} for test, trace in result.failures],
              'errors': [{'test': str(test), 'traceback': trace} for test, trace in result.errors],
              'source_pins': json.loads((HERE / 'reviewed-final-source-pins-v5.json').read_text()),
              'proof_acceptance': False}
    with (HERE / 'independent-reap-resource-results-v5.json').open('x') as stream:
        json.dump(record, stream, indent=2); stream.write('\n')
    with (HERE / 'independent-reap-resource-output-v5.txt').open('x') as stream:
        stream.write(buffer.getvalue())
    print(buffer.getvalue())
    raise SystemExit(0 if result.wasSuccessful() else 1)
