"""Exercise the published focus inputs and consistent in-memory tampering."""
import unittest

import rocq_focus_inputs as audit
from rocq_diagnostic_archive import digest, encode, parse


class FocusInputs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        _, base = audit.retry.read_base(audit.read_path(
            audit.EVIDENCE / 'agua-pending-erec-suffix-v4/build.tar.gz', audit.retry.V4))
        cls.checked = [(case, audit.focus_files(case), audit.origin_data(case, base))
                       for case in audit.CASES]

    def test_successful_rosters_are_protected(self):
        rows = [audit.audit(*row) for row in self.checked]
        self.assertEqual([(row['origin'], row['protected_objects']) for row in rows], [
            ('x64-rom-check-return-v2', 1763), ('x64-rom-check-return-v3', 1768),
            ('x64-rom-check-return-v4', 1779), ('x64-rom-check-agreement-v1', 1797)])

    def reject(self, command, part, mutation, error='focus inputs'):
        case, files, origin = self.checked[0]
        files = dict(files)
        record = parse(files['focus.json'])
        ref = record['commands'][command]
        path = ref['receipt'].removeprefix(audit.NATIVE + case.focus + '/')
        req = path.removesuffix('receipt.json') + 'request.json'
        rc = parse(files[path])
        rq = parse(files[req])
        for target in {'request': [rq], 'receipt': [rc], 'both': [rq, rc]}[part]:
            mutation(target)
        # Regenerate every surrounding digest. The semantic checks must still fail.
        files[req] = encode(rq)
        rc['evidence_files']['request.json'] = digest(files[req])
        files[path] = encode(rc)
        ref['receipt_sha256'] = digest(files[path])
        files['focus.json'] = encode(record)
        with self.assertRaisesRegex(ValueError, error):
            audit.audit(case, files, origin)

    def test_missing_object(self):
        def remove(doc):
            inputs = doc['inputs']
            del inputs[next(p for p in inputs if p.endswith('.vo'))]
        for stage in (0, 1):
            for part in ('request', 'receipt', 'both'):
                with self.subTest(stage=stage, part=part):
                    self.reject(stage, part, remove)

    def test_changed_hash(self):
        def edit(doc):
            inputs = doc['inputs']
            inputs[next(p for p in inputs if p.endswith('.vo'))] = '0' * 64
        self.reject(1, 'both', edit)

    def test_changed_origin_same_digest(self):
        def relocate(doc):
            inputs = doc['inputs']
            obj = next(p for p in inputs if p.endswith('.vo'))
            inputs[obj.replace('return-v2', 'return-v1')] = inputs.pop(obj)
        self.reject(0, 'both', relocate)

    def test_extra_object(self):
        self.reject(1, 'both', lambda doc: doc['inputs'].update({'/tmp/demo.vo': 'a'*64}))

    def test_other_command(self):
        self.reject(0, 'both', lambda doc: doc['command'].append('extra.v'), 'wrong command')


if __name__ == '__main__':
    unittest.main()
