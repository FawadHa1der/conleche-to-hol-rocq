"""Independent source and synthetic receipt/copy checks. No real I/O runs."""
import ast
import copy
import hashlib
import json
from pathlib import Path, PurePosixPath
import unittest

HERE = Path(__file__).absolute().parent
PACKET = HERE.parent
RAW = (PACKET / 'review-snapshot-v1/generation_clock_v4.py').read_bytes()
OLD = (PACKET.parent / 'hol-stage2-generation-clock-source-v3/generation_clock_v3.py').read_bytes()
BINDER = (PACKET.parent / 'hol-stage2-metadata-context-binding-source-v3/hol_stage2_linux_binding_v3.py').read_bytes()
READER = (PACKET.parent / 'hol-stage2-metadata-reader-source-v2/metadata_reader_v2.py').read_bytes()
SELECTED = {'require', 'sha', 'digest', 'canonical', 'strict_json', 'fields', 'path_text',
            'finite_time', 'validate_late_evidence_layout', 'late_evidence_records',
            '_materialize_job_evidence'}
TREE = ast.parse(RAW)
BODY = [n for n in TREE.body if isinstance(n, (ast.Import, ast.ImportFrom, ast.Assign)) or
        isinstance(n, ast.FunctionDef) and n.name in SELECTED]
N = {'__name__': '_independent_late_evidence_checks'}
exec(compile(ast.Module(body=BODY, type_ignores=[]), '<selected-source-only>', 'exec'), N)


def fixture():
    """Fictional raw command-evidence records, never authenticated job receipts."""
    plan = {'artifacts': {}, 'initial_inputs': {'/fixture/source.py': 'a' * 64},
            'metadata_catalog': '/fixture/catalog/metadata.json',
            'observer_catalog': '/fixture/catalog/observer.json', 'late_job_evidence': [], 'jobs': []}
    completed, receipts, originals = [], [], {}
    for index in range(39):
        expected = {'label': 'metadata' if index == 37 else 'observer' if index == 38 else 'compile_%d' % index,
                    'command': ['/fixture/executable', 'synthetic-job-%d' % index],
                    'cwd': '/fixture/build', 'executable': {'path': '/fixture/executable', 'sha256': 'b' * 64},
                    'outputs': ['/fixture/build/object-%d' % index] if index < 37 else [],
                    'seconds': 90 if index < 37 else 30}
        plan['jobs'].append(expected)
        if index == 38:
            continue
        late = {}
        attempt = '/fixture/original-evidence/job-%02d' % (index + 1)
        pins = {}
        for key, filename in N['LATE_EVIDENCE_NAMES'].items():
            member = 'artifacts/job_%02d_%s' % (index + 1, key)
            late[key] = member
            plan['artifacts'][member] = {'path': '/fixture/copies/job_%02d_%s' % (index + 1, filename), 'kind': 'evidence'}
            if key != 'receipt':
                value = ('complete synthetic bytes %d %s\n' % (index, filename)).encode()
                originals[attempt + '/' + filename] = value
                pins[filename] = hashlib.sha256(value).hexdigest()
        plan['late_job_evidence'].append(late)
        receipt = {'status': 'command_passed_not_proof_accepted', 'exit_code': 0, 'failure': None,
                   'runner_sha256': N['RUNNER_SHA'], 'proof_acceptance': False, 'full_port_complete': False,
                   'command': expected['command'], 'cwd': expected['cwd'], 'executable': expected['executable'],
                   'expected_outputs': expected['outputs'], 'outputs': {p: 'c' * 64 for p in expected['outputs']},
                   'evidence_files': pins}
        raw = N['canonical'](receipt); receipts.append(raw); originals[attempt + '/receipt.json'] = raw
        completed.append({'label': expected['label'], 'attempt': attempt, 'receipt_sha256': N['sha'](raw)})
    return plan, completed, receipts, originals


def produced(plan):
    return {p for job in plan['jobs'][:37] for p in job['outputs']}


def repin(index, doc, completed, receipts):
    receipts[index] = N['canonical'](doc)
    completed[index]['receipt_sha256'] = N['sha'](receipts[index])


class LatePartitionChecks(unittest.TestCase):
    def test_exact228_distinct_raw_artifacts(self):
        p, jobs, receipts, originals = fixture()
        paths = N['validate_late_evidence_layout'](p, produced(p))
        self.assertEqual(len(paths), 228)
        rows = N['late_evidence_records'](p, jobs, receipts)
        self.assertEqual(len(rows), 228)
        self.assertEqual({r['source'] for r in rows}, set(originals))
        self.assertEqual({r['path'] for r in rows}, paths)
        self.assertTrue(all(r['sha256'] == N['sha'](originals[r['source']]) for r in rows))
        self.assertTrue(all(r['source'] != r['path'] for r in rows))

    def test_missing_job_map_refuses(self):
        p, *_ = fixture(); p['late_job_evidence'].pop()
        with self.assertRaises(ValueError): N['validate_late_evidence_layout'](p, produced(p))

    def test_observer39_copy_map_refuses(self):
        p, *_ = fixture(); p['late_job_evidence'].append(copy.deepcopy(p['late_job_evidence'][0]))
        with self.assertRaises(ValueError): N['validate_late_evidence_layout'](p, produced(p))

    def test_omitted_raw_log_refuses(self):
        p, *_ = fixture(); del p['late_job_evidence'][37]['log']
        with self.assertRaises(ValueError): N['validate_late_evidence_layout'](p, produced(p))

    def test_unknown_optional_file_refuses(self):
        p, *_ = fixture(); p['late_job_evidence'][37]['optional'] = 'artifacts/optional'
        with self.assertRaises(ValueError): N['validate_late_evidence_layout'](p, produced(p))

    def test_duplicate_member_refuses(self):
        p, *_ = fixture(); p['late_job_evidence'][1]['log'] = p['late_job_evidence'][0]['log']
        with self.assertRaises(ValueError): N['validate_late_evidence_layout'](p, produced(p))

    def test_preseeded_evidence_refuses(self):
        p, *_ = fixture(); path = p['artifacts'][p['late_job_evidence'][0]['receipt']]['path']
        p['initial_inputs'][path] = 'd' * 64
        with self.assertRaises(ValueError): N['validate_late_evidence_layout'](p, produced(p))

    def test_late_evidence_cannot_be_provider_kind(self):
        for kind in ('cmi', 'cmo', 'cma', 'bytecode', 'elf'):
            p, *_ = fixture(); p['artifacts'][p['late_job_evidence'][37]['log']]['kind'] = kind
            with self.subTest(kind=kind), self.assertRaises(ValueError):
                N['validate_late_evidence_layout'](p, produced(p))

    def test_fresh_output_collision_refuses(self):
        p, *_ = fixture(); p['artifacts'][p['late_job_evidence'][0]['receipt']]['path'] = next(iter(produced(p)))
        with self.assertRaises(ValueError): N['validate_late_evidence_layout'](p, produced(p))

    def test_metadata_catalog_collision_refuses(self):
        p, *_ = fixture(); p['artifacts'][p['late_job_evidence'][0]['receipt']]['path'] = p['metadata_catalog']
        with self.assertRaises(ValueError): N['validate_late_evidence_layout'](p, produced(p))


class LateReceiptChecks(unittest.TestCase):
    def test_receipt_byte_mutation_refuses(self):
        p, j, r, _ = fixture(); r[3] += b' '
        with self.assertRaises(ValueError): N['late_evidence_records'](p, j, r)

    def test_reordered_completed_jobs_refuse(self):
        p, j, r, _ = fixture(); j[0], j[1] = j[1], j[0]; r[0], r[1] = r[1], r[0]
        with self.assertRaises(ValueError): N['late_evidence_records'](p, j, r)

    def test_rebound_bad_command_refuses(self):
        p, j, r, _ = fixture(); d = json.loads(r[4]); d['command'] = ['/fixture/other']
        repin(4, d, j, r)
        with self.assertRaises(ValueError): N['late_evidence_records'](p, j, r)

    def test_rebound_failed_receipt_refuses(self):
        p, j, r, _ = fixture(); d = json.loads(r[8]); d['exit_code'] = 1
        repin(8, d, j, r)
        with self.assertRaises(ValueError): N['late_evidence_records'](p, j, r)

    def test_rebound_missing_evidence_hash_refuses(self):
        p, j, r, _ = fixture(); d = json.loads(r[37]); del d['evidence_files']['command.log']
        repin(37, d, j, r)
        with self.assertRaises(ValueError): N['late_evidence_records'](p, j, r)

    def test_rebound_noncanonical_digest_refuses(self):
        p, j, r, _ = fixture(); d = json.loads(r[37]); d['evidence_files']['command.log'] = 'A' * 64
        repin(37, d, j, r)
        with self.assertRaises(ValueError): N['late_evidence_records'](p, j, r)

    def test_metadata_own_receipt_and_stdout_are_post38_only(self):
        p, j, r, _ = fixture()
        rows = N['late_evidence_records'](p, j, r)
        metadata = [row for row in rows if row['job_index'] == 37]
        self.assertEqual(len(metadata), 6)
        self.assertTrue(all(row['path'] not in p['initial_inputs'] for row in metadata))
        provider_members = {member for member, row in p['artifacts'].items()
                            if row['kind'] in ('cmi', 'cmo', 'cma', 'bytecode', 'elf')}
        self.assertTrue(provider_members.isdisjoint(row['member'] for row in metadata))


class MaterializeChecks(unittest.TestCase):
    def setUp(self):
        self.saved = {key: N.get(key) for key in ('_raw_file', '_copy_pinned_file', 'time')}

    def tearDown(self):
        for key, value in self.saved.items():
            if value is None: N.pop(key, None)
            else: N[key] = value

    def test_actual_source_paths_and_hashes_are_passed_to_copy(self):
        p, j, r, originals = fixture(); seen = []
        N['_raw_file'] = lambda path: originals[path]
        N['_copy_pinned_file'] = lambda *args: seen.append(args)
        N['time'] = type('SyntheticClock', (), {'CLOCK_MONOTONIC': 1, 'clock_gettime': lambda _: 100})
        result = N['_materialize_job_evidence'](p, j, 0)
        self.assertEqual(len(seen), 228); self.assertEqual(len(result), 228)
        for source, destination, pin, deadline in seen:
            self.assertEqual(pin, N['sha'](originals[source]))
            self.assertEqual(deadline, 7200 - 30)
            self.assertEqual(result[destination], pin)

    def test_copy_failure_preserves_refusal_and_no_partial_result(self):
        p, j, r, originals = fixture(); copied = []
        N['_raw_file'] = lambda path: originals[path]
        def copy_file(*args):
            copied.append(args)
            if len(copied) == 3: raise OSError('synthetic exclusive-copy failure')
        N['_copy_pinned_file'] = copy_file
        N['time'] = type('SyntheticClock', (), {'CLOCK_MONOTONIC': 1, 'clock_gettime': lambda _: 100})
        with self.assertRaises(OSError): N['_materialize_job_evidence'](p, j, 0)
        self.assertEqual(len(copied), 3)

    def test_observer_deadline_reserved_before_first_copy(self):
        p, j, r, originals = fixture()
        N['_raw_file'] = lambda path: originals[path]
        N['_copy_pinned_file'] = lambda *args: self.fail('late copy must not begin')
        N['time'] = type('SyntheticClock', (), {'CLOCK_MONOTONIC': 1, 'clock_gettime': lambda _: 7171})
        with self.assertRaises(ValueError): N['_materialize_job_evidence'](p, j, 0)


class SourceConservationChecks(unittest.TestCase):
    def test_original_pinned_source(self):
        self.assertEqual(N['sha'](RAW), 'e6090cfa6aa60dad61bfe00f4ad33eafa486ae9ec13efa2ae669336b545fb612')
        self.assertEqual(N['sha'](OLD), '34d278eea8a5516e2570682b354c20ada4757c6911a5980d5df99ce103bb2fe0')
        self.assertEqual(N['sha'](BINDER), '683c90c04d50e564ed7b0855d470ee28ed6993f763eab45bb251ba8fa1ede1f2')
        self.assertEqual(N['sha'](READER), 'bf6ce200691fc06b776443f1af3e4d2bb576dba86e7ccd04b8b5942a23da2c93')

    def test_only_two_existing_functions_changed(self):
        def functions(raw):
            return {n.name: ast.dump(n) for n in ast.parse(raw).body
                    if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
        old, new = functions(OLD), functions(RAW)
        self.assertEqual({name for name in old if old[name] != new[name]}, {'validate_plan', 'produce'})
        self.assertEqual(set(new) - set(old), {'validate_late_evidence_layout', 'late_evidence_records',
                                             '_copy_pinned_file', '_materialize_job_evidence'})

    def test_all_prior_constants_unchanged(self):
        def assignments(raw):
            return {n.targets[0].id: ast.dump(n.value) for n in ast.parse(raw).body if
                    isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)}
        old, new = assignments(OLD), assignments(RAW)
        self.assertEqual({name: new[name] for name in old}, old)
        self.assertEqual(set(new) - set(old), {'LATE_EVIDENCE_NAMES'})

    def test_copy_precedes_catalog_and_job39_input_capture(self):
        source = RAW.decode(); start = source.index('            if index == 38:')
        section = source[start:source.index('            boot, identity = _identity', start)]
        self.assertLess(section.index('_materialize_job_evidence'), section.index('observer_catalog'))
        self.assertLess(section.index('growing.update(late_pins)'), section.index('before_inputs = _pin_inputs'))

    def test_binder_and_reader_use_only_provider_kind_catalog(self):
        self.assertIn("if row['kind']in('cmi','cmo','cma','bytecode','elf')", BINDER.decode())
        self.assertIn("set(value['origins']) == set(catalog['artifacts'])", READER.decode())
        self.assertIn("context_path not in auxiliary and argv[5]not in auxiliary", BINDER.decode())
        self.assertIn("observer=pure_job_receipt(bundle,observation_members,observer_expected,{row['path']:row['sha256']for row in artifacts.values()}", BINDER.decode())


if __name__ == '__main__': unittest.main()
