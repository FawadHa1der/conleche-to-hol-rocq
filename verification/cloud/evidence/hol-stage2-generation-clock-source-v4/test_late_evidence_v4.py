"""Pure/synthetic source tests; no filesystem observation or child runs."""
import ast
import copy
import hashlib
import importlib.util
from pathlib import Path, PurePosixPath
import stat
from types import SimpleNamespace
import unittest

HERE = Path(__file__).absolute().parent
SOURCE = (HERE / 'generation_clock_v4.py').read_bytes()
TREE = ast.parse(SOURCE)
NAMES = {'require', 'sha', 'digest', 'canonical', 'strict_json', 'fields', 'path_text',
    'finite_time', 'validate_plan', 'validate_late_evidence_layout', 'late_evidence_records',
    '_copy_pinned_file', '_materialize_job_evidence', '_stat_key'}
NS = {'__name__': '_pure_late_evidence_test'}
nodes = [n for n in TREE.body if isinstance(n, (ast.Import, ast.ImportFrom, ast.Assign)) or
    isinstance(n, ast.FunctionDef) and n.name in NAMES]
exec(compile(ast.Module(body=nodes, type_ignores=[]), '<selected-pure-source>', 'exec'), NS)
fixture_path = HERE.parent / 'hol-stage2-generation-clock-source-v2/test_clock_v2.py'
spec = importlib.util.spec_from_file_location('old_pure_plan_fixture', fixture_path)
f = importlib.util.module_from_spec(spec); spec.loader.exec_module(f)


def fixture():
    p = f.plan(); p['schema'] = 'hol_stage2_generation_clock_plan_v2'
    p['binder']['sha256'] = NS['BINDER_SHA']
    p['initial_inputs'][p['binder']['path']] = NS['BINDER_SHA']
    p['late_job_evidence'] = []
    jobs, receipts = [], []
    for index, job in enumerate(p['jobs'][:38]):
        row = {}
        for key, filename in NS['LATE_EVIDENCE_NAMES'].items():
            member = 'artifacts/late-%02d-%s' % (index + 1, key)
            p['artifacts'][member] = {'path': '/fixture/late/job-%02d-%s' % (index + 1, filename),
                                      'kind': 'evidence'}
            row[key] = member
        p['late_job_evidence'].append(row)
        receipt = {'status': 'command_passed_not_proof_accepted', 'exit_code': 0, 'failure': None,
            'runner_sha256': NS['RUNNER_SHA'], 'proof_acceptance': False, 'full_port_complete': False,
            'command': job['command'], 'cwd': job['cwd'], 'executable': job['executable'],
            'expected_outputs': job['outputs'], 'outputs': {path: 'a' * 64 for path in job['outputs']},
            'evidence_files': {name: hashlib.sha256(('fixture:' + str(index) + name).encode()).hexdigest()
                               for name in NS['EVIDENCE_NAMES']}, 'fixture_only': True}
        raw = NS['canonical'](receipt); receipts.append(raw)
        jobs.append({'label': job['label'], 'attempt': '/outside/evidence/job-%02d/attempt' % (index + 1),
                     'receipt_sha256': hashlib.sha256(raw).hexdigest()})
    return p, jobs, receipts


class LayoutTests(unittest.TestCase):
    def test_complete_v2_plan_exact228_evidence(self):
        p, jobs, raw = fixture()
        self.assertEqual(NS['validate_plan'](NS['canonical'](p)), p)
        records = NS['late_evidence_records'](p, jobs, raw)
        self.assertEqual(len(records), 228)
        self.assertEqual(len({r['path'] for r in records}), 228)
        self.assertEqual(records[-1]['member'], p['late_job_evidence'][37]['log'])
        self.assertEqual(records[-1]['source'], jobs[37]['attempt'] + '/command.log')

    def test_legacy_plan_cannot_silently_omit_receipts(self):
        with self.assertRaises(ValueError): NS['validate_plan'](NS['canonical'](f.plan()))

    def test_no_metadata_self_dependency(self):
        p, _, _ = fixture()
        late = {member for row in p['late_job_evidence'] for member in row.values()}
        metadata = {member for member, row in p['artifacts'].items()
                    if row['kind'] in ('cmi', 'cmo', 'cma', 'bytecode', 'elf')}
        self.assertFalse(late & metadata)
        self.assertFalse({p['artifacts'][m]['path'] for m in late} & set(p['initial_inputs']))
        self.assertNotIn('observation-job/receipt.json', late)

    def test_missing_job_or_member_refuses(self):
        for mutate in (lambda p: p['late_job_evidence'].pop(),
                       lambda p: p['late_job_evidence'][4].pop('samples')):
            p, _, _ = fixture(); mutate(p)
            with self.assertRaises(ValueError): NS['validate_plan'](NS['canonical'](p))

    def test_provider_kind_cannot_be_late_evidence(self):
        p, _, _ = fixture(); member = p['late_job_evidence'][37]['log']
        p['artifacts'][member]['kind'] = 'cmi'
        with self.assertRaises(ValueError): NS['validate_plan'](NS['canonical'](p))

    def test_no_preseeded_hash_or_shared_member(self):
        p, _, _ = fixture(); member = p['late_job_evidence'][0]['receipt']
        p['initial_inputs'][p['artifacts'][member]['path']] = 'a' * 64
        with self.assertRaises(ValueError): NS['validate_plan'](NS['canonical'](p))
        p, _, _ = fixture(); p['late_job_evidence'][1]['receipt'] = p['late_job_evidence'][0]['receipt']
        with self.assertRaises(ValueError): NS['validate_plan'](NS['canonical'](p))

    def test_source_receipt_hash_and_sequence_are_bound(self):
        p, jobs, raw = fixture(); raw[0] += b' '
        with self.assertRaises(ValueError): NS['late_evidence_records'](p, jobs, raw)
        p, jobs, raw = fixture(); jobs[0]['label'] = jobs[1]['label']
        with self.assertRaises(ValueError): NS['late_evidence_records'](p, jobs, raw)

    def test_incomplete_evidence_or_wrong_command_refuses(self):
        for mutate in (lambda r: r['evidence_files'].pop('samples.jsonl'),
                       lambda r: r.update(command=['/substituted'])):
            p, jobs, raw = fixture(); r = NS['strict_json'](raw[0]); mutate(r)
            raw[0] = NS['canonical'](r); jobs[0]['receipt_sha256'] = hashlib.sha256(raw[0]).hexdigest()
            with self.assertRaises(ValueError): NS['late_evidence_records'](p, jobs, raw)

    def test_metadata38_receipt_remains_real_source_record(self):
        p, jobs, raw = fixture(); rows = NS['late_evidence_records'](p, jobs, raw)
        row = next(r for r in rows if r['member'] == p['late_job_evidence'][37]['receipt'])
        self.assertEqual(row['sha256'], hashlib.sha256(raw[37]).hexdigest())
        self.assertEqual(row['source'], jobs[37]['attempt'] + '/receipt.json')
        self.assertNotEqual(row['source'], row['path'])


class MemoryCopy:
    """Synthetic syscall surface; source and copy have distinct identities."""
    def __init__(self, raw):
        self.raw = raw; self.destination = bytearray(); self.offset = 0; self.created = False
        self.closed = []; self.pins = []; self.changed = False; self.collision = False
        self.open_flags = []; self.now = 1
    def info(self, source):
        return SimpleNamespace(st_dev=1, st_ino=10 if source else 20, st_mode=stat.S_IFREG | 0o444,
            st_nlink=1, st_size=len(self.raw) if source else len(self.destination),
            st_mtime_ns=2 if source and self.changed else 1, st_ctime_ns=1)
    def open(self, leaf, flags, mode=0, dir_fd=None):
        self.open_flags.append((flags, mode, dir_fd))
        if dir_fd == 1: return 10
        if self.collision or self.created: raise FileExistsError('synthetic existing copy')
        self.created = True; return 20
    def fstat(self, fd): return self.info(fd == 10)
    def stat(self, leaf, dir_fd=None, follow_symlinks=None): return self.info(dir_fd == 1)
    def read(self, fd, size):
        raw = self.raw[self.offset:self.offset + min(3, size)]; self.offset += len(raw); return raw
    def write(self, fd, raw):
        n = min(2, len(raw)); self.destination.extend(raw[:n]); return n
    def pin(self, path, pin):
        raw = self.raw if path == '/original/file' else bytes(self.destination)
        if hashlib.sha256(raw).hexdigest() != pin: raise ValueError('fixture pin mismatch')
        self.pins.append(path)


class CopyTests(unittest.TestCase):
    def setUp(self):
        self.saved = {k: NS.get(k) for k in ('os', 'time', '_open_parent', '_recheck_parent', '_pin_file')}
        self.fs = MemoryCopy(b'complete raw ordinary evidence\n')
        self.flags = SimpleNamespace(O_RDONLY=0, O_NONBLOCK=1, O_NOFOLLOW=2, O_CLOEXEC=4,
            O_WRONLY=8, O_CREAT=16, O_EXCL=32, open=self.fs.open, fstat=self.fs.fstat,
            stat=self.fs.stat, read=self.fs.read, write=self.fs.write, close=self.fs.closed.append,
            fsync=lambda fd: None)
        NS['os'] = self.flags
        NS['time'] = SimpleNamespace(CLOCK_MONOTONIC=1, clock_gettime=lambda c: self.fs.now)
        NS['_open_parent'] = lambda p: (1 if p == '/original/file' else 2, 'file', [1])
        NS['_recheck_parent'] = lambda *args: None
        NS['_pin_file'] = self.fs.pin
    def tearDown(self):
        for key, value in self.saved.items(): NS[key] = value
    def invoke(self, pin=None, deadline=10):
        NS['_copy_pinned_file']('/original/file', '/retained/file',
            pin or hashlib.sha256(self.fs.raw).hexdigest(), deadline)
    def test_full_copy_short_writes_distinct_identity_and_two_final_pins(self):
        self.invoke(); self.assertEqual(bytes(self.fs.destination), self.fs.raw)
        self.assertEqual(self.fs.pins, ['/retained/file', '/original/file'])
        self.assertEqual(self.fs.closed, [20, 10, 2, 1])
        self.assertEqual(self.fs.open_flags[1], (8 | 16 | 32 | 2 | 4, 0o444, 2))
    def test_empty_compiler_log_is_retained(self):
        self.fs.raw = b''; self.invoke(); self.assertEqual(bytes(self.fs.destination), b'')
        self.assertEqual(len(self.fs.pins), 2)
    def test_wrong_hash_preserves_failed_copy_and_closes_descriptors(self):
        with self.assertRaises(ValueError): self.invoke('0' * 64)
        self.assertEqual(bytes(self.fs.destination), self.fs.raw)
        self.assertFalse(self.fs.pins); self.assertEqual(self.fs.closed, [20, 10, 2, 1])
    def test_existing_destination_is_never_overwritten(self):
        self.fs.collision = True
        with self.assertRaises(FileExistsError): self.invoke()
        self.assertFalse(self.fs.destination); self.assertEqual(self.fs.closed, [10, 2, 1])
    def test_source_identity_change_refuses(self):
        old = self.fs.read
        def read(*args):
            data = old(*args)
            if not data: self.fs.changed = True
            return data
        self.flags.read = read
        with self.assertRaisesRegex(ValueError, 'identity changed'): self.invoke()
        self.assertFalse(self.fs.pins)
    def test_copy_deadline_retains_partial_destination(self):
        self.fs.now = 11
        with self.assertRaisesRegex(ValueError, 'generation deadline'): self.invoke()
        self.assertTrue(self.fs.created); self.assertEqual(bytes(self.fs.destination), b'')
    def test_no_progress_write_refuses(self):
        self.flags.write = lambda *a: 0
        with self.assertRaisesRegex(ValueError, 'no progress'): self.invoke()


class ConservationTests(unittest.TestCase):
    def test_only_partition_and_before_observer_insertion_change_existing_functions(self):
        old = (HERE.parent / 'hol-stage2-generation-clock-source-v3/generation_clock_v3.py').read_bytes()
        self.assertEqual(hashlib.sha256(old).hexdigest(), '34d278eea8a5516e2570682b354c20ada4757c6911a5980d5df99ce103bb2fe0')
        before = {n.name: ast.dump(n) for n in ast.parse(old).body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
        after = {n.name: ast.dump(n) for n in TREE.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
        self.assertEqual(set(after) - set(before), {'validate_late_evidence_layout', 'late_evidence_records',
            '_copy_pinned_file', '_materialize_job_evidence'})
        self.assertEqual({name for name in before if before[name] != after[name]}, {'validate_plan', 'produce'})
        self.assertEqual(NS['GENERATION_SECONDS'], 7200)
        self.assertEqual(NS['GIB'], 2**30)
        self.assertIn(b'_materialize_job_evidence(plan, job_rows, started)', SOURCE)
    def test_no_copy_before_metadata_or_after_observer(self):
        source = SOURCE.decode()
        insertion = source.index('late_pins = _materialize_job_evidence(')
        guard = source.rfind('if index == 38:', 0, insertion)
        self.assertGreater(guard, source.index('for index, job in enumerate('))
        self.assertLess(insertion, source.index("before_inputs = _pin_inputs(growing, observer)", insertion))


class MaterializationTests(unittest.TestCase):
    def setUp(self):
        self.saved = {k: NS.get(k) for k in ('_raw_file', '_copy_pinned_file', 'time')}
        self.plan, self.jobs, raw = fixture()
        receipts = {job['attempt'] + '/receipt.json': value for job, value in zip(self.jobs, raw)}
        NS['_raw_file'] = receipts.__getitem__
        self.copies = []; self.now = 1
        NS['_copy_pinned_file'] = lambda *args: self.copies.append(args)
        NS['time'] = SimpleNamespace(CLOCK_MONOTONIC=1, clock_gettime=lambda c: self.now)
    def tearDown(self):
        for key, value in self.saved.items(): NS[key] = value
    def test_every_exact_actual_copy_becomes_growing_input(self):
        result = NS['_materialize_job_evidence'](self.plan, self.jobs, 0)
        self.assertEqual(len(self.copies), 228)
        self.assertEqual(result, {dest: pin for source, dest, pin, deadline in self.copies})
        self.assertEqual({deadline for source, dest, pin, deadline in self.copies}, {7170})
        self.assertTrue(all(source != dest for source, dest, pin, deadline in self.copies))
    def test_metadata38_not_finished_refuses_without_any_copy(self):
        with self.assertRaises(ValueError): NS['_materialize_job_evidence'](self.plan, self.jobs[:-1], 0)
        self.assertFalse(self.copies)
    def test_observer_timeout_reserved_inside_original_generation_bound(self):
        self.now = 7171
        with self.assertRaisesRegex(ValueError, 'insufficient generation time'):
            NS['_materialize_job_evidence'](self.plan, self.jobs, 0)
        self.assertFalse(self.copies)


if __name__ == '__main__': unittest.main()
