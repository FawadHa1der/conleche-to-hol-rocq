"""Synthetic compile diagnostics only. No compiler, service or live build access."""
import contextlib
import io
import os
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import rocq_startup_copies as cache
from rocq_startup_copies import digest, retry


def fixture(build, failed=True):
    """Small real schema including a dependency used only by the failed command."""
    build.mkdir()
    def put(path, doc):
        data = doc if isinstance(doc, bytes) else retry.encode(doc)
        target = build / path
        target.parent.mkdir(exist_ok=True, parents=True)
        with target.open('xb') as f:
            f.write(data)
        return digest(data)

    links = {'Dup': [], 'Kept': [], 'Needed': [], 'New': ['Kept'], 'Fail': ['Needed']}
    order = list(links)
    source = {n: put(n+'.v', n.encode()) for n in order}
    modules = {n: dict(imports=links[n], sha256=source[n]) for n in order}
    plan = dict(schema=1, modules=modules, order=order, module_count=len(order),
                targets=order, **retry.FLAGS)
    helper = {f'controls/{n}.py': put(f'controls/{n}.py', b'# inert')
              for n in ('rocq_incremental', 'linux_job')}
    local = lambda p: str(build / p)
    controls = {local(p): h for p, h in helper.items()}
    origin = local('previous')
    identity = dict(schema='rocq_incremental_linux_identity_v1', compile_only=True,
                    plan_sha256=put('source-plan.json', plan), source_pins_sha256=put('source-pins.json', source),
                    origins=[dict(path=origin, identity_sha256=digest(b'old'))], helpers=helper,
                    driver_sha256=helper['controls/rocq_incremental.py'], helper_snapshots=controls.copy(),
                    tool_sha256={tool: digest(tool.encode()) for tool in ('coqc', 'ocamlc', 'coqdep')},
                    **retry.FLAGS)
    controls[local('identity.json')] = put('identity.json', identity)
    controls[local('source-plan.json')] = identity['plan_sha256']
    controls[local('source-pins.json')] = identity['source_pins_sha256']
    prior = {origin+'/identity.json': digest(b'old')}
    refs = []
    result = dict(schema='rocq_incremental_linux_result_v1', compile_only=True,
                  partial_certificate_issued=False, recursive_kernel_checked=False,
                  status='failed' if failed else 'compiled_diagnostic_not_kernel_checked',
                  failure='error' if failed else None, compiled_modules=[], failed_modules={},
                  blocked_modules={}, reused_modules=[], origin_metadata_and_artifact_hashes=prior,
                  commands=refs, **retry.FLAGS)

    def command(tool, args, inputs=None, output=None, bad=False):
        folder = 'evidence/'+str(len(refs))+'/'
        request = dict(schema=1, cwd=str(build), inputs={**controls, **(inputs or {})}, expected_outputs=list(output or {}),
                       command=['/fake/'+tool, *args], policy={}, started_utc='fixture',
                       executable={'sha256':identity['tool_sha256'][tool]},
                       runner_sha256=helper['controls/linux_job.py'], **retry.FLAGS)
        files = {'request.json': put(folder+'request.json', request)}
        for key in ('samples.jsonl', 'admission.json', 'command.log', 'final-memory.json'):
            files[key] = put(folder+key, b'{}')
        rc = dict(request, evidence_files=files, exit_code=1 if bad else 0, failure='error' if bad else None,
                  outputs={} if bad else output or {},
                  status='command_failed' if bad else 'command_passed_not_proof_accepted')
        name = folder+'receipt.json'
        ref = dict(receipt=local(name), receipt_sha256=put(name, rc))
        refs.append(ref)
        return ref

    command('coqc', ['--version'])
    command('ocamlc', ['-version'])
    command('coqc', ['-where'])
    staged = {local(n+'.v'): h for n, h in source.items()}
    args = ['-R', '.', 'ConLeche', *(n+'.v' for n in order)]
    put('coqdep.json', dict(order=order, **command('coqdep', ['-sort', *args], staged)))
    put('dependency-adjacency.json', dict(imports=links, **command('coqdep', args, staged)))
    obj = digest(b'object')
    for n, deps in links.items():
        marker = dict(module=n, source_sha256=source[n], object_sha256=obj, **retry.FLAGS,
                      dependencies={d: {'object_sha256':obj} for d in deps})
        if deps:
            bad = failed and n == 'Fail'
            ref = command('coqc', ['-q', '-R', '.', 'ConLeche', n+'.v'],
                          {local(n+'.v'):source[n], **{local(d+'.vo'):obj for d in deps}},
                          {local(n+'.vo'):obj}, bad)
            if bad:
                result['failed_modules'][n] = ref
                continue
            result['compiled_modules'].append(n)
            marker.update(**ref, kind='compiled', resource_policy={})
        else:
            result['reused_modules'].append(n)
            previous = origin+'/compiled/'+n+'.json'
            receipt = origin+'/'+n+'/receipt.json'
            prior.update({previous:obj, origin+'/'+n+'.vo':obj, receipt:obj})
            marker.update(kind='reused_successful_linux_compile',
                          origin_marker=dict(path=previous, sha256=obj),
                          original_compile_receipt=dict(receipt=receipt, receipt_sha256=obj))
        put('compiled/'+n+'.json', marker)
        put(n+'.vo', b'object')
    put('result.json', result)
    leaf = build / 'Dup.vo'
    leaf.chmod(0o640)
    os.utime(leaf, ns=(5, 9876543210))
    return retry.scan(build, objects=True)


class Manifest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = self.root = Path(tmp.name)
        for folder in ('recovery', 'manifests', 'evidence'):
            (root / folder).mkdir()
        self.enterContext(patch.multiple(cache, MANIFESTS=root/'manifests', STORE=root/'recovery'/'startup-copies-v1'))
        self.enterContext(patch.multiple(cache.origins, BASE=root, EV=root/'evidence'))
        self.enterContext(contextlib.redirect_stdout(io.StringIO()))
        self.enterContext(contextlib.redirect_stderr(io.StringIO()))
        buf = io.BytesIO()
        with tarfile.open(mode='w:gz', fileobj=buf) as stream:
            member = tarfile.TarInfo('base')
            member.type = tarfile.DIRTYPE
            stream.addfile(member)
        self.enterContext(patch.object(retry, 'V4', digest(buf.getvalue())))
        base = cache.origins.EV/'agua-pending-erec-suffix-v4'
        base.mkdir()
        (base/'build.tar.gz').write_bytes(buf.getvalue())
        _, self.base_tree = retry.read_base(buf.getvalue())

    def publish(self, name, failed=True):
        tree, objects = fixture(self.root/name, failed)
        report = retry.validate(name, tree, objects)
        data = retry.pack_bytes(self.base_tree, retry.V4, name, tree)
        evidence = cache.origins.EV/name
        evidence.mkdir()
        (evidence/'build.retry.xz').write_bytes(data)
        (evidence/'archive.json').write_bytes(retry.encode(dict(
            report, archive_sha256=digest(data), archive_bytes=len(data), base_sha256=retry.V4)))
        return digest(data)

    def manifest(self, rows):
        raw = rows if isinstance(rows, bytes) else retry.encode(rows)
        key = digest(raw)
        (cache.MANIFESTS/(key+'.json')).write_bytes(raw)
        return key

    def store(self, key, gen=1):
        return self.root/'recovery'/f'reviewed-{key}-copies-v{gen}'

    def invoke(self, action, key, index=None, *extra):
        flags = ['--index-sha256', index] if index else []
        with patch('sys.argv', ['copies', action, '--manifest-sha256', key, *flags, *extra]):
            cache.main()

    def save(self, key):
        self.invoke('save', key)
        raw = (self.store(key)/'index.json').read_bytes()
        self.assertEqual(retry.parse(raw)['manifest_sha256'], key)
        return digest(raw)

    def test_real_validator_and_codec_round_trip(self):
        names = ['tiny-run-v1', 'tiny-run-v2']
        key = self.manifest({n:self.publish(n) for n in names})
        before = {n:retry.scan(self.root/n, True) for n in names}
        index = self.save(key)
        self.assertEqual(len(list(self.store(key).iterdir())), 2)
        with self.assertRaises(FileExistsError):
            self.invoke('save', key)
        for action in ('check', 'compact', 'check', 'compact', 'restore', 'restore'):
            self.invoke(action, key, index)
            if action == 'compact':
                for n in names:
                    self.assertFalse((self.root/n/'Dup.vo').exists())
                    for m in ('Kept', 'Needed', 'New'):
                        self.assertEqual((self.root/n/(m+'.vo')).read_bytes(), b'object')
        for n in names:
            self.assertEqual(retry.scan(self.root/n, True), before[n])
            self.assertEqual(cache.metadata((self.root/n/'Dup.vo').stat()), [0o640, 9876543210, 6])

    def test_late_corruption_prevents_every_unlink(self):
        key = self.manifest({n:self.publish(n) for n in ('tiny-run-v1','tiny-run-v2')})
        index = self.save(key)
        (self.root/'tiny-run-v2'/'Kept.vo').write_bytes(b'tampered')
        with self.assertRaisesRegex(ValueError, 'compiler object'):
            self.invoke('compact', key, index)
        self.assertTrue((self.root/'tiny-run-v1'/'Dup.vo').exists())

    def test_successful_build_excluded(self):
        name = 'tiny-run-v1'
        key = self.manifest({name:self.publish(name, failed=False)})
        with self.assertRaisesRegex(ValueError, 'not a failed'):
            self.invoke('save', key)
        self.assertFalse((self.store(key)/'index.json').exists())

    def test_digest_selection_and_generation(self):
        name = 'tiny-run-v1'
        pin = self.publish(name)
        key = self.manifest({name:pin})
        self.invoke('save', key, None, '--generation', '2')
        self.assertTrue((self.store(key, 2)/'index.json').exists())
        self.assertFalse(self.store(key).exists())
        with self.assertRaises(SystemExit):
            self.invoke('save', key, None, '--batch', 'branches')
        for fake in ('', '../escape', 'A'*64, key+'/', 'x'*64):
            with self.assertRaisesRegex(ValueError, 'manifest SHA256'):
                self.invoke('save', fake)
        file = cache.MANIFESTS/(key+'.json')
        file.write_bytes(file.read_bytes()+b' ')
        with self.assertRaisesRegex(ValueError, 'manifest hash'):
            self.invoke('save', key)

    def test_malformed_rosters_and_reserved_runs(self):
        pin = digest(b'test')
        unsafe = ('../x', 'tiny-/../v1', '/tiny-run-v1', 'bad\\run-v1', 'recovery',
                  'name\x00-v1', 'tiny-run-v1\n', 'tiny-λ-v1', 'times', 'history',
                  cache.origins.STARTUP, cache.origins.ORDERED, cache.origins.QUEUE,
                  cache.RUNS[0], cache.HISTORY[0], cache.BRANCHES[0])
        bad = [{n: pin} for n in unsafe]
        bad += [{}, []]
        bad += [{'tiny-run-v1':x} for x in (None, [], {}, '/', pin.upper(), 'a'*65)]
        bad += [{'tiny-run-v1':pin, 'tiny-run-v2':pin},
                {'batch':'foo', 'tiny-run-v1':pin}, b'{"x":1,"x":2}',
                {f'tiny-run-v{i+1}':digest(str(i).encode()) for i in range(257)}]
        for item in bad:
            with self.subTest(value=str(item)[:60]), self.assertRaises(ValueError):
                cache.manifest_pins(self.manifest(item))

    def test_publication_and_actual_archive_pins(self):
        name = 'tiny-run-v1'
        key = self.manifest({name:self.publish(name)})
        file = cache.origins.EV/name/'archive.json'
        raw = file.read_bytes()
        for field, wrong in [('build', 'wrong'), ('base_sha256', '0'*64), ('archive_sha256','0'*64),
                             ('proof_acceptance',True), ('full_port_complete',True)]:
            file.write_bytes(retry.encode({**retry.parse(raw),field:wrong}))
            with self.assertRaisesRegex(ValueError, 'published retry'):
                self.invoke('save', key)
        file.write_bytes(raw)
        (file.parent/'build.retry.xz').write_bytes(b'wrong')
        with self.assertRaisesRegex(ValueError, 'archive hash'):
            self.invoke('save', key)

    def test_index_is_bound_to_manifest(self):
        name = 'tiny-run-v1'
        rows = {name:self.publish(name)}
        key = self.manifest(rows)
        index = self.save(key)
        with self.assertRaisesRegex(ValueError, 'index hash'):
            self.invoke('compact', key, '0'*64)
        alias = self.manifest(retry.encode(rows)+b'\n')
        self.store(key).rename(self.store(alias))
        with self.assertRaisesRegex(ValueError, 'cache manifest'):
            self.invoke('compact', alias, index)
        self.assertTrue((self.root/name/'Dup.vo').exists())

    def test_links_rejected(self):
        name = 'tiny-run-v1'
        key = self.manifest({name:self.publish(name)})
        index = self.save(key)
        for leaf in (self.root/name/'Dup.vo', cache.MANIFESTS/(key+'.json'), self.store(key)/'index.json',
                     self.store(key)/digest(b'object'), cache.origins.EV/name/'archive.json',
                     cache.origins.EV/name/'build.retry.xz',
                     cache.origins.EV/'agua-pending-erec-suffix-v4'/'build.tar.gz'):
            extra = self.root/'link'
            with self.subTest(leaf=leaf):
                os.link(leaf, extra)
                with self.assertRaises(ValueError):
                    self.invoke('compact', key, index)
                extra.unlink()
        self.assertTrue((self.root/name/'Dup.vo').exists())

    def test_symlinked_store_parent_cannot_receive_a_directory(self):
        name = 'tiny-run-v1'
        key = self.manifest({name:self.publish(name)})
        (self.root/'recovery').rename(self.root/'elsewhere')
        (self.root/'recovery').symlink_to(self.root/'elsewhere')
        with self.assertRaises(OSError):
            self.invoke('save', key)
        self.assertEqual(list((self.root/'elsewhere').iterdir()), [])


if __name__ == '__main__':
    unittest.main()
