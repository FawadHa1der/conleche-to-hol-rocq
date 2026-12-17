"""Synthetic data only. Never invoke Git or inspect a repository here."""
from contextlib import nullcontext
import hashlib
import io
import json
import unittest
from unittest.mock import patch

import verify as v


PATH = v.EVIDENCE + 'example-v1/build.tar.gz'
BLOB = b'a\x00b\xff\n'
OBJECT = hashlib.sha1(b'blob 5\x00' + BLOB).hexdigest()
SHA = hashlib.sha256(BLOB).hexdigest()
ROW = dict(path=PATH, oid=OBJECT, bytes=5, sha256=SHA)
CONTENT = dict(reference=v.REFERENCE, bytes=5, files=[ROW])
HEADER = (OBJECT + ' blob 5\n').encode()
STREAM = HEADER + BLOB + b'\n'


def run_manifest(data):
    raw = data if isinstance(data, bytes) else json.dumps(data).encode()
    return v.selection(raw, hashlib.sha256(raw).hexdigest())


def indexed(name=PATH, flag='H', mode='100644', stage='0', obj=OBJECT):
    return f'{flag} {mode} {obj} {stage}\t{name}\0'.encode()


class Verify(unittest.TestCase):
    def test_schema(self):
        self.assertEqual(run_manifest(CONTENT), {PATH: ROW})
        raw = json.dumps(CONTENT).encode()
        self.assertRaises(ValueError, v.selection, raw, '0' * 64)
        self.assertRaises(ValueError, run_manifest, raw.replace(b'{', b'{"bytes": 5,', 1))
        self.assertRaises(ValueError, run_manifest, raw.replace(b'"oid":', b'"oid": "x", "oid":'))
        for change in (dict(reference='0' * 40), dict(files=[]), dict(bytes=6), dict(bytes=5.0),
                       dict(files=[ROW,ROW], bytes=10), dict(files=[dict(ROW, bytes=True)], bytes=1),
                       dict(files=[dict(ROW, oid=OBJECT.upper())]), dict(files=[dict(ROW, sha256='x'*64)]),
                       dict(files=[dict(ROW, path=10)]), dict(extra='x')):
            with self.subTest(change=change):
                self.assertRaises(ValueError, run_manifest, dict(CONTENT, **change))

    def test_paths(self):
        for suffix in ('tar.gz', 'tar.zst', 'retry.xz'):
            name = v.EVIDENCE + 'a.0-V1/New_b.' + suffix
            self.assertIn(name, run_manifest(dict(CONTENT, files=[dict(ROW, path=name)])))
        bad = ['../evil/build.tar.gz','a/a/b.tar.gz','a/_build.tar.gz',
               'a/b.tar.zz','a/b.retry.xz.sha256','a/.tar.gz','a/b.tar.gz\n',
               'a//b.tar.gz','a*/b.tar.gz','a[!]/b.tar.gz','a/b\\.tar.gz',
               'a/b?.tar.gz','a/bé.tar.gz','a/b.tar.gz.part-01','a/b.tar.ZST',
               'a/b\x00.tar.gz','./b.tar.gz','a/b.log','a/b.xz','b.tar.gz']
        bad += [prefix + '/build.tar.zst' for prefix in
                ('hol-rows-568-715-v3','hol-rows-716-1001-v3','hol-rows-1002-1128-v3',
                 'hol-rows-1129-1350-v3', 'hol-rows-1351-1417-v1','hol-rows-1364-1392-v2',
                 'hol-rows-1393-1404-v3', 'hol-rows-1405-1417-v1',
                 'agua-worker-presize-build-v2','agua-worker-sum-focus-v1')]
        for name in [v.EVIDENCE + p for p in bad] + [PATH[1:], '/' + PATH]:
            with self.subTest(name=name):
                self.assertRaises(ValueError, run_manifest, dict(CONTENT, files=[dict(ROW, path=name)]))

    def test_order_and_literal_extension(self):
        row = dict(ROW, path=PATH + '.tar.zst')
        data = dict(CONTENT, files=[ROW, row], bytes=10)
        files = run_manifest(data)
        self.assertRaises(ValueError, run_manifest, dict(data, files=[row, ROW]))
        first = b'/*\n!/old\n'
        self.assertEqual(v.extend(first, {'old'}, files),
                         first + ('!/' + PATH + '\n!/' + row['path'] + '\n').encode())
        self.assertRaises(ValueError, v.extend, first, {PATH}, files)

    def test_old_pin_and_count(self):
        first = b'/*\n' + b''.join(b'!/prior/%d.bin\n' % i for i in range(140))
        tail = b''.join(b'!/older/%d.bin\n' % i for i in range(8))
        self.assertRaises(ValueError, v.prior_rules, first + tail)
        with patch.object(v.policy, 'V1_PIN', hashlib.sha256(first).hexdigest()):
            self.assertEqual(len(v.prior_rules(first + tail)), 148)
            for x in (first, first + tail.replace(b'7.', b'6.'), first + tail.replace(b'7.', b'*.'), first + tail[:-1]):
                self.assertRaises(ValueError, v.prior_rules, x)

    def test_index(self):
        old = indexed('old', 'S')
        want = {PATH:OBJECT}
        self.assertEqual(v.index(old + indexed(), want, {'old'}), {'old', PATH})
        self.assertEqual(v.index(old + indexed(flag='S'), want, {'old',PATH}), {'old', PATH})
        for x in (old, indexed(), indexed()+old+indexed(), indexed(flag='S')+old,
                  indexed(flag='h')+old, indexed(flag='s')+old, indexed(stage='2')+old,
                  indexed(mode='120000')+old, indexed(obj='1'*40)+old, old+indexed()[:-1],
                  old+indexed()+indexed('new', 'S'), old+indexed()+indexed('dir/', mode='040000')):
            self.assertRaises(ValueError, v.index, x, want, {'old'})

    def test_coverage(self):
        v.coverage(b'one\x00two\x00', {'one','two'})
        for x in (b'one\0', b'one\0two', b'one\0one\0two\0', b'one\0two\0three\0'):
            self.assertRaises(ValueError, v.coverage, x, {'one','two'})

    def test_trees(self):
        data = f'100644 blob {OBJECT}\t{PATH}\0'.encode()
        want = {PATH: OBJECT}
        v.tree(data, want)
        for x in (data+data, data[:-1], data.replace(b'644', b'755'), data.replace(b'blob',b'tree'),
                  data.replace(OBJECT.encode(), b'1'*40), data.replace(b'build', b'old')):
            self.assertRaises(ValueError, v.tree, x, want)

    def test_stream_compare(self):
        self.assertEqual(v.oid(BLOB), OBJECT)
        with patch.object(v, 'BLOCK', 2):
            inp = io.BytesIO(STREAM * 2)
            v.compare(inp, ROW, io.BytesIO(BLOB))
            v.compare(inp, ROW, None)
            self.assertEqual(inp.tell(), len(STREAM) * 2)
            for x in (BLOB[:-1], BLOB + b'x', b'y' + BLOB[1:]):
                self.assertRaises(ValueError, v.compare, io.BytesIO(STREAM), ROW, io.BytesIO(x))
            for x in (b'', STREAM[:-1], STREAM[:-3], STREAM.replace(b'5\n', b'6\n'),
                      STREAM.replace(b'blob', b'tree'), STREAM.replace(b'\xff',b'1')):
                self.assertRaises(ValueError, v.compare, io.BytesIO(x), ROW, None)
            self.assertRaises(ValueError, v.compare, io.BytesIO(STREAM), dict(ROW, sha256='f'*64), None)
            alternate = '0'*40
            wrong = STREAM.replace(OBJECT.encode(), alternate.encode())
            self.assertRaises(ValueError, v.compare, io.BytesIO(wrong), dict(ROW, oid=alternate), None)


    def test_shared_policy(self):
        for name in v.policy.PROTECTED | {prefix+'v9' for prefix in v.policy.DENY}:
            for folder in (name, name.upper()):
                item = dict(ROW, path=v.EVIDENCE + folder + '/build.tar.zst')
                self.assertRaises(ValueError, run_manifest, dict(CONTENT, files=[item]))
        with patch.object(v.policy,'publication', return_value=None):
            self.assertRaises(ValueError, v.publications, {PATH:ROW})

    def test_partial(self):
        old = b'/*\n!/old\n'
        other = PATH + '.tar.zst'
        files = {PATH:ROW, other:dict(ROW, path=other)}
        for paths in ([PATH,PATH], ['old'], ['/' + PATH], ['*'], [PATH,'./'+other]):
            self.assertRaises(ValueError, v.split, files, paths)
        self.assertEqual(v.split(files, []), set(files))
        self.assertEqual(v.split(files, [PATH]), {other})
        self.assertEqual(v.extend(old, {'old'}, v.split(files, [PATH,other])), old)

    def test_partial_state(self):
        old = b'/*\n!/old\n'
        other, side = PATH + '.tar.zst', PATH + '.sha256'
        files = {PATH:ROW, other:dict(ROW,path=other)}
        hidden = v.split(files, [PATH])
        proposal = v.extend(old, {'old'}, hidden)
        metadata = {'actual':proposal, 'candidate':proposal, v.V2:old}
        index = (indexed('old', 'S') + indexed() + indexed(other,'S') +
                 indexed(v.V2, obj=v.oid(old)) + indexed(side))
        partial = ('\0'.join([v.V2, PATH, side])+'\0').encode()
        base = partial + other.encode() + b'\0'
        args = (old, proposal, {'old'}, files, 'candidate', True, hidden)
        def state(idx=index, visible=partial):
            with (patch.object(v, 'line', side_effect=['true','false','actual']),
                  patch.object(v, 'git', side_effect=[idx,base,visible]),
                  patch.object(v, 'small', side_effect=metadata.__getitem__),
                  patch.object(v, 'publications', return_value={side:OBJECT}),
                  patch.object(v, 'missing') as missing):
                result = v.state(*args)
                self.assertEqual({c.args[0] for c in missing.call_args_list}, {'old',other})
                return result
        self.assertEqual(state(), {PATH:OBJECT, other:OBJECT, side:OBJECT, v.V2:v.oid(old)})
        self.assertRaises(ValueError, state, index.replace(indexed(), indexed(flag='S')))
        self.assertRaises(ValueError, state, index.replace(indexed(side), indexed(side, obj='0'*40)))
        self.assertRaises(ValueError, state, index, base)
        metadata['actual'] = old
        self.assertRaises(ValueError, state)

    def test_partial_objects(self):
        other = PATH + '.tar.zst'
        files = {PATH:ROW, other:dict(ROW,path=other)}
        def check(output, payload=BLOB):
            with (patch.object(v.subprocess, 'Popen') as popen,
                  patch.object(v, 'local_file', return_value=nullcontext(io.BytesIO(payload))) as local):
                proc = popen.return_value.__enter__.return_value
                proc.stdout, proc.stdin = io.BytesIO(output), io.BytesIO()
                proc.wait.return_value = 0
                v.objects(files, {other})
                local.assert_called_once_with(PATH, payload=True)
        check(STREAM*2)
        self.assertRaises(ValueError, check, STREAM*2, b'wrong')
        self.assertRaises(ValueError, check, STREAM + STREAM.replace(BLOB, b'wrong'))
        self.assertRaises(ValueError, check, STREAM)
        self.assertRaises(ValueError, check, STREAM*3)


    def test_cli_preflight_and_partial(self):
        other = PATH+'.tar.zst'
        body = json.dumps(dict(CONTENT,files=[ROW,dict(ROW,path=other)],bytes=10)).encode()
        pin = hashlib.sha256(body).hexdigest()
        old = b'/*\n!/old\n'
        cmd = ['verify.py','--manifest','fixture.json','--sha256',pin,'--restore-path',PATH]
        def run(args, refs=()):
            with (patch.object(v.sys,'argv',cmd+args),
                  patch.object(v,'small',return_value=body),
                  patch.object(v,'baseline',return_value=('f'*40,old,{'old'})),
                  patch.object(v.policy,'inherited',return_value=({},refs)) as prior,
                  patch.object(v,'state',return_value={}) as state,
                  patch.object(v,'trees') as trees,
                  patch.object(v,'objects') as objects,
                  patch.object(v.sys,'stdout',new_callable=io.StringIO) as out):
                v.main()
                self.assertEqual(state.call_count, 2)
                self.assertEqual(prior.call_count, int('--sparse' not in args))
                self.assertEqual(state.call_args.args[1], old+('!/'+other+'\n').encode())
                self.assertEqual(state.call_args.args[-1], {other})
                self.assertEqual(trees.call_count, 1)
                self.assertEqual(objects.call_args.args[1], {other} if '--sparse' in args else set())
                return json.loads(out.getvalue())
        self.assertRaises(ValueError, run, [], [other])
        self.assertEqual(run([])['skipped'],1)
        report = run(['--sparse'])
        self.assertEqual(report['skipped'],2)
        self.assertEqual(report['files'],2)
        self.assertEqual(report['proposed_bytes'],5)
        self.assertEqual(report['restored_paths'],[PATH])
        self.assertIs(report['full_port_complete'], False)
        self.assertIs(report['proof_acceptance'], False)


if __name__ == '__main__':
    unittest.main()
