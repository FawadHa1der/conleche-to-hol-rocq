"""Synthetic sequence built on the original v1 storage fixtures. No Git or live files."""
from contextlib import ExitStack
import os
from unittest.mock import patch
import unittest

import rocq_worker_guard_copies as g
from rocq_diagnostic_archive import digest, encode, parse
from test_rocq_staged_sources import checked_tree
import test_rocq_worker_guard_copies as fixtures


def advance(root, prior, terminal):
    """Rebind fixture identity, parent marker and request hashes, then close this run."""
    tree = checked_tree(root)
    def get(path):
        return parse(tree[path].data)
    def put(path, doc):
        raw = encode(doc)
        tree[path] = g.retry.Entry(0o640, tree[''].mtime, raw)
        return digest(raw)
    identity = get('identity.json')
    result = get('result.json')
    predecessor = root.parent / g.SERIES[g.SERIES.index(root.name)-1]
    key = digest(prior['identity.json'].data)
    identity['origins'] = [dict(path=str(predecessor), identity_sha256=key)]
    ident = put('identity.json',identity)
    refs = result['origin_metadata_and_artifact_hashes'] = {str(predecessor/'identity.json'):key}
    for m in result['reused_modules']:
        local = 'compiled/'+m+'.json'
        copied = get(local)
        ref = copied['original_compile_receipt']
        marker = copied['origin_marker'] = dict(path=str(predecessor/local),sha256=digest(prior[local].data))
        refs.update({marker['path']:marker['sha256'],ref['receipt']:ref['receipt_sha256'],
                     str(predecessor/(m+'.vo')):copied['object_sha256']})
        put(local,copied)
    if terminal:
        result.update(status='compiled_diagnostic_not_kernel_checked',failed_modules={},blocked_modules={})
        del result['failure']
        result['compiled_modules'].extend(['Failure','Blocked'])
        for key,item in list(tree.items()):
            if key.startswith('evidence/attempt6'):
                tree[key.replace('attempt6','attempt7')] = item
        result['commands'].append({})
    for i,ref in enumerate(result['commands']):
        prefix = 'evidence/attempt'+str(i)+'/'
        rc = get(prefix+'receipt.json')
        req = get(prefix+'request.json')
        req['inputs'][str(root/'identity.json')] = ident
        if i == 7:
            req['command'][-1] = 'Blocked.v'
            req['expected_outputs'] = [str(root/'Blocked.vo')]
            del req['inputs'][str(root/'Failure.v')]
            req['inputs'].update({str(root/'Blocked.v'):digest(tree['Blocked.v'].data),
                                  str(root/'Failure.vo'):digest(b'Failure')})
        rc.update(req)
        rc['evidence_files']['request.json'] = put(prefix+'request.json',req)
        if terminal and i >= 6:
            m = req['command'][-1][:-2]
            rc.update(exit_code=0,failure=None,status='command_passed_not_proof_accepted',
                      outputs={str(root/(m+'.vo')):digest(m.encode())})
            rc['evidence_files']['final-memory.json'] = put(prefix+'final-memory.json',{})
        path = prefix+'receipt.json'
        ref.update(receipt=str(root/path), receipt_sha256=put(path,rc))
        if i in (3,4):
            path = 'coqdep.json' if i == 3 else 'dependency-adjacency.json'
            put(path,{**get(path),**ref})
        if i == 6 and not terminal:
            result['failed_modules']['Failure'] = ref
        if i >= 5 and rc['exit_code'] == 0:
            m = req['command'][-1][:-2]
            imports = get('dependency-adjacency.json')['imports'][m]
            put('compiled/'+m+'.json',dict(module=m,kind='compiled',resource_policy={},
                object_sha256=digest(m.encode()),source_sha256=digest(tree[m+'.v'].data),
                dependencies={d:dict(object_sha256=digest(d.encode())) for d in imports},**ref,**g.FLAGS))
    put('result.json',result)
    g.retry.validate(root.name,tree)
    return tree


class Series(unittest.TestCase):
    def setUp(self):
        self.fixture = f = fixtures.WorkerObjects()
        self.addCleanup(f.doCleanups)
        f.setUp()
        self.base = f.base
        self.start, *self.names, self.current = g.SERIES
        self.v1 = f.pin
        self.v1sha = f.sha
        # Retire the old v1 copy before publishing the new sequence.
        f.update()
        self.assertFalse(f.copy.exists())
        (self.base/f.new).rename(self.base/'unused-synthetic')
        stack = ExitStack()
        self.addCleanup(stack.close)
        stack.enter_context(patch.object(g,'SERIES_MODULES',5))
        base = g.retry.read_base(f.published[g.BASE_ARCHIVE])[1]
        targets = {}
        pins = {f.old: f.manifest['pins'][f.old]}
        prior = f.trees[f.old]
        self.trees = {f.old:prior}
        for name in g.SERIES[1:]:
            root = self.base/name
            terminal = name == self.current
            tree = advance(root,prior,terminal)
            prior = self.trees[name] = tree
            stats = g.retry.validate(name,tree)
            g.retry.reconstruct(self.base,name,tree)
            result = parse(tree['result.json'].data)
            for m in result['compiled_modules']+result['reused_modules']:
                (root/(m+'.vo')).write_bytes(m.encode())
            os.utime(root, ns=(tree[''].mtime,tree[''].mtime))
            raw = g.retry.pack_bytes(base,g.retry.V4,name,tree)
            pin = f.publish(g.EVIDENCE/name/'build.retry.xz',raw)
            if not terminal:
                targets[name] = pin
            docs = {'archive.json':encode(dict(stats,archive_sha256=pin,archive_bytes=len(raw),
                                               base_sha256=g.retry.V4)),
                    'driver-exit.json':fixtures.wait(tree['result.json'].data,0 if terminal else 1),
                    'check-origins.log':fixtures.summary(root,stats['reused'],stats['new'],5),
                    'retry-plan.json':encode(dict(source_hashes=5,plan_sha256=digest(tree['source-plan.json'].data),
                                                 pins_sha256=digest(tree['source-pins.json'].data),**g.FLAGS))}
            pins[name] = {k:f.publish(g.EVIDENCE/name/k,data) for k,data in docs.items()}
        self.doc = dict(schema=2,audit=g.AUDIT,current=self.current,pins=pins,superseded=targets,**g.FLAGS)
        self.pin = f.publish(g.SERIES_DIR/'manifest.json',encode(self.doc))
        stack.enter_context(patch.object(g,'SERIES_PIN',self.pin))
        self.plan = g.execute('plan',self.pin)
        self.sha = f.publish(g.SERIES_DIR/'plan.json',encode(self.plan)+b'\n')

    def run_action(self,action='retire',apply=False,only=None):
        return g.execute(action,self.pin,self.sha,apply,only)

    def snapshot(self):
        return {n:g.retry.scan(self.base/n,objects=True) for n in g.SERIES}

    def test_independent_series_roundtrip(self):
        before = self.snapshot()
        self.assertEqual(self.plan['schema'],2)
        self.assertEqual(self.plan['copies'].keys(),set(self.names))
        for row in self.plan['copies'].values():
            self.assertEqual(set(row),{'Another.vo'})
        dry = self.run_action()
        self.assertFalse(dry['applied'] or dry['proof_acceptance'] or dry['full_port_complete'])
        self.assertEqual(dry['changes'],dict.fromkeys(self.names,1))
        self.assertEqual(self.snapshot(),before)
        self.assertEqual(self.run_action(apply=True)['changes'],dry['changes'])
        self.assertEqual(self.run_action()['bytes'],0)
        sparse = self.snapshot()
        for name in (self.start,self.current):
            self.assertEqual(before[name],sparse[name])
        for name in self.names:
            self.assertEqual(before[name][0],sparse[name][0])
            self.assertEqual(set(sparse[name][1]),{'Reuse.vo','Fresh.vo'})
        self.run_action('restore',True)
        self.assertEqual(self.snapshot(),before)
        self.assertEqual(self.run_action('restore')['bytes'],0)
        self.assertEqual(g.execute('plan',self.pin),self.plan)

    def test_old_recovery_is_independent_and_new_recovery_is_local(self):
        self.run_action(apply=True)
        g.execute('restore',self.v1,self.v1sha,True)
        self.assertTrue(self.fixture.copy.exists())
        for name in (self.current,self.start,*self.names[1:]):
            (self.base/name).rename(self.base/('offline-'+name))
        self.run_action('restore',True,self.names[0])
        self.assertTrue((self.base/self.names[0]/'Another.vo').exists())

    def test_refuse_wrong_target_or_cross_plan(self):
        for name in (self.start,g.AUDIT,self.current,'../unreviewed'):
            with self.assertRaisesRegex(ValueError,'unreviewed trial'):
                self.run_action(apply=True,only=name)
        with self.assertRaises(ValueError):
            g.execute('retire',self.pin,self.v1sha,True)
        with self.assertRaises(ValueError):
            g.execute('restore',self.v1,self.sha,True)

    def test_changed_or_missing_successor_cannot_retire(self):
        root = self.base/self.current
        (root/'Another.vo').write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError,'altered compiler object'):
            self.run_action(apply=True)
        root.rename(self.base/'offline')
        with self.assertRaises(FileNotFoundError):
            self.run_action(apply=True)
        for n in self.names:
            self.assertTrue((self.base/n/'Another.vo').exists())

    def test_complete_preflight_before_any_change(self):
        (self.base/self.names[-1]/'Reuse.vo').write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError,'altered compiler object'):
            self.run_action(apply=True)
        for n in self.names:
            self.assertTrue((self.base/n/'Another.vo').exists())

    def test_reject_broken_ancestry(self):
        first = self.trees[self.start]
        previous = g.lineage(self.start,first,parse(first['result.json'].data),None,
                             self.original_imports())
        name = self.names[0]
        second = self.trees[name]
        result = parse(second['result.json'].data)
        with self.assertRaisesRegex(ValueError,'preceding identity'):
            g.lineage(name,second,result,('0'*64,previous[1]),self.original_imports())
        with self.assertRaisesRegex(ValueError,'predecessor marker'):
            g.lineage(name,second,result,(previous[0],{}),self.original_imports())
        with self.assertRaisesRegex(ValueError,'retry parent'):
            g.lineage(self.names[1],second,result,previous,self.original_imports())
        with self.assertRaisesRegex(ValueError,'missing later compiler coverage'):
            g.lineage(name,second,result,previous,{**self.original_imports(),'Fresh.vo':None})

    def original_imports(self):
        return {m+'.vo':(digest(m.encode()),digest((m+' source').encode())) for m in ('Reuse','Another')}

    def test_pin_review_and_contiguous_roster(self):
        published = self.fixture.published
        for name in g.SERIES:
            for k in [*self.doc['pins'][name],'build.retry.xz']:
                path = g.EVIDENCE/name/k
                original = published[path]
                with self.subTest(path=path),self.assertRaises(ValueError):
                    published[path] = original+b'altered'
                    self.run_action()
                published[path] = original
        del self.doc['superseded'][self.names[1]]
        pin = self.fixture.publish(g.SERIES_DIR/'manifest.json',encode(self.doc))
        with patch.object(g,'SERIES_PIN',pin), self.assertRaisesRegex(ValueError,'unexpected retry series'):
            g.execute('plan',pin)

    def test_retry_plan_must_match_archive_even_when_repinned(self):
        name = self.names[0]
        path = g.EVIDENCE/name/'retry-plan.json'
        wrong = dict(parse(self.fixture.published[path]),pins_sha256='0'*64)
        self.doc['pins'][name]['retry-plan.json'] = self.fixture.publish(path,encode(wrong))
        pin = self.fixture.publish(g.SERIES_DIR/'manifest.json',encode(self.doc))
        with patch.object(g,'SERIES_PIN',pin),self.assertRaisesRegex(ValueError,'wrong retry plan'):
            g.execute('plan',pin)


if __name__ == '__main__':
    unittest.main()
