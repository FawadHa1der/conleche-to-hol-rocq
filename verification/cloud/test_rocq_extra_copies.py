"""Disposable compiler evidence for the source and interrupted full-tar batches."""
from contextlib import ExitStack
import gzip
import io
import os
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import restore_rocq_origins as origins
import rocq_superseded_copies as c
from rocq_diagnostic_archive import digest, encode, parse, Entry
from test_rocq_staged_sources import checked_tree
from test_rocq_worker_guard_copies import summary


def interrupted(root, tree):
    """Add a timed terminal diagnostic to a failed synthetic retry."""
    def doc(path):
        return parse(tree[path].data)
    def put(path, value):
        tree[path] = Entry(0o640,tree[''].mtime,encode(value))
        return digest(tree[path].data)
    ident = doc('identity.json')
    ident['compiler_timing'] = True
    key = put('identity.json',ident)
    result = doc('result.json')
    result['failure'] = 'unexpected compiler failure'
    result['blocked_modules'] = {}
    for path, item in list(tree.items()):
        if path.startswith('evidence/attempt6'):
            tree[path.replace('attempt6','attempt7')] = item
    result['commands'].append({})
    for i,ref in enumerate(result['commands']):
        folder = 'evidence/attempt'+str(i)+'/'
        rc = doc(folder+'receipt.json')
        req = doc(folder+'request.json')
        req['inputs'][str(root/'identity.json')] = key
        if i >= 5:
            req['command'].insert(2,'-time')
        if i == 7:
            # Put the stopped unit after the earlier source error. The
            # synthetic failed unit has no importers in this variant.
            req['command'][-1] = 'Blocked.v'
            req['expected_outputs'] = [str(root/'Blocked.vo')]
            del req['inputs'][str(root/'Failure.v')]
            req['inputs'][str(root/'Blocked.v')] = digest(tree['Blocked.v'].data)
            leader = dict(pid=20,pgrp=20,ppid=1,start_ticks=10)
            rc.update(exit_code=-15,failure='RuntimeError: nonzero command exit',
                      leader=leader,elapsed_seconds=9)
            stop = dict(pid=20,identity=leader,action='operator stop in timed diagnostic',
                        request=str(root/folder/'request.json'),elapsed=8,last='fixture',
                        signal='SIGTERM',log_sha256=digest(b'fixture'),**c.FLAGS)
        rc.update(req)
        rc['evidence_files']['request.json'] = put(folder+'request.json',req)
        ref.update(receipt=str(root/folder/'receipt.json'),receipt_sha256=put(folder+'receipt.json',rc))
        if i == 3:
            put('coqdep.json',dict(doc('coqdep.json'),**ref))
        elif i == 4:
            put('dependency-adjacency.json',dict(doc('dependency-adjacency.json'),**ref))
        elif i == 5:
            put('compiled/Fresh.json',dict(doc('compiled/Fresh.json'),**ref))
        elif i == 6:
            result['failed_modules']['Failure'] = ref
    put('result.json',result)
    return encode(dict(result=dict(exit_code=0,output=encode(stop).decode())))


def unblocked(tree,root):
    plan = parse(tree['source-plan.json'].data)
    plan['modules']['Blocked']['imports'] = []
    adj = parse(tree['dependency-adjacency.json'].data)
    adj['imports']['Blocked'] = []
    def put(path,doc):
        tree[path] = Entry(0o640,tree[''].mtime,encode(doc))
        return digest(tree[path].data)
    key = put('source-plan.json',plan)
    put('dependency-adjacency.json',adj)
    ident = parse(tree['identity.json'].data)
    put('identity.json',dict(ident,plan_sha256=key))
    for i in range(7):
        path = f'evidence/attempt{i}/request.json'
        req = parse(tree[path].data)
        req['inputs'][str(root/'source-plan.json')] = key
        put(path,req)


def archive(name,tree):
    data = io.BytesIO()
    with tarfile.open(fileobj=data,mode='w') as tar:
        for path,item in sorted(tree.items()):
            member = tarfile.TarInfo(name+('/'+path if path else ''))
            member.mode = item.mode
            member.mtime = item.mtime//10**9
            if item.data is None:
                member.type = tarfile.DIRTYPE
                tar.addfile(member)
            else:
                member.size = len(item.data)
                tar.addfile(member,io.BytesIO(item.data))
    return gzip.compress(data.getvalue())


class Failed(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.root = Path(stack.enter_context(tempfile.TemporaryDirectory())).resolve()
        lock = self.root/'proof.lock'
        lock.touch()
        (self.root/'recovery').mkdir()
        self.audit = self.root/c.AUDIT
        self.audit.mkdir()
        self.active = {}
        for m in ('Reuse','Fresh','Another'):
            obj,src = m.encode(),(m+' source').encode()
            (self.audit/(m+'.vo')).write_bytes(obj)
            (self.audit/(m+'.v')).write_bytes(src)
            self.active[m+'.vo'] = (digest(obj),digest(src))
        publications, deps, source, stopped, operator = {}, {}, {}, {}, {}
        self.docs = {}
        self.a,self.b = 'source-v1','verdict-v1'
        self.trees = {}
        def published(key,data):
            self.docs[key] = data
            return digest(data)
        def committed(key,pin):
            data = self.docs[key]
            c.need(digest(data)==pin,'changed publication')
            return data
        for name in (self.a,self.b):
            folder = self.root/name
            tree = self.trees[name] = checked_tree(folder)
            if name == self.b:
                unblocked(tree,folder)
                report = interrupted(folder,tree)
                operator[name] = published(c.EVIDENCE/name/'timed-stop.json',report)
            deps[name] = digest(tree['coqdep.json'].data)
            c.retry.reconstruct(self.root,name,tree)
            for m in ('Another','Fresh','Reuse'):
                (folder/(m+'.vo')).write_bytes(m.encode())
            stamp = tree[''].mtime
            os.utime(folder, ns=(stamp,stamp))
            (source if name == self.a else stopped)[name] = published(
                c.EVIDENCE/name/'build.tar.gz',archive(name,tree))
            launch = encode(dict(tool='exec_command',arguments=dict(
                cmd='--keep-going --compile-only --build '+str(folder)),result=dict(session_id=12)))
            terminal = encode(dict(tool='write_stdin',arguments=dict(session_id=12),result=dict(exit_code=1)))
            publications[name] = tuple(published(c.EVIDENCE/name/k,data) for k,data in
                                       zip(c.REPORTS,(launch,terminal,summary(folder,2,1,5))))
        stack.enter_context(patch.multiple(c,BASE=self.root,DEFAULT_LOCK=lock,PUBLICATIONS=publications,
            SOURCE_TAR=source,STOP_TAR=stopped,TIMED_STOPS=operator,RETRY_COQDEP=deps,committed=committed))
        stack.enter_context(patch.object(c,'recovery_source',return_value=self.active))
        stack.enter_context(patch.object(origins,'TIMED_STOPS',operator))
        self.plans = {}
        self.keys = {}
        for group,key in [('source',c.SOURCE_INDEX),('interrupted',c.STOP_INDEX)]:
            self.plans[group] = plan = c.execute('plan',batch=group)
            self.keys[group] = published(key,encode(plan)+b'\n')

    def update(self,batch,action='retire',apply=True,only=None):
        return c.execute(action,self.keys[batch],apply,only,batch)

    def test_separate_recoveries(self):
        for group,name in [('source',self.a),('interrupted',self.b)]:
            folder = self.root/name
            before = c.retry.scan(folder,objects=True)
            self.assertEqual(self.plans[group]['copies'].keys(),{name})
            self.assertEqual(self.plans[group]['copies'][name].keys(),{'Another.vo'})
            self.assertFalse(self.update(group,apply=False)['applied'])
            self.assertEqual(c.retry.scan(folder,objects=True),before)
            self.assertEqual(self.update(group)['changes'],{name:1})
            self.assertFalse((folder/'Another.vo').exists())
            self.assertTrue((folder/'Reuse.vo').exists())
            self.assertTrue((folder/'Fresh.vo').exists())
            self.assertEqual(self.update(group,apply=False)['bytes'],0)
            self.assertEqual(self.update(group,'restore')['changes'],{name:1})
            self.assertEqual(c.retry.scan(folder,objects=True),before)
            self.assertEqual(self.plans[group],c.execute('plan',batch=group))

    def test_strict_default_cannot_admit_operator_stop(self):
        with self.assertRaises(ValueError):
            c.retry.validate(self.b,self.trees[self.b])
        data = self.docs[c.EVIDENCE/self.b/'timed-stop.json']
        stats = c.retry.validate_interrupted(self.b,self.trees[self.b],data)
        self.assertEqual(stats['operator_stop'],'Blocked')
        self.assertIsNone(stats['resource_stop'])
        with self.assertRaises(ValueError):
            c.retry.validate_interrupted(self.a,self.trees[self.a],data)

    def test_mismatched_stop_even_if_repinned(self):
        path = c.EVIDENCE/self.b/'timed-stop.json'
        raw = parse(self.docs[path])
        stop = parse(raw['result']['output'])
        bad = [dict(pid=21),dict(request='/other'),dict(signal='SIGKILL'),dict(elapsed=10),
               dict(log_sha256='0'*64),dict(last='changed'),dict(full_port_complete=True),
               dict(identity=dict(stop['identity'],start_ticks=11))]
        for change in bad:
            altered = dict(result=dict(exit_code=0,output=encode(dict(stop,**change)).decode()))
            pins = {self.b:digest(encode(altered))}
            with self.subTest(change=change),patch.object(origins,'TIMED_STOPS',pins),self.assertRaises(
                    ValueError):
                c.retry.validate_interrupted(self.b,self.trees[self.b],encode(altered))

    def test_changed_publication(self):
        for path,data in self.docs.items():
            if path in (c.SOURCE_INDEX,c.STOP_INDEX):
                group = 'source' if path==c.SOURCE_INDEX else 'interrupted'
            else:
                group = 'source' if path.parent.name==self.a else 'interrupted'
            self.docs[path] = data+b'changed'
            with self.subTest(path=path),self.assertRaises(ValueError):
                self.update(group)
            self.docs[path] = data

    def test_changed_audit_or_command_input(self):
        (self.audit/'Another.v').write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError,'audit source'):
            self.update('source')
        (self.audit/'Another.v').write_bytes(b'Another source')
        (self.root/self.a/'Reuse.vo').write_bytes(b'changed')
        with self.assertRaisesRegex(ValueError,'altered compiler'):
            self.update('source')
        self.assertTrue((self.root/self.a/'Another.vo').exists())

    def test_reject_wrong_trial_or_group(self):
        for group,wrong in [('source',self.b),('interrupted',self.a)]:
            for name in (wrong,c.AUDIT,'../trial',*c.PROTECTED,*c.TRACE_TAR):
                with self.assertRaises(ValueError):
                    self.update(group,only=name)
        with self.assertRaises(ValueError):
            c.execute('retire',self.keys['source'],True,batch='interrupted')
        with patch.object(c,'PROTECTED',{self.a}),self.assertRaises(ValueError):
            self.update('source')

    def test_crash_recovery(self):
        path = self.root/self.b/'Another.vo'
        path.unlink()
        self.update('interrupted','restore')
        self.assertTrue(path.exists())
        self.assertEqual(c.execute('plan',batch='interrupted'),self.plans['interrupted'])

    def test_probe_failure(self):
        with patch.object(c,'roundtrip',side_effect=OSError),self.assertRaises(OSError):
            self.update('interrupted')
        self.assertTrue((self.root/self.b/'Another.vo').exists())


if __name__ == '__main__':
    unittest.main()
