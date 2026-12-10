"""Additional author cases: pure source/model and guarded exclusively owned /tmp."""
import ast
import copy
import errno
from pathlib import Path
import runpy
import stat
import unittest

HERE=Path(__file__).resolve().parent
M=runpy.run_path(str(HERE/'test_artifact_observer_v2.py'))
R=runpy.run_path(str(HERE/'test_preserved_blocker_regressions_v2.py'))


class AnchorRegressions(unittest.TestCase):
    def test_all_metadata_calls_are_single_component_dir_fd_relative(self):
        capture=next(n for n in M['tree'].body if isinstance(n,ast.ClassDef)and n.name=='_Capture')
        calls=[n for n in ast.walk(capture)if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and n.func.attr in('lstat','readlink')]
        self.assertEqual(len(calls),3)
        for call in calls:
            self.assertEqual(len(call.args),1)
            self.assertIsInstance(call.args[0],ast.Name);self.assertEqual(call.args[0].id,'name')
            self.assertEqual([k.arg for k in call.keywords],['dir_fd'])
        fs=M['FakeFS']();M['N']['_observe_with_ops'](M['catalog'](),fs);self.assertFalse(fs.fds)

    def test_all_ambiguous_root_paths_refuse_without_io(self):
        for path in('//sample','//proc','//sys','//dev','///proc','/sample/../proc','/sample//a','relative','/sample/./a'):
            with self.subTest(path=path):
                fs=M['FakeFS']()
                with self.assertRaises(ValueError):M['N']['_Capture'](fs).bind(path)
                self.assertFalse(fs.audit)

    def test_forbidden_alias_targets_refuse_before_target_metadata(self):
        for target in('/proc/entry','//proc/entry','/sys/entry','/dev/entry','../proc/entry','/proc/../sample/a'):
            with self.subTest(target=target):
                fs=M['FakeFS']();fs.nodes['/sample/link']['target']=target
                with self.assertRaises(ValueError):M['N']['_Capture'](fs).bind('/sample/link')
                self.assertFalse(fs.fds)
                self.assertFalse(any(op in('lstat','readlink')and any(path==root or path.startswith(root+'/')for root in('/proc','/sys','/dev'))for op,path,*args in fs.audit))

    def test_canonical_ancestor_swap_to_symlink_refuses_before_target_metadata(self):
        fs=M['FakeFS']()
        def swap(fs,op,*args):
            if op=='open'and args[0]=='sample':
                fs.hook=None;fs.symlink('/sample','/proc')
        fs.hook=swap
        with self.assertRaises(OSError):M['N']['_Capture'](fs).bind('/sample/a')
        self.assertFalse(fs.fds)
        self.assertFalse(any(op=='lstat'and path.startswith('/proc')for op,path,*args in fs.audit))

    def test_anchored_parent_descriptor_identity_mismatch_closes_both(self):
        fs=M['FakeFS']()
        def swap(fs,op,*args):
            if op=='fstat'and fs.fds[args[0]]['path']=='/sample':
                fs.hook=None;fs.fds[args[0]]['node']=copy.deepcopy(fs.fds[args[0]]['node']);fs.fds[args[0]]['node']['ino']=999
        fs.hook=swap
        with self.assertRaisesRegex(ValueError,'descriptor differs'):M['N']['_Capture'](fs).bind('/sample/a')
        self.assertFalse(fs.fds);self.assertFalse(any(event[0]=='read'for event in fs.audit))

    def test_raw_identity_refuses_alias_parent_without_following_it(self):
        fs=M['FakeFS']();fs.symlink('/sample/alias','/proc')
        with self.assertRaisesRegex(ValueError,'metadata ancestor'):M['N']['_Capture'](fs).raw_identity('/sample/alias/entry')
        self.assertFalse(fs.fds)
        self.assertFalse(any(op=='lstat'and path.startswith('/proc')for op,path,*args in fs.audit))

    def test_supported_lexical_ancestor_alias_has_complete_identity(self):
        fs=M['FakeFS']();fs.symlink('/alias','/sample')
        capture=M['N']['_Capture'](fs)
        target,row=capture.bind('/alias/sub/b')
        capture.complete_paths()
        self.assertEqual(target,'/sample/sub/b');self.assertEqual(row['kind'],'regular')
        self.assertEqual(capture.paths['/alias']['link_target'],'/sample')
        self.assertEqual(capture.paths['/alias/sub']['canonical_path'],'/sample/sub')
        self.assertEqual(set(capture.paths),set(capture.raw));self.assertFalse(fs.fds)

    def test_raw_and_byte_open_parent_close_error_cleanup(self):
        for method in('raw_identity','open_canonical'):
            with self.subTest(method=method):
                fs=M['FakeFS']();capture=M['N']['_Capture'](fs)
                if method=='open_canonical':
                    # Isolate descriptor handoff after bind, keeping production
                    # opener unmodified and using previously captured model rows.
                    capture.bind('/sample/sub/b')
                    capture.bind=lambda p:(p,{**capture.raw[p],'canonical_path':p})
                    capture.raw_identity=lambda p:capture.raw[p]
                original=fs.close;fired=[]
                def close(fd):
                    path=fs.fds[fd]['path'];others=[r['path']for key,r in fs.fds.items()if key!=fd]
                    original(fd)
                    if not fired and path=='/sample'and any(p.startswith('/sample/')for p in others):
                        fired.append(True);raise OSError(errno.EINTR,'model close completed then raised')
                fs.close=close
                with self.assertRaises(OSError):getattr(capture,method)('/sample/sub/b')
                self.assertEqual(fired,[True]);self.assertFalse(fs.fds)


if __name__=='__main__':unittest.main()
