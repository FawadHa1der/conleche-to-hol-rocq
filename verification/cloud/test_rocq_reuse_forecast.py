"""Small disposable fixture builds. Tools are plain, non-executable files."""
from contextlib import redirect_stdout, redirect_stderr
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import rocq_reuse_forecast as f


def save(path, document):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(f.delta.encode(document))


class Forecast(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.prefix = self.root / 'prefix'
        for path in f.inc.runtime_paths(self.prefix).values():
            Path(path).mkdir(parents=True, exist_ok=True)
        (self.prefix / 'bin').mkdir()
        for name in ('coqc', 'coqchk', 'coqdep', 'ocamlc'):
            (self.prefix / 'bin' / name).write_text('fixture ' + name)
        self.tools = f.inventory(self.prefix)
        graph = {'A': [], 'B': ['A'], 'C': ['B'], 'D': ['B']}
        entries = {}
        self.sources = self.root / 'sources'
        self.sources.mkdir()
        for name, deps in graph.items():
            src = self.sources / (name + '.v')
            src.write_text(f'fixture {name}')
            entries[name] = {'sha256': f.inc.sha(src), 'imports': deps, 'path': str(src)}
        self.plan = dict(order=list(graph), modules=entries, module_count=len(entries),
                         targets=['B', 'C', 'D'], **f.inc.FLAGS)
        self.planfile = self.root / 'plan.json'
        save(self.planfile, self.plan)
        self.first = self.make_origin('first')

    def make_origin(self, tag, differing=()):
        dest = self.root / tag
        save(dest / 'source-plan.json', self.plan)
        tools, libraries, runtime = self.tools
        save(dest / 'identity.json', {
            'plan_sha256': f.inc.sha(dest / 'source-plan.json'), 'runtime': runtime,
            'tool_sha256': tools, 'library_sha256': libraries})
        for n in self.plan['order']:
            entry = self.plan['modules'][n]
            source, obj = dest / (n+'.v'), dest / (n+'.vo')
            source.write_bytes(Path(entry['path']).read_bytes())
            obj.write_text('object '+n+(tag if n in differing else ''))
            inputs = [source]+[dest/(d+'.vo') for d in entry['imports']]
            executable = self.prefix / 'bin/coqc'
            receipt = dest / 'evidence' / n / 'receipt.json'
            save(receipt, {
                'command': f.inc.compiler_command(executable, n, {}),
                'status': 'command_passed_not_proof_accepted', 'exit_code': 0, 'failure': None,
                'runner_sha256': f.inc.HELPERS[str(f.inc.CLOUD/'linux_job.py')],
                'cwd': str(dest), 'inputs': {str(p): f.inc.sha(p) for p in inputs},
                'executable': {'path': str(executable), 'sha256': f.inc.sha(executable)},
                'expected_outputs': [str(obj)], 'outputs': {str(obj): f.inc.sha(obj)},
                'evidence_files': {}, **f.inc.FLAGS})
            save(dest / 'compiled' / (n+'.json'), {
                'receipt': str(receipt), 'receipt_sha256': f.inc.sha(receipt),
                'source_sha256': f.inc.sha(source), 'object_sha256': f.inc.sha(obj)})
        return dest

    def run_plan(self, *paths, **kwargs):
        origins = f.inc.Origins(paths, *self.tools)
        return f.forecast(self.plan, origins, 'main', root=self.root, **kwargs)

    def test_roots_and_shared_work(self):
        r = self.run_plan()
        self.assertEqual(r['minimal_roots'], ['C','D'])
        self.assertEqual(r['graph_roots_with_work'], ['C','D'])
        self.assertEqual([t['extra_in_order'] for t in r['targets']], [2,1,1])
        self.assertEqual([t['compile_budget'] for t in r['targets']], [2,3,3])
        self.assertEqual([t['unique_to_target'] for t in r['targets']], [0,1,1])
        self.assertEqual(r['shared_new'], 2)
        self.assertEqual(r['new_by_target_set'][0], {'targets':['B','C','D'], 'modules':['A','B']})
        self.assertEqual((r['definite_compile_if_reached'], r['conditional']), (4,0))

    def test_priority_and_shadowed_receipts(self):
        second = self.make_origin('second')
        for p,q in ((self.first,second),(second,self.first)):
            r=self.run_plan(p,q,details=True)
            self.assertEqual(r['active_origins'], {str(p): 4})
            self.assertEqual(r['redundant_origins_in_order'], [str(q)])
            self.assertEqual(r['targets'][0]['origins'], {str(p): 2})
            self.assertEqual(r['selected']['B']['object_sha256'],f.inc.sha(p/'B.vo'))
            self.assertEqual(r['graph_roots_with_work'], [])
            self.assertFalse(any(r[k] for k in ('full_port_complete','proof_acceptance','proof_job_run')))

    def test_missing_marker_and_conditional_only_origin(self):
        (self.first/'compiled/A.json').unlink()
        r=self.run_plan(self.first)
        self.assertEqual((r['selectable'],r['definite_compile_if_reached'],r['conditional']), (0,1,3))
        self.assertEqual(r['pending']['B']['unknown_inputs'], ['A'])
        self.assertEqual(r['conditional_only_origins'], [str(self.first)])
        self.assertEqual(r['redundant_origins_in_order'], [])
        self.assertEqual(r['pending']['C']['unknown_inputs'], ['B'])

    def test_incompatible_dependency_digest_and_fallback(self):
        second = self.make_origin('second', differing={'A'})
        (self.first/'compiled/B.json').unlink()
        r=self.run_plan(self.first,second)
        self.assertEqual((r['selectable'],r['conditional']), (1,2))
        self.assertEqual(r['pending']['B']['reason'], 'no_selectable_receipt')
        self.assertEqual(r['active_origins'], {str(self.first): 1})
        third=self.make_origin('third')
        r=self.run_plan(self.first,second,third)
        self.assertEqual(r['active_origins'], {str(self.first): 3, str(third): 1})
        self.assertEqual(r['redundant_origins_in_order'],[str(second)])

    def test_corrupt_marker_fails_closed_even_with_alternative(self):
        second=self.make_origin('second')
        (self.first/'B.vo').write_bytes(b'wrong')
        with self.assertRaisesRegex(RuntimeError, 'B: rejected origin'):
            self.run_plan(self.first,second)
        self.assertEqual(self.run_plan(second,self.first)['selectable'],4)

    def test_failed_receipt_rejected(self):
        m=self.first/'compiled/A.json'
        marker=json.loads(m.read_bytes())
        path=Path(marker['receipt'])
        r=json.loads(path.read_bytes())
        r['exit_code']=1
        save(path,r)
        save(m,dict(marker,receipt_sha256=f.inc.sha(path)))
        with self.assertRaisesRegex(RuntimeError,'did not succeed'):
            self.run_plan(self.first)

    def test_changed_source_and_toolchain(self):
        path=self.sources/'A.v'
        path.write_bytes(b'new')
        with self.assertRaisesRegex(RuntimeError,'selected source changed'):
            self.run_plan(self.first)
        self.plan['modules']['A']['sha256']=f.inc.sha(path)
        self.assertEqual(self.run_plan(self.first)['selectable'],0)
        (self.prefix/'bin/coqc').write_bytes(b'changed')
        with self.assertRaisesRegex(RuntimeError,'toolchain/runtime differs'):
            f.inc.Origins([self.first],*f.inventory(self.prefix))

    def test_subset_rejection_and_independent_branch(self):
        (self.sources/'D.v').unlink()
        r=self.run_plan(self.first,requested=['C'])
        self.assertEqual((r['selectable'],r['modules']), (3,3))
        for invalid in (['C','C'],['Unknown']):
            with self.assertRaisesRegex(RuntimeError,'requested target'):
                self.run_plan(self.first,requested=invalid)
        with self.assertRaisesRegex(RuntimeError,'duplicate origin'):
            self.run_plan(self.first,self.first,requested=['C'])
        with self.assertRaises(FileNotFoundError):
            self.run_plan(self.first)

    def test_delta_and_full_plan_pins(self):
        raw=self.planfile.read_bytes()
        base=self.root/'base.json'
        save(base,dict(self.plan,targets=['C','D']))
        pins=self.root/'pins.json'
        save(pins,{n:r['sha256'] for n,r in self.plan['modules'].items()})
        packed=self.root/'delta.json'
        delta=f.delta.pack(base.read_bytes(),raw,pins.read_bytes())
        save(packed,delta)
        self.assertEqual(f.read_plan(packed,base), f.read_plan(self.planfile,pins=pins))
        with self.assertRaisesRegex(RuntimeError,'base-plan'):
            f.read_plan(packed)
        save(packed,dict(delta,plan_sha256='0'*64))
        with self.assertRaisesRegex(ValueError,'differ'):
            f.read_plan(packed,base)
        save(pins,{})
        with self.assertRaisesRegex(RuntimeError,'pins'):
            f.read_plan(self.planfile,pins=pins)
        save(self.planfile,dict(self.plan,proof_acceptance=True))
        with self.assertRaisesRegex(ValueError,'provisional'):
            f.read_plan(self.planfile)

    def test_cycle_rejected(self):
        self.plan['modules']['A']['imports']=['B']
        with self.assertRaisesRegex(RuntimeError,'non-topological'):
            self.run_plan(self.first)

    def test_frozen_profile_keeps_required_targets(self):
        entries=self.plan['modules']
        with patch.object(f.inc,'RETURN_TARGETS',set(self.plan['targets'])), \
             patch.object(f.inc,'RETURN_CLOSURE_SHA256',f.inc.closure_digest(entries,self.plan['targets'])):
            roots,allowed=f.check_profile('agua-return',entries,self.plan['targets'])
            self.assertEqual(roots,['C','D'])
            self.assertEqual(allowed,self.plan['targets'])
            with self.assertRaisesRegex(RuntimeError,'ten return targets'):
                f.check_profile('agua-return',entries,['D'])

    def test_cli_is_read_only(self):
        args=['--plan',str(self.planfile),'--profile','main','--origin',str(self.first),
              '--prefix',str(self.prefix)]
        out,err=io.StringIO(),io.StringIO()
        with redirect_stdout(out),redirect_stderr(err),self.assertRaises(SystemExit):
            f.main(args)
        self.assertIn('outside allowed roots',err.getvalue())
        self.assertEqual(out.getvalue(),'')
        def snapshot():
            return {str(p):f.inc.sha(p) for p in self.root.rglob('*') if p.is_file()}
        before=snapshot()
        with redirect_stdout(out),patch('subprocess.Popen',side_effect=AssertionError):
            f.main(args+['--source-root',str(self.sources)])
        self.assertEqual(json.loads(out.getvalue())['selectable'],4)
        self.assertEqual(snapshot(),before)


if __name__=='__main__':
    unittest.main()
