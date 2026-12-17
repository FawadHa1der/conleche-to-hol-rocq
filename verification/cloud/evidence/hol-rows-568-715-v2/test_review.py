"""Offline check of the retry reviewer using published requests and synthetic exits."""
from contextlib import redirect_stderr
import gzip
import io
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import review as r


class Retry(unittest.TestCase):
    def test_replay_scope(self):
        with patch.object(r.base, 'predecessor', side_effect=AssertionError):
            preview = r.offline()
        self.assertEqual(preview['source_changes'],1)
        self.assertEqual(preview['statements_changed'],0)
        self.assertEqual((preview['source_bytes'],preview['staged_source_bytes']),(542593,542934))
        self.assertEqual((preview['expected_commands'],preview['exports'],preview['declarations']),(139,453,47))
        self.assertFalse(preview['proof_acceptance'] or preview['full_port_complete']
                         or preview['component_replay_accepted'] or preview['predecessor_checked'])
        self.assertEqual(preview['tactic_changes'],r.CHANGES)
        self.assertEqual(preview['plan_sha256'],r.c.PLAN_SHA)
        for argv in (['--version','1'],['--version','3'],['--last','568'],['--last','714']):
            with self.subTest(argv=argv),redirect_stderr(io.StringIO()),self.assertRaises(SystemExit):
                r.main(argv)

    def test_files_and_plan(self):
        prefix = r.c.preview_prefix(715)
        first, before, *left = r.c.recipe(prefix)
        plan, after, *right = r.recipe(prefix)
        self.assertEqual(left,right)
        self.assertEqual(first,plan)
        self.assertEqual({name for name in before if before[name] != after[name]},{r.NAME})
        self.assertEqual(r.c.digest(before[r.NAME]),r.SOURCE_SHA)
        self.assertEqual(r.c.digest(after[r.NAME]),r.STAGED_SHA)
        with patch.object(r,'STAGED_SHA',r.SOURCE_SHA),self.assertRaises(ValueError):
            r.recipe(prefix)
        with patch.object(r,'CHANGES',r.CHANGES[::-1]),self.assertRaisesRegex(ValueError,'proof sites'):
            r.recipe(prefix)

    def test_retry_metadata(self):
        checked = r.summary()
        r.check_summary(checked)
        for name,value in (('source_changes',True),('source_changes',0),('changed_module','other'),
                           ('staged_source_sha256',r.SOURCE_SHA),('original_source_sha256',r.STAGED_SHA),
                           ('tactic_changes',r.CHANGES[:-1])):
            with self.subTest(key=name),self.assertRaises(ValueError):
                r.check_summary(dict(checked,**{name:value}))
            with self.assertRaises(ValueError):
                r.check_summary({k:v for k,v in checked.items() if k != name})

    def test_control_pins(self):
        r.checker_pins()
        for path in r.EXTRA:
            with self.subTest(path=path),patch.dict(r.EXTRA,{path:'0'*64}),self.assertRaisesRegex(
                    ValueError,'reviewed input'):
                r.checker_pins()
        with patch.object(r,'OLD_DRIVER','f'*64),self.assertRaises(ValueError):
            r.checker_pins()
        with patch.object(r,'REQUEST_SHA','0'*64),self.assertRaises(ValueError):
            r.baseline()

    def test_real_monitor_argv_with_synthetic_status(self):
        prev = r.base.prior_checker()
        supervisor = r.checker_pins()
        proxy = r.RetryExit(prev,supervisor)
        result = 'a'*64
        argv = ['verification/cloud/hol_knot_irun.py','--build',str(r.BUILD),*prev.THROUGH,
                '--through355',str(prev.PRIOR),prev.RESULT355,
                '--through567',str(r.base.PRIOR),r.base.RESULT567,
                '--review-sha256',r.base.REV567,'--last','715']
        good = dict(wait_status=0,exit_code=0,signal=None,result_sha256=result)
        with patch.object(supervisor,'verify',return_value=good) as verify:
            proxy.exit_status(r.base.hol_irun_exit,argv,result)
            verify.assert_called_once_with([sys.executable,'-B','-u',supervisor.DRIVER,*argv[1:],'--execute'])
            for bad in [argv[:-1]+['714'],[argv[0],argv[1],str(r.ORIGINAL),*argv[3:]],argv+['--execute']]:
                with self.assertRaisesRegex(ValueError,'different original launch'):
                    proxy.exit_status(r.base.hol_irun_exit,bad,result)
            with self.assertRaises(ValueError):
                proxy.exit_status(Mock(),argv,result)
            for change in (dict(result_sha256='b'*64),dict(signal=9),dict(wait_status=256),dict(exit_code=1)):
                verify.return_value = dict(good,**change)
                with self.assertRaisesRegex(ValueError,'bad exit'):
                    proxy.exit_status(r.base.hol_irun_exit,argv,result)

    def test_exact_input_comparison(self):
        # Only Git evidence is read. The prior requests describe paths in
        # production builds but none of those paths is opened by this test.
        old = r.base.PRIOR
        frozen = r.pinned(r.base.FOLDER/'request.gz',
                          '38d0c25473201e001c8fc57555f4476422951c551ba4487c802b9ad58e3ec467')
        inputs = json.loads(gzip.decompress(frozen))['inputs']
        trial = r.baseline()
        path, = [p for p in trial['inputs'] if p.startswith(str(old)+'/evidence/') and p.endswith('/command.log')]
        def inherited(k):
            return Path(k).parent == old and Path(k).name != r.base.ext.BOOT.replace('.ml','.cmo') and k.endswith('.cmo')
        loaded = sorted([Path(k).stem for k in inputs if inherited(k)],
                        key=lambda stem: str(old/(stem+'.cmo')) in trial['inputs'])
        self.assertEqual(len(loaded),591)
        self.assertEqual(sum(str(old/(stem+'.cmo')) in trial['inputs'] for stem in loaded),214)
        prior = dict(inputs=inputs,loaded_units=loaded,audit_sha256=trial['inputs'][str(old/'knot-audit.json')])
        plan, files, units, _, _ = r.recipe(r.c.preview_prefix(715))
        # The bootstrap is made of the previous live bytes and the same control
        # fragment. Substitute only its digest in this offline inventory test.
        prev = r.base.prior_checker()
        expected = r.base.inventory(prev,prior,Path(path),trial['inputs'][path],r.BUILD,
                                    plan,files,r.OLD_DRIVER)
        bootstrap = r.base.ext.BOOT
        expected[str(r.BUILD/bootstrap)] = trial['inputs'][str(r.ORIGINAL/bootstrap)]
        generated = {str(r.BUILD/(u.lower()+ext)) for u in units+[Path(bootstrap).stem]
                     for ext in ('.cmi','.cmo')} | {str(r.BUILD/'stage2-baseline.byte')}
        runtime = [t.replace(str(r.ORIGINAL),str(r.BUILD)) for t in trial['command']]
        jobs = [('generated',[],generated)]+[('stub',[],set())]*137+[('ocamlrun',runtime,set())]
        extended = r.inventory(expected,jobs)
        self.assertEqual(len(extended)+len(generated),6653)
        self.assertEqual(extended[str(r.BUILD/r.NAME)],r.STAGED_SHA)
        self.assertEqual(extended[str(r.CLOUD.parents[1]/'hol-light'/r.NAME)],r.SOURCE_SHA)
        self.assertEqual(extended[str(r.base.DRIVER)],r.OLD_DRIVER)
        self.assertEqual({path:extended[str(path)] for path in r.EXTRA},r.EXTRA)
        for item in (r.BUILD/r.NAME,r.BUILD/'knot-plan.json',r.base.DRIVER,r.base.MONITOR):
            bad = dict(expected)
            bad[str(item)] = '0'*64
            with self.subTest(item=item),self.assertRaises(ValueError):
                r.inventory(bad,jobs)
        for bad in (jobs[:-1],jobs[:-1]+[('ocamlrun',trial['command'],set())],
                    [jobs[0],jobs[0],*jobs[2:]]):
            with self.assertRaises(ValueError):
                r.inventory(expected,bad)


if __name__ == '__main__':
    unittest.main()
