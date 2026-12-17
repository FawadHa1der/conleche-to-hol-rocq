"""Isolated runner tests using source catalogues and synthetic data only."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import hol_knot_lfp as run
import hol_lfp_exit as monitor


EARLIER = (*run.previous.EARLIER, run.previous.RESULT286)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def temp(test):
    parent = Path(__file__).resolve().parent
    folder = tempfile.TemporaryDirectory(dir=None if parent == run.CLOUD else parent)
    test.addCleanup(folder.cleanup)
    return Path(folder.name)


class Preview(unittest.TestCase):
    def test_boundaries(self):
        with patch.object(run.previous, 'prepare', side_effect=AssertionError), \
             patch.object(run.current, 'execute', side_effect=AssertionError), \
             patch.object(run.knot, 'execute', side_effect=AssertionError):
            for last, counts in [(356,(1,6,1)), (567,(212,810,107))]:
                report = run.static_preview(last)
                self.assertEqual(tuple(report[k] for k in ('sources','exports','declarations')), counts)
                self.assertTrue(report['source_only'] and report['preview_only'])
                self.assertFalse(report['predecessor_checked'] or report['proof_acceptance']
                                 or report['full_port_complete'])
            self.assertEqual(report['observer_sha256'],
                             '68de4b3eb1dd12431c3d4883d38ebe02ba2595ac670921861df03064f7cf42b2')
            self.assertEqual(report['continuation_sha256'],
                             'c1f7c32cf880d27616745e334404efebfce7495d1eae9790b86f6cd3e816b336')
            for last in (355,568):
                with self.assertRaises(ValueError):
                    run.static_preview(last)

    def test_missing_or_partial_authorization(self):
        with patch.object(run, 'prepare', side_effect=AssertionError), \
             patch.object(run.check, 'reconstruct', side_effect=AssertionError), \
             patch.object(run.current, 'reconstruct', side_effect=AssertionError), \
             patch.object(run.current, 'execute', side_effect=AssertionError), \
             patch.object(run.knot, 'execute', side_effect=AssertionError):
            for args in (['--execute'], ['--check'], ['--through110','A',EARLIER[0]],
                         ['--review-sha256','b'*64]):
                with self.assertRaises(ValueError):
                    run.main(args)
        origins = [(Path(str(i)),h) for i,h in enumerate((*EARLIER,run.RESULT355))]
        valid = run.lineage(origins,run.REV355)
        self.assertEqual(valid['knot355_result_sha256'],run.RESULT355)
        self.assertEqual(valid['knot286_review_sha256'],run.previous.REV286)
        for bad in (origins[::-1], origins[:-1], origins[:-1]+[(Path('0'),run.RESULT355)]):
            with self.assertRaises(ValueError):
                run.lineage(bad,run.REV355)
        for i in range(len(origins)):
            bad = origins.copy()
            bad[i] = (bad[i][0],'0'*64)
            with self.assertRaises(ValueError):
                run.lineage(bad,run.REV355)
        with self.assertRaises(ValueError):
            run.lineage(origins,'c'*64)

    def test_monitor_and_segment_pins(self):
        for module in (monitor, run.nat, run.lfp, run.previous):
            path = Path(module.__file__)
            self.assertEqual(run.sha(path),run.CHECKERS[run.CLOUD/path.name])


class Staging(unittest.TestCase):
    def test_batching_and_command_relocation(self):
        old,build = Path('/synthetic/prior'),Path('/synthetic/next')
        def template(u,pp):
            opts = ['-pp','parser'] if pp else []
            return dict(label='compile_'+u, seconds=90,
                        command=['ocamlc','-I',str(old),*opts,'-c',u.lower()+'.ml','-o',u.lower()+'.cmo'],
                        outputs=[str(old/(u.lower()+e)) for e in ('.cmo','.cmi')])
        def fixed(label):
            return dict(label=label,command=[label],outputs=[],seconds=2400 if label=='ocamlrun' else 90)
        original = [fixed('boot'),template(run.nat.AUDITOR,True),template(run.nat.TERMINAL,False),
                    fixed('link'),fixed('ocamlobjinfo'),fixed('ocamlrun')]
        relocated = run.pins.relocate(original,old,build)
        opens = {'A':[],'B':[],'C':['Source_other']}
        units = [*opens,run.lfp.AUDITOR,run.lfp.TERMINAL]
        jobs = run.schedule(build,relocated,units,opens)
        self.assertEqual(jobs[1]['label'],'compile_A_through_B')
        self.assertEqual(jobs[1]['command'][-3:],['-c','a.ml','b.ml'])
        self.assertIn('Source_other',jobs[2]['command'])
        self.assertIn('-pp',jobs[-5]['command'])
        self.assertNotIn('-pp',jobs[-4]['command'])
        self.assertEqual(jobs[-3:],relocated[-3:])
        self.assertNotIn(str(old),str(jobs))
        self.assertIn(str(old),str(original))
        with self.assertRaises(ValueError):
            run.schedule(build,relocated,units[:-1],opens)
        relocated[-1]['seconds']=100
        with self.assertRaises(ValueError):
            run.schedule(build,relocated,units,opens)


class Predecessor(unittest.TestCase):
    def test_reconstruction_relocation_and_isolation(self):
        parent = temp(self)
        paths = [parent/str(i) for i in range(5)]
        for p in paths:
            p.mkdir()
        root = paths[-1]
        build = parent/'new'
        folder = parent/'evidence'/root.name
        folder.mkdir(parents=True)
        review_hash = digest(b'review')
        report = folder/'component-review.json'
        report.write_bytes(b'review')
        linked = ['L'+str(i) for i in range(428)]
        loaded = ['U'+str(i) for i in range(306)]
        units = ['New'+str(i) for i in range(69)]+[run.nat.AUDITOR,run.nat.TERMINAL]
        files = {run.ext.BOOT:b'prefix'}
        recorded = {str(root/run.ext.BOOT):digest(b'prefix')}
        (root/run.ext.BOOT).write_bytes(b'prefix')
        for u in loaded+units:
            for suffix in ('.cmi','.cmo'):
                name = u.lower()+suffix
                data = name.encode()
                if u in loaded:
                    files[name] = data
                recorded[str(root/name)] = digest(data)
                (root/name).write_bytes(data)
        source = dict(baseline_units=linked,loaded_units=loaded+units,inputs=recorded,
                      commands=[dict(attempt=str(root))])
        (root/'command.log').write_bytes(b'fixture log')
        (root/'knot-audit.json').write_bytes(b'fixture audit')
        result = json.dumps(source).encode()
        (root/'knot-result.json').write_bytes(result)
        origins = list(zip(paths, (*EARLIER,digest(result)),strict=True))
        jobs = [dict(command=['ocamlc','-I',str(root)],label='fixture',outputs=[str(root/'foo.cmo')])]
        prep = ({},jobs,files,{}, {}, {root},linked,loaded,units,'log','prefix')
        def reconstruct(where,first,last,restore,audit_run,origin):
            self.assertEqual((where,first,last),(root,287,355))
            self.assertIs(audit_run,run.nat.audit_run)
            self.assertEqual(origin,run.previous.lineage(origins[:-1],run.previous.REV286))
            clone = restore(where,last)
            clone[2]['knot-plan.json'] = b'old plan'
            clone[3][str(root/'old')] = 'prior execution only'
            return dict(audit_sha256=digest(b'fixture audit'),runtime_log_sha256=digest(b'fixture log'))
        with patch.object(run,'CLOUD',parent),patch.object(run,'REV355',review_hash), \
             patch.object(run,'RESULT355',digest(result)),patch.object(run.previous,'prepare',return_value=prep), \
             patch.object(run.check,'reconstruct',side_effect=reconstruct) as check, \
             patch.object(run,'review_inputs',return_value={report:review_hash}):
            recipe = run.reviewed_recipe(build,origins,review_hash)
            self.assertEqual(check.call_count,1)
            self.assertEqual(recipe[0][0]['command'][-1],str(build))
            self.assertEqual(recipe[4],{build})
            self.assertEqual(recipe[6],loaded+units)
            self.assertEqual(recipe[7],root/'command.log')
            self.assertEqual(recipe[8],'prefix')
            self.assertNotIn('knot-plan.json',recipe[1])
            self.assertNotIn(str(root/'old'),recipe[2])
            self.assertEqual(len(recipe[1]),755)
            self.assertEqual(len(recipe[2]),4+142)
            self.assertEqual(recipe[2][str(report)],review_hash)
            self.assertEqual(recipe[2][str(root/'new0.cmi')],digest(b'new0.cmi'))
            self.assertNotIn(str(root/'u0.cmi'),recipe[2])
            self.assertFalse(build.exists())
            with self.assertRaises(ValueError):
                run.reviewed_recipe(root,origins,review_hash)

    def test_audit_review_and_exit_join(self):
        folder = temp(self)
        root = folder/'evidence'/'prior'
        root.mkdir(parents=True)
        folder355 = run.CLOUD/'evidence'/'hol-rows-287-355-v1'
        raw = run.checked_bytes(folder355/'component-review.json',run.REV355)
        record = json.loads(raw)
        replay = run.checked_bytes(folder355/'checked-replay.json',record['review_sha256'])
        checked = json.loads(replay)
        h = run.RESULT355
        origins = [(Path(str(i)),v) for i,v in enumerate(EARLIER)] + [(root,h)]
        (root/'checked-replay.json').write_bytes(replay)
        (root/'component-review.json').write_bytes(raw)
        for f in ('driver-start.json','driver-exit.json','launch-tool-return.json','driver.log'):
            (root/f).write_bytes(b'fixture')
        end = dict(wait_status=0,exit_code=0,signal=None,result_sha256=h)
        with patch.object(run,'CLOUD',folder),patch.object(run.hol_nat_exit,'verify',return_value=end) as verify:
            bindings = run.review_inputs(origins,checked)
            self.assertEqual(len(bindings),6)
            self.assertEqual(verify.call_args.args[0][-3:],['--last','355','--execute'])
            (root/'terminal-tool-return.json').write_bytes(b'fixture')
            self.assertEqual(len(run.review_inputs(origins,checked)),7)
            for key,value in [('previous_review_sha256',h),('component_replay_accepted',False),
                              ('source_changes',1),('proof_acceptance',True),('preserved_axioms',4),
                              ('mathematical_prefix_after',695),('multi_types',[])]:
                with self.subTest(key=key),self.assertRaises(ValueError):
                    run.check_review({**record,key:value},checked,origins)
            for key,value in [('audit_reproduced',False),('full_port_complete',True),
                              ('knot166_result_sha256','0'*64),('plan_sha256','0'*64)]:
                with self.subTest(key=key),self.assertRaises(ValueError):
                    run.check_review(record,{**checked,key:value},origins)
            with patch.dict(end,signal=9),self.assertRaises(ValueError):
                run.review_inputs(origins,checked)
            (root/'checked-replay.json').write_bytes(replay+b' ')
            with self.assertRaises(ValueError):
                run.review_inputs(origins,checked)


if __name__ == '__main__':
    unittest.main()
