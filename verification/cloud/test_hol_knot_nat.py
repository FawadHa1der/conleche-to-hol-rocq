"""Isolated runner tests using source catalogues and synthetic data only."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import hol_knot_nat as run
import hol_nat_exit as monitor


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
             patch.object(run.knot, 'execute', side_effect=AssertionError):
            for last, counts in [(287,(1,7,3)), (355,(69,294,26))]:
                report = run.static_preview(last)
                self.assertEqual(tuple(report[k] for k in ('sources','exports','declarations')), counts)
                self.assertTrue(report['source_only'] and report['preview_only'])
                self.assertFalse(report['predecessor_checked'] or report['proof_acceptance']
                                 or report['full_port_complete'])
            self.assertEqual(report['observer_sha256'],
                             'b9133e08ea9c23f9cc3b2727118ba390dea39f4be250cec746e847eb60749910')
            self.assertEqual(report['continuation_sha256'],
                             '54897e4a766ce5c0a88d999f29d3aa1a5967a806d6f8bade3d5e14fb7772ac63')
            for last in (286,356):
                with self.assertRaises(ValueError):
                    run.static_preview(last)

    def test_missing_or_partial_authorization(self):
        with patch.object(run, 'prepare', side_effect=AssertionError), \
             patch.object(run.check, 'reconstruct', side_effect=AssertionError), \
             patch.object(run.knot, 'execute', side_effect=AssertionError):
            for args in (['--execute'], ['--check'], ['--through110','A',run.EARLIER[0]],
                         ['--review-sha256','b'*64]):
                with self.assertRaises(ValueError):
                    run.main(args)
        origins = [(Path(str(i)),h) for i,h in enumerate((*run.EARLIER,'a'*64))]
        with patch.object(run,'RESULT286',None), patch.object(run,'REV286',None):
            with self.assertRaisesRegex(ValueError,'not pinned'):
                run.lineage(origins,'b'*64)
        with patch.object(run,'RESULT286','a'*64), patch.object(run,'REV286','b'*64):
            valid = run.lineage(origins,'b'*64)
            self.assertEqual(valid['knot286_result_sha256'],'a'*64)
            self.assertEqual(valid['knot197_review_sha256'],run.previous.REV197)
            for bad in (origins[::-1], origins[:-1], origins[:-1]+[(Path('0'),'a'*64)]):
                with self.assertRaises(ValueError):
                    run.lineage(bad,'b'*64)
            with self.assertRaises(ValueError):
                run.lineage(origins,'c'*64)

    def test_monitor_and_segment_pins(self):
        for path in (Path(monitor.__file__), Path(run.nat.__file__), Path(run.previous.__file__),
                     Path(run.nat.ops.__file__)):
            self.assertEqual(run.sha(path),run.CHECKERS[run.CLOUD/path.name])


class Staging(unittest.TestCase):
    def test_closed_inputs_and_tampering(self):
        root = temp(self)
        payload = {run.ext.BOOT:b'base','a.cmi':b'old','a.cmo':b'first',
                   'b.cmi':b'new','b.cmo':b'second'}
        recorded = {str(root/k):digest(v) for k,v in payload.items()}
        for k,v in payload.items():
            (root/k).write_bytes(v)
        def copy():
            files = {k:v for k,v in payload.items() if not k.startswith('b.')}
            inputs = {}
            run.stage_objects(root,['A','B'],recorded,files,inputs)
            return files,inputs
        staged,inputs = copy()
        self.assertEqual(staged,payload)
        self.assertEqual(set(inputs),{str(root/'b.cmi'),str(root/'b.cmo')})
        for k,v in payload.items():
            (root/k).write_bytes(v+b'!')
            with self.subTest(k=k),self.assertRaises(ValueError):
                copy()
            (root/k).write_bytes(v)
        with self.assertRaises(ValueError):
            run.stage_objects(root,['A','B'],recorded,{run.ext.BOOT:b'other'}, {})
        (root/'a.cmi').rename(root/'elsewhere')
        (root/'a.cmi').symlink_to(root/'elsewhere')
        with self.assertRaisesRegex(ValueError,'aliased'):
            copy()

    def test_batching_and_command_relocation(self):
        old,build = Path('/synthetic/prior'),Path('/synthetic/next')
        def template(u,pp):
            opts = ['-pp','parser'] if pp else []
            return dict(label='compile_'+u, seconds=90,
                        command=['ocamlc','-I',str(old),*opts,'-c',u.lower()+'.ml','-o',u.lower()+'.cmo'],
                        outputs=[str(old/(u.lower()+e)) for e in ('.cmo','.cmi')])
        def fixed(label):
            return dict(label=label,command=[label],outputs=[],seconds=2400 if label=='ocamlrun' else 90)
        original = [fixed('boot'),template(run.post.AUDITOR,True),template(run.post.TERMINAL,False),
                    fixed('link'),fixed('ocamlobjinfo'),fixed('ocamlrun')]
        relocated = run.pins.relocate(original,old,build)
        opens = {'A':[],'B':[],'C':['Source_other']}
        units = [*opens,run.nat.AUDITOR,run.nat.TERMINAL]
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
        paths = [parent/str(i) for i in range(4)]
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
        loaded = ['U'+str(i) for i in range(215)]
        units = ['New'+str(i) for i in range(89)]+[run.post.AUDITOR,run.post.TERMINAL]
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
        origins = list(zip(paths, (*run.EARLIER,digest(result)),strict=True))
        jobs = [dict(command=['ocamlc','-I',str(root)],label='fixture',outputs=[str(root/'foo.cmo')])]
        prep = ({},jobs,files,{}, {}, {root},linked,loaded,units,'log','prefix')
        def reconstruct(where,first,last,restore,audit_run,origin):
            self.assertEqual((where,first,last),(root,198,286))
            self.assertIs(audit_run,run.post.audit_run)
            self.assertEqual(origin,run.previous.lineage(origins[:3]))
            clone = restore(where,last)
            clone[2]['knot-plan.json'] = b'old plan'
            clone[3][str(root/'old')] = 'prior execution only'
            return dict(audit_sha256=digest(b'fixture audit'),runtime_log_sha256=digest(b'fixture log'))
        with patch.object(run,'CLOUD',parent),patch.object(run,'REV286',review_hash), \
             patch.object(run,'RESULT286',digest(result)),patch.object(run.previous,'prepare',return_value=prep), \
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
            self.assertEqual(len(recipe[1]),613)
            self.assertEqual(len(recipe[2]),4+182)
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
        h = 'a'*64
        origins = [(Path(str(i)),v) for i,v in enumerate(run.EARLIER)] + [(root,h)]
        shared = dict(result_sha256=h,audit_sha256='c'*64,plan_sha256=run.PLAN286,
                      runtime_log_sha256='d'*64,commands=83,type_witnesses=0,declarations=29,
                      new_constants=29,full_port_complete=False,proof_acceptance=False)
        checked = dict(**shared,first=198,last=286,exports=321,sources=89,registered_units=734,
                       new_definitions=29,new_types={},audit_reproduced=True,**run.previous.lineage(origins[:3]))
        replay = json.dumps(checked).encode()
        record = dict(**shared,component_replay_accepted=True,previous_review_sha256=run.previous.REV197,
                      mathematical_prefix_before=538,mathematical_prefix_after=627,
                      mathematical_sources_added=89,registered_units_before=643,registered_units_after=734,
                      closed_exports=321,new_basic_definitions=29,new_type_operators=0,
                      preserved_axioms=3,preserved_rewrites=34,source_changes=0,review_sha256=digest(replay),
                      abbreviations=dict(snapshots=92,added=[],full_port_complete=False,
                                         final_names=['nat_pin_set','source_promise_payload','string']))
        raw = json.dumps(record).encode()
        (root/'checked-replay.json').write_bytes(replay)
        (root/'component-review.json').write_bytes(raw)
        for f in ('driver-start.json','driver-exit.json','launch-tool-return.json','driver.log'):
            (root/f).write_bytes(b'fixture')
        end = dict(wait_status=0,exit_code=0,signal=None,result_sha256=h)
        with patch.object(run,'CLOUD',folder),patch.object(run,'REV286',digest(raw)), \
             patch.object(run,'RESULT286',h),patch.object(run.hol_post_exit,'verify',return_value=end) as verify:
            bindings = run.review_inputs(origins,checked)
            self.assertEqual(len(bindings),6)
            self.assertEqual(verify.call_args.args[0][-3:],['--last','286','--execute'])
            (root/'terminal-tool-return.json').write_bytes(b'fixture')
            self.assertEqual(len(run.review_inputs(origins,checked)),7)
            for key,value in [('previous_review_sha256',h),('component_replay_accepted',False),
                              ('source_changes',1),('proof_acceptance',True),('preserved_axioms',4),
                              ('mathematical_prefix_after',626)]:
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
