"""Isolated runner tests using source catalogues and synthetic data only."""
from io import BytesIO
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import hol_knot_decoder as run
import hol_decoder_exit as monitor


EARLIER = (*run.nat.EARLIER, run.nat.RESULT286, run.previous.previous.RESULT355, run.previous.RESULT567)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def temp(test):
    parent = Path(__file__).resolve().parent
    folder = tempfile.TemporaryDirectory(dir=None if parent == run.CLOUD else parent)
    test.addCleanup(folder.cleanup)
    return Path(folder.name)


class Preview(unittest.TestCase):
    def test_boundaries(self):
        with patch.object(run.retry, 'prepare', side_effect=AssertionError), \
             patch.object(run.current, 'execute', side_effect=AssertionError), \
             patch.object(run.knot, 'execute', side_effect=AssertionError):
            for last, counts in [(716,(1,4,2)), (1001,(286,776,98))]:
                report = run.static_preview(last)
                self.assertEqual(tuple(report[k] for k in ('sources','exports','declarations')), counts)
                self.assertTrue(report['source_only'] and report['preview_only'])
                self.assertFalse(report['predecessor_checked'] or report['proof_acceptance']
                                 or report['full_port_complete'])
            self.assertEqual(report['observer_sha256'],
                             'c4009d6da23f23e931d6d692fd6b49053a0e2f1995374d58504c0e80c1a790d3')
            self.assertEqual(report['continuation_sha256'],
                             '8e296e325189caa9c58827790896ac797fd5658b5c3cdf9fd343322719d34864')
            self.assertEqual(report['inductive_relations'], [])
            self.assertEqual(report['relation_witnesses'], 0)
            for last in (715,1002,716.0,True):
                with self.assertRaises(ValueError):
                    run.static_preview(last)

    def test_missing_or_partial_authorization(self):
        with patch.object(run, 'prepare', side_effect=AssertionError), \
             patch.object(run.current, 'reconstruct', side_effect=AssertionError), \
             patch.object(run.current, 'execute', side_effect=AssertionError), \
             patch.object(run.knot, 'execute', side_effect=AssertionError):
            for args in (['--execute'], ['--check'], ['--through110','A',EARLIER[0]],
                         ['--review-sha256','b'*64]):
                with self.assertRaises(ValueError):
                    run.main(args)

    @patch.object(run, 'RESULT715', 'd'*64)
    @patch.object(run, 'REV715', 'f'*64)
    def test_seven_origins(self):
        origins = [(Path(str(i)),h) for i,h in enumerate((*EARLIER,run.RESULT715))]
        valid = run.lineage(origins,run.REV715)
        self.assertEqual(valid['knot715_result_sha256'],run.RESULT715)
        self.assertEqual(valid['knot567_review_sha256'],run.previous.REV567)
        for bad in (origins[::-1], origins[:-1], origins[:-1]+[(Path('0'),run.RESULT715)]):
            with self.assertRaises(ValueError):
                run.lineage(bad,run.REV715)
        for i in range(len(origins)):
            bad = origins.copy()
            bad[i] = (bad[i][0],'0'*64)
            with self.assertRaises(ValueError):
                run.lineage(bad,run.REV715)
        with self.assertRaises(ValueError):
            run.lineage(origins,'c'*64)

    def test_monitor_and_segment_pins(self):
        for module in (monitor, run.irun, run.irun.sources, run.irun.audit, run.decoder, run.previous):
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
        original = [fixed('boot'),template(run.irun.AUDITOR,True),template(run.irun.TERMINAL,False),
                    fixed('link'),fixed('ocamlobjinfo'),fixed('ocamlrun')]
        relocated = run.pins.relocate(original,old,build)
        opens = {'A':[],'B':[],'C':['Source_other']}
        units = [*opens,run.decoder.AUDITOR,run.decoder.TERMINAL]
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
        paths = [parent/str(i) for i in range(7)]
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
        loaded = ['U'+str(i) for i in range(591)]
        units = ['New'+str(i) for i in range(148)]+[run.irun.AUDITOR,run.irun.TERMINAL]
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
        def reconstruct(where,last,restore,origin):
            self.assertEqual((where,last),(root,715))
            self.assertEqual(origin,run.previous.lineage(origins[:-1],run.previous.REV567))
            clone = restore(where,last)
            clone[2]['knot-plan.json'] = b'old plan'
            clone[3][str(root/'old')] = 'prior execution only'
            return dict(audit_sha256=digest(b'fixture audit'),runtime_log_sha256=digest(b'fixture log'))
        with patch.object(run,'CLOUD',parent),patch.object(run,'REV715',review_hash), \
             patch.object(run,'RESULT715',digest(result)),patch.object(run.retry,'prepare',return_value=prep), \
             patch.object(run.retry,'reconstruct',side_effect=reconstruct) as check, \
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
            self.assertEqual(len(recipe[1]),1483)
            self.assertEqual(len(recipe[2]),4+300)
            self.assertEqual(recipe[2][str(report)],review_hash)
            self.assertEqual(recipe[2][str(root/'new0.cmi')],digest(b'new0.cmi'))
            self.assertNotIn(str(root/'u0.cmi'),recipe[2])
            self.assertFalse(build.exists())
            with self.assertRaises(ValueError):
                run.reviewed_recipe(root,origins,review_hash)

    @patch.object(run,'RESULT715','e'*64)
    def test_audit_review_and_exit_join(self):
        folder = temp(self)
        root = folder/'evidence'/'prior'
        root.mkdir(parents=True)
        h = run.RESULT715
        evidence = folder/'prior'
        evidence.mkdir()
        proofs = {key: key.encode().hex() for key in ('rules','induct','cases')}
        saved = json.dumps(dict(auxiliary_witnesses=proofs)).encode()
        (evidence/'knot-audit.json').write_bytes(saved)
        previous = [(Path(str(i)),v) for i,v in enumerate(EARLIER)]
        common = dict(**run.retry.tactics.changes(), first=568, last=715, plan_sha256=run.previous.PLAN715, commands=139,
                      result_sha256=h, audit_sha256=digest(saved), runtime_log_sha256='a'*64,
                      inductive_relations=[run.previous.HEAD], relation_witnesses=3,
                      type_witnesses=0, declarations=47, new_constants=48,
                      proof_acceptance=False, full_port_complete=False)
        checked = dict(**common, **run.previous.lineage(previous, run.previous.REV567),
                       registered_units=1169, audit_reproduced=True, renamings=0, new_types={},
                       sources=148, new_definitions=48, exports=453)
        replay = json.dumps(checked).encode()
        record = dict(**common, review_sha256=digest(replay), component_replay_accepted=True,
                      previous_review_sha256=run.previous.REV567, mathematical_prefix_before=908,
                      mathematical_prefix_after=1056, mathematical_sources_added=148,
                      registered_units_before=1019, registered_units_after=1169,
                      closed_exports=453, new_type_operators=0, generated_type_renamings=[],
                      new_basic_definitions=48, preserved_axioms=3, preserved_rewrites=34,
                      snapshots=dict(LFP=[3,2558,34,83,2718], IRUN=[3,2606,34,83,2766]),
                      bodies=dict(new_definition=44, new_recursive_definition=3), statements_changed=0, command_inputs=6653,
                      relation_witness_sha256={key:digest(bytes.fromhex(v)) for key,v in proofs.items()},
                      abbreviations=dict(snapshots=151, added=[], full_port_complete=False,
                                         final_names=['nat_pin_set','source_promise_payload','string']))
        raw = json.dumps(record).encode()
        self.enterContext(patch.object(run,'REV715',digest(raw)))
        origins = [(Path(str(i)),v) for i,v in enumerate(EARLIER)] + [(evidence,h)]
        (root/'checked-replay.json').write_bytes(replay)
        (root/'component-review.json').write_bytes(raw)
        for f in ('driver-start.json','driver-exit.json','launch-tool-return.json','driver.log'):
            (root/f).write_bytes(b'fixture')
        end = dict(wait_status=0,exit_code=0,signal=None,result_sha256=h)
        with patch.object(run,'CLOUD',folder),patch.object(run.hol_irun_retry_exit,'verify',return_value=end) as verify:
            bindings = run.review_inputs(origins,checked)
            self.assertEqual(len(bindings),6)
            self.assertEqual(verify.call_args.args[0][3],'verification/cloud/hol_knot_irun_retry.py')
            self.assertEqual(verify.call_args.args[0][-3:],['--last','715','--execute'])
            (root/'terminal-tool-return.json').write_bytes(b'fixture')
            self.assertEqual(len(run.review_inputs(origins,checked)),7)
            for key,value in [('previous_review_sha256',h),('component_replay_accepted',False),
                              ('source_changes',0),('statements_changed',1),('command_inputs',6650),
                              ('staged_source_sha256',h),('tactic_changes',[]),('changed_module','Other'),('proof_acceptance',True),('preserved_axioms',4),
                              ('mathematical_prefix_after',1055),('relation_witnesses',0),('bodies',{})]:
                with self.subTest(key=key),self.assertRaises(ValueError):
                    run.check_review({**record,key:value},checked,origins)
            for key,value in [('inductive_relations',[]),('relation_witnesses',2),('source_changes',True),
                              ('original_source_sha256',h),('tactic_changes',[]),('audit_reproduced',False),('full_port_complete',True),
                              ('knot166_result_sha256','0'*64),('plan_sha256','0'*64)]:
                with self.subTest(key=key),self.assertRaises(ValueError):
                    run.check_review(record,{**checked,key:value},origins)
            with patch.dict(end,signal=9),self.assertRaises(ValueError):
                run.review_inputs(origins,checked)
            wrong = json.dumps({**record, 'relation_witness_sha256': {}}).encode()
            (root/'component-review.json').write_bytes(wrong)
            with patch.object(run, 'REV715', digest(wrong)), self.assertRaisesRegex(ValueError, 'witnesses'):
                run.review_inputs(origins, checked)
            (root/'component-review.json').write_bytes(raw)
            (root/'checked-replay.json').write_bytes(replay+b' ')
            with self.assertRaises(ValueError):
                run.review_inputs(origins,checked)


class Boundary(unittest.TestCase):
    before = (b'CLOUD_START\nNAT_MULTI_PARSE\tx\nCLOUD_STAGE2_STATE_END\tNAT\nLFP_BEGIN\nCLOUD_STAGE2_STATE_END\tLFP\nIRUN_BEGIN\n'
              b'IRUN_LOADING\tA\nIRUN_WITNESS\tkey\t0\t0\t77\nHABS_BEFORE\nIRUN_END\nCLOUD_STAGE2_STATE_END\tIRUN\n')
    after = before + b'DECODER_BEGIN\nDECODER_LOADING\tB\nDECODER_END\nCLOUD_STAGE2_STATE_END\tDECODER\n'

    def test_history_in_lockstep(self):
        with patch.object(run.knot, 'final_state', side_effect=lambda rows,phase:(phase,rows)):
            old, new, rows = run._read(BytesIO(self.before),BytesIO(self.after))
            self.assertEqual(old, ('IRUN',['CLOUD_STAGE2_STATE_END\tIRUN']))
            self.assertEqual(new, ('DECODER',['CLOUD_STAGE2_STATE_END\tDECODER']))
            self.assertEqual(rows,[['DECODER_LOADING','B'],['DECODER_END']])
            for a,b in [(b'NAT_MULTI_PARSE',b'NAT_PARSE'), (b'HABS_BEFORE',b''),
                        (b'IRUN_WITNESS',b'IRUN_ERROR'),(b'LFP_BEGIN',b'NONE'),
                        (b'IRUN_END',b'IRUN_UNKNOWN'), (b'IRUN_BEGIN',b'x\nIRUN_BEGIN'),
                        (b'DECODER_BEGIN',b'DECODER_BEGIN\nDECODER_BEGIN'),
                        (b'DECODER_BEGIN',b'x\nDECODER_BEGIN'), (b'DECODER_BEGIN',b'DECODER_LOADING'),
                        (b'DECODER_END',b'DECODER_END\x00'), (b'DECODER_END',b'DECODER_END\r'),
                        (b'DECODER_LOADING',b'Exception: fail\nDECODER_LOADING')]:
                with self.subTest(a=a,b=b), self.assertRaises(ValueError):
                    run._read(BytesIO(self.before),BytesIO(self.after.replace(a,b)))
            for data in (self.after[:-1],self.after+b'junk\n',self.after+b'DECODER_END\n'):
                with self.assertRaises(ValueError):
                    run._read(BytesIO(self.before),BytesIO(data))

    def test_reconstruct_for_successor(self):
        with patch.object(run.current, 'reconstruct', return_value={'new_definitions':98}) as replay:
            summary = run.reconstruct(Path('build'),1001,run.prepare,{'fixture':True})
        replay.assert_called_once_with(Path('build'),716,1001,run.prepare,run.audit_run,{'fixture':True})
        self.assertEqual(summary, dict(new_definitions=98,inductive_relations=[],
                                       relation_witnesses=0))

if __name__ == '__main__':
    unittest.main()
