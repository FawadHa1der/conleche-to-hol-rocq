"""Exercise restored recipe isolation and monitor integrity, without HOL execution."""
from pathlib import Path
import hashlib
import json
import sys
import tempfile
import unittest
from unittest.mock import patch

import hol_knot_pins as stage
import hol_pins_exit as monitor
from test_hol_knot_abbrevs import declaration, state, variables


def digest(data):
    return hashlib.sha256(data).hexdigest()


class Recipe(unittest.TestCase):
    root = Path('/workspace/.proof-native/hol-rows-111-166-v8')
    build = Path('/workspace/.proof-native/hol-rows-167-197-v1')

    def templates(self, b):
        env = {'HOME':str(b/'runtime-home'), 'TMPDIR':str(b/'runtime-tmp'), 'LANG':'C'}
        argv = ['/usr/bin/env','-i'] + [k+'='+v for k,v in env.items()]
        binary = str(b/'stage2-baseline.byte')
        def compile_job(name, syntax):
            stem = name.lower()
            return dict(label='compile_'+name, seconds=90, child_environment=env,
                        command=argv+['/old/ocamlc','-I','/old','-I',str(b)]
                        + (['-pp','camlp5'] if syntax else []) + ['-c',stem+'.ml','-o',stem+'.cmo'],
                        outputs=[str(b/(stem+s)) for s in ('.cmo','.cmi')])
        return [compile_job(stage.ext.s2.BOOTSTRAP,False),
                compile_job(stage.ext.AUDITOR,True), compile_job(stage.ext.TERMINAL,False),
                dict(label='link', child_environment=env, seconds=90,
                     command=argv+['/old/ocamlc','-I',str(b),str(b/Path(stage.ext.BOOT).with_suffix('.cmo'))],
                     outputs=[binary]), dict(label='ocamlobjinfo', command=argv+['tool',binary],
                                             seconds=30,outputs=[]),
                dict(label='ocamlrun',command=argv+['runner',binary,'A'],outputs=[],seconds=2400)]

    def test_identical_templates_and_batches(self):
        original = self.templates(self.root)
        templates = stage.relocate(original, self.root, self.build)
        fresh = self.templates(self.build)
        self.assertEqual(templates, fresh)
        self.assertEqual(original, self.templates(self.root))
        units = ['Added','Added2','Added3',stage.pins.AUDITOR,stage.pins.TERMINAL]
        opens = {'Added':['A'], 'Added2':['A'], 'Added3':[]}
        def commands(earlier):
            jobs = stage.schedule(self.build, earlier, units, opens)
            return stage.knot.batch_sources(self.build, jobs, units)
        self.assertEqual(commands(templates),commands(fresh))

    def test_unexpected_root_or_output(self):
        for bad in (self.root, self.build / 'nested'):
            with self.assertRaises(ValueError):
                stage.relocate(self.templates(self.root),self.root,bad)
        for key, arg in [('command','HOME='+str(self.root/'other')),('outputs','/other/secret')]:
            jobs = self.templates(self.root)
            jobs[1][key].append(arg)
            with self.assertRaises(ValueError):
                stage.relocate(jobs,self.root,self.build)

    def test_reconstruction_does_not_pollute_new_commands(self):
        recipe = ({}, self.templates(self.root), {'test.ml':b'let x = 0'}, {'/prior':'x'},
                  {}, {self.root,Path('/lib')}, ['B'], ['C'], ['D'], Path('/old'), ('prefix',))
        calls = []
        def reconstruct(b, first, last, prepare, audit, args):
            selected = prepare(b,last)
            selected[2]['knot-plan.json'] = b'old plan'
            selected[3][str(self.root/'old.cmo')] = 'foreign'
            calls.append(b)
            return {'audit_reproduced':True}
        with (patch.object(stage.ext,'prepare',return_value=recipe) as planner,
              patch.object(stage,'checked_bytes',return_value=b'x'),
              patch.object(stage.check,'reconstruct',side_effect=reconstruct),
              patch.object(stage,'review_inputs',return_value={}),
              patch.object(stage,'previous_objects',return_value=Path('/older'))):
            got = stage.reviewed_recipe(self.build,[(Path('/before'),'old'),(self.root,'digest')],'review')
        self.assertEqual(calls,[self.root])
        self.assertEqual(planner.call_count,1)
        self.assertEqual(got[1],{'test.ml':b'let x = 0'})
        self.assertEqual(got[2],{'/prior':'x'})
        self.assertEqual(got[4],{self.build,Path('/lib')})
        self.assertEqual(got[6],['C','D'])

    def test_copied_pin_parse(self):
        render = stage.pins.render
        target = declaration(variables(50))
        row = ['PINS_DECLARATION', render.CONSTRUCTOR,'0','0',target,target]
        for start in (50,49):
            raw = ['PINS_PIN_PARSE', render.CONSTRUCTOR, declaration(variables(start))]
            with self.assertRaisesRegex(ValueError,'independent'):
                render.verify_pin_parse([raw,row],state(),{'first':167,'last':197},'PINS_')

    def test_monitor_restricts_pins_driver(self):
        args = [sys.executable,'-B','-u',monitor.DRIVER,'--execute']
        loaded = monitor._execution(args)
        self.assertEqual(loaded.RESULT,{monitor.DRIVER:'knot-result.json'})
        self.assertEqual(loaded.MONITOR,monitor.MONITOR)
        self.assertNotIn(monitor.DRIVER,stage.driver_exit.RESULT)
        for bad in (args[:-1]+['--check'],args+['--execute'],args[:3]+['other','--execute']):
            with self.assertRaisesRegex(ValueError,'expected HOL'):
                monitor._execution(bad)

    def test_review_and_driver_binding(self):
        with tempfile.TemporaryDirectory() as tmp:
            cloud = Path(tmp)
            def save(name, leaf, content):
                data = json.dumps(content).encode()
                path = cloud/'evidence'/name/leaf
                path.parent.mkdir(parents=True,exist_ok=True)
                path.write_bytes(data)
                return digest(data)
            previous = save('before','component-review.json',dict(component_replay_accepted=True,
                result_sha256='old',mathematical_prefix_after=451,full_port_complete=False,
                proof_acceptance=False))
            audit = dict(audit_reproduced=True, result_sha256='new', audit_sha256='a',plan_sha256='p',
                         runtime_log_sha256='l',knot110_result_sha256='old',
                         full_port_complete=False,proof_acceptance=False)
            checked = save('reviewed','checked-replay.json',audit)
            report = dict(audit, previous_review_sha256=previous,component_replay_accepted=True,
                          mathematical_prefix_before=451, mathematical_prefix_after=507,
                          mathematical_sources_added=56,registered_units_after=610,closed_exports=320,
                          declarations=154,preserved_axioms=3,preserved_rewrites=34,review_sha256=checked)
            for name in ('driver-start.json','driver-exit.json','launch-tool-return.json','driver.log'):
                save('reviewed',name,{})
            ok = dict(exit_code=0,wait_status=0,signal=None,result_sha256='new')
            def check(row, end=ok):
                checksum = save('reviewed','component-review.json',row)
                origins = [(Path('/before'),'old'),(Path('/reviewed'),'new')]
                with (patch.object(stage,'CLOUD',cloud),patch.object(stage,'OLD_REVIEW',previous),
                      patch.object(stage.driver_exit,'verify',return_value=end)):
                    return stage.review_inputs(origins,checksum,audit)
            self.assertEqual(len(check(report)),7)
            for bad in (dict(component_replay_accepted=False),dict(registered_units_after=609),
                        dict(audit_sha256='other'),dict(full_port_complete=True),dict(review_sha256='bad')):
                with self.assertRaises(ValueError):
                    check(dict(report,**bad))
            with self.assertRaises(ValueError):
                check(report,dict(ok,wait_status=1))


if __name__ == '__main__':
    unittest.main()
