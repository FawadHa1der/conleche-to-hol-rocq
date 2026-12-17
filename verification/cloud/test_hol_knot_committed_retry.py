"""Offline tests of 1393–1404 source schedule, inherited evidence and fail-closed diagnostics."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import hol_knot_committed_retry as run
import hol_committed_retry_exit as monitor

s = run.segment


def prior():
    rows = run.semantic.root({})['ordered_units']
    names = {r['unit'] for r in rows}
    needed = {u for r in rows[1392:1404] for u in r['dependency_units']}
    return [rows[i-1]['unit'] for i in run.semantic.schedule(1,1392)] + sorted(needed-names) + [
        run.knot.ARITH_UNIT,run.irun.ARITH,run.byte.ARITH,run.byte.AUDITOR,run.byte.TERMINAL]


def templates():
    def compile_job(name,pp):
        opts = ['-pp','parser'] if pp else []
        return dict(label='compile_'+name,command=['ocamlc',*opts,'-c',name+'.ml','-o',name+'.cmo'],
                    seconds=90,outputs=[])
    def fixed(name):
        return dict(label=name,command=[name],seconds=2400 if name == 'ocamlrun' else 90,outputs=[])
    return [fixed('boot'),compile_job(run.byte.AUDITOR,True),compile_job(run.byte.TERMINAL,False),
            fixed('link'),fixed('ocamlobjinfo'),fixed('ocamlrun')]


class Selection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.earlier = prior()
        cls.pins = {}
        cls.plan,cls.files,cls.units,cls.opens = run.selection(cls.earlier,cls.pins)

    def test_preview(self):
        with patch.object(run.previous,'prepare',side_effect=AssertionError), \
             patch.object(run.current,'execute',side_effect=AssertionError):
            result = run.static_preview()
        self.assertEqual(result,dict(first=1393,last=1404,sources=12,units=14,exports=99,declarations=82,
            type_witnesses=6,**run.summary(),
            plan_sha256=s.PLAN,observer_sha256=s.OBSERVER,continuation_sha256=s.CONTINUATION,
            preview_only=True,source_only=True,predecessor_checked=False,proof_acceptance=False,full_port_complete=False))
        self.assertEqual(result['source_changes'],2)
        self.assertEqual(result['statements_changed'],0)
        self.assertEqual(result['changed_modules'],[s.reg.UNIT,s.reg.OWNER])
        self.assertEqual(len(result['tactic_changes']),6)
        for last in [1392,1403,1405,1404.0,True]:
            with self.assertRaises(ValueError):
                run.static_preview(last)

    def test_pins(self):
        for path,digest in {**run.CHECKERS,**run.bytes_pin(),**run.previous.scan_pin()}.items():
            self.assertEqual(self.pins[str(path)],run.sha(path))
            self.assertEqual(self.pins[str(path)],digest)
        for path,digest in self.plan['inputs'].items():
            self.assertEqual(self.pins[path],digest)
        with patch.multiple(run.previous,REV1363=None,RESULT1363='e'*64):
            with self.assertRaises(ValueError):
                run.bytes_pin()

    def test_same_math_and_frozen_bases(self):
        self.assertEqual(run.static_preview(),run.normalized.static_preview())
        self.assertIs(run.check_bridge,run.normalized.check_bridge)
        self.assertIs(run.audit_run,run.normalized.audit_run)
        self.assertIs(run.reconstruct,run.normalized.reconstruct)
        for path in (run.normalized.__file__,run.original.__file__,run.previous.__file__,
                     run.previous.previous.__file__,run.previous.previous.previous.__file__):
            self.assertIn(path,self.pins)
            with self.subTest(path=path),self.assertRaises(ValueError):
                run.controls({path:'0'*64})

    def test_bindings(self):
        with tempfile.TemporaryDirectory() as td:
            path = Path(td).resolve()
            for name,data in self.files.items():
                (path/name).write_bytes(data)
            s.staged_bindings(path,self.plan)
            for name in [s.reg.UNIT.lower()+'.ml',s.reg.OWNER.lower()+'.ml']:
                file = path/name
                data = self.files[name]
                file.write_bytes(s.norm.restore(data) if name.startswith('source_actual_cached_committed_trace') else s.publication.restore(data,step=True))
                with self.subTest(name=name),self.assertRaises(ValueError):
                    s.staged_bindings(path,self.plan)
                file.write_bytes(data)
        for key in ('expected_exact_exports','expected_exact_declaration_bindings',
                    'expected_type_bindings','expected_abbreviations','expected_type_witnesses',
                    'expected_inductive_bindings'):
            with self.assertRaises(ValueError):
                s.render(dict(self.plan,**{key:[]}))

    def test_variants_cannot_be_substituted(self):
        other = s.base.extension(self.earlier,{},normalized=False)
        self.assertNotEqual(run.history.digest(other[0]),run.history.digest(self.plan))
        with patch.object(s,'extension',return_value=other),self.assertRaisesRegex(ValueError,'normalized'):
            run.selection(self.earlier,{})
        with patch.object(s,'staged_bindings',side_effect=AssertionError),self.assertRaisesRegex(ValueError,'normalized'):
            run.audit_run(None,Path('/synthetic'),[],self.earlier,self.units,None,other[0])

    def test_registry(self):
        s.registry(self.earlier,self.plan,self.units)
        for bad in (self.earlier[1:],self.earlier+[self.units[0]],self.earlier[:2][::-1]+self.earlier[2:],
                    self.earlier[:-2]+self.earlier[-2:][::-1],self.earlier[:-3]+self.earlier[-2:]):
            with self.assertRaises(ValueError):
                s.registry(bad,self.plan,self.units)
        with self.assertRaises(ValueError):
            s.continuation(self.plan,self.units[::-1])

    def test_schedule(self):
        root = Path('/synthetic')
        jobs = run.common.schedule(root,templates(),self.units,self.opens,run.byte,s)
        self.assertEqual(len(jobs),7)
        self.assertEqual(jobs[-1]['seconds'],2400)
        self.assertEqual([p for job in jobs for p in job['outputs']],
                         [str(root/(n.lower()+ext)) for n in self.units for ext in ('.cmo','.cmi')])
        self.assertEqual(jobs[-5]['label'],'compile_'+s.AUDITOR)
        self.assertIn('-pp',jobs[-5]['command'])
        self.assertNotIn('-pp',jobs[-4]['command'])
        self.assertEqual(self.opens,{key:[] for key in self.units[:-2]})

    def test_monitor(self):
        argv = [sys.executable,'-B','-u',monitor.DRIVER,'--build','/synthetic/new']
        for row in run.ROWS:
            argv += [f'--through{row}',f'/synthetic/{row}','d'*64]
        argv += ['--review-sha256','c'*64,'--last','1404','--execute']
        with patch.object(monitor,'__file__',str(run.CLOUD/'hol_committed_retry_exit.py')):
            self.assertEqual(monitor._execution(argv).RESULT,{monitor.DRIVER:'knot-result.json'})
            for i,value in [(3,'legacy'),(6,'--through166'),(8,'a'),(40,'relative'),(45,'1392'),(46,'--check')]:
                with self.assertRaises(ValueError):
                    monitor._execution(argv[:i]+[value]+argv[i+1:])

    def test_incomplete_chain(self):
        with patch.object(run.current,'execute',side_effect=AssertionError), \
             patch.object(run,'prepare',side_effect=AssertionError):
            for args in (['--execute'],['--check'],['--through1392','root','a'*64]):
                with self.assertRaises(ValueError):
                    run.main(args)


class Transfer(unittest.TestCase):
    def setUp(self):
        from test_hol_knot_split_retry import EARLIER
        scan = run.previous.previous
        self.enterContext(patch.multiple(scan.previous.previous.previous.base,RESULT715='a'*64,REV715='b'*64))
        self.enterContext(patch.multiple(scan.previous.previous.previous,RESULT715='a'*64,REV715='b'*64))
        self.enterContext(patch.multiple(scan.previous.previous,RESULT1001='c'*64,REV1001='d'*64))
        self.enterContext(patch.multiple(scan.previous,RESULT1128='e'*64,REV1128='f'*64))
        self.enterContext(patch.multiple(scan,RESULT1350='1'*64,REV1350='2'*64))
        self.enterContext(patch.multiple(run.previous,RESULT1363='3'*64,REV1363='4'*64))
        self.enterContext(patch.multiple(run,RESULT1392='5'*64,REV1392='6'*64))
        pins = (*EARLIER,'a'*64,'c'*64,'e'*64,'1'*64,'3'*64,'5'*64)
        self.origins = [(Path('/synthetic')/str(i),h) for i,h in enumerate(pins)]
        self.old = run.previous.lineage(self.origins[:-1],run.previous.REV1363)

    def test_twelve_origins(self):
        self.assertEqual(run.lineage(self.origins,run.REV1392),
                         dict(self.old,knot1392_result_sha256=run.RESULT1392,knot1392_review_sha256=run.REV1392))
        for i in range(len(self.origins)):
            modified = self.origins.copy()
            modified[i] = modified[i][0],'0'*64
            with self.assertRaises(ValueError):
                run.lineage(modified,run.REV1392)
        with self.assertRaises(ValueError):
            run.lineage(self.origins,'0'*64)

    def test_byte_report(self):
        digest = run.hashlib.sha256(b'\x11').hexdigest()
        auxiliary = {str(i):'11' for i in range(6)}
        byte = run.byte
        info = dict(witnesses=auxiliary,renamings=[],registrations=dict(constructor_links={'SourcePrepared':'_176'}),
                    prepared_closures=[dict(name=name) for name in byte.prepared.SPECS],
                    prelude=dict(upstream_sha256=byte.tail.PRELUDE,lines=253,bytes=15700,lines_equation_bytes=5630365,
                                 lines_equation_sha256='1af612ff27a40681a1e7fddaaf1b2fdd524d3235345a36fd0b4ca59f21535191',
                                 proof_acceptance=False,full_port_complete=False),
                    hoist=dict(old_head=byte.mapping.OLD,new_head=byte.mapping.NEW,declaration=byte.mapping.DECL))
        ty = dict.fromkeys(byte.types.SPECS,0)
        same = dict(first=1364,last=1392,commands=12,declarations=62,new_constants=84,type_witnesses=6,
                    **run.previous.summary(),proof_acceptance=False,full_port_complete=False,
                    plan_sha256=byte.PLAN,result_sha256=run.RESULT1392,
                    audit_sha256='e'*64,runtime_log_sha256='a'*64)
        audit = dict(**same,**self.old,sources=29,registered_units=1858,exports=213,
                     new_types=ty,audit_reproduced=True,new_definitions=78,renamings=0)
        report = dict(**same,component_replay_accepted=True,previous_review_sha256=run.previous.REV1363,
                      mathematical_prefix_before=1704,mathematical_prefix_after=1733,
                      mathematical_sources_before=1704,mathematical_sources_after=1733,
                      mathematical_sources_added=29,registered_units_before=1826,registered_units_after=1858,
                      closed_exports=213,bodies=dict(new_definition=47,new_recursive_definition=17),
                      new_type_operators=3,new_basic_definitions=78,preserved_axioms=3,preserved_rewrites=34,
                      snapshots=dict(SCAN=[3,3169,34,93,3349],BYTES=[3,3247,34,96,3433]),
                      generated_type_renamings=[],checked_union_heads=['c_unionTagged','c_unionSet'],
                      checked_history_dependencies=run.semantic.FUTURE,checked_types=ty,
                      checked_history_heads=sorted(run.previous.previous.previous.HISTORY_HEADS),
                      prepared_closures_sha256=run.history.digest(info['prepared_closures']),
                      prelude=info['prelude'],hoist=info['hoist'],constructor_links=info['registrations']['constructor_links'],
                      observer_sha256=byte.OBSERVER,auxiliary_witness_sha256=dict.fromkeys(auxiliary,digest),
                      abbreviations=dict(snapshots=33,added=[],final_names=['nat_pin_set','source_promise_payload','string'],
                                         full_port_complete=False))
        with patch.object(run,'checked_bytes',return_value=json.dumps(info).encode()):
            run.check_review(report,audit,self.origins)
            for key,value in (('type_witnesses',False),('deferred_orders',[603]),('checked_types',{}),
                              ('source_changes',4),('preserved_axioms',4),('checked_union_heads',[]),
                              ('checked_history_heads',[]),('checked_history_dependencies',{}),
                              ('mathematical_prefix_after',1691),('observer_sha256','0'*64),('snapshots',{}),
                              ('constructor_links',{}),('auxiliary_witness_sha256',{}),('prelude',{}),
                              ('prepared_closures_sha256','a'*64),('hoist',{}),('generated_bindings',1),
                              ('renamed_quotations',4)):
                with self.subTest(key=key),self.assertRaises(ValueError):
                    run.check_review(dict(report,**{key:value}),audit,self.origins)
            for key,value in (('knot1363_result_sha256','0'*64),('inductive_relations',['source_fueledRun']),
                              ('audit_reproduced',False),('commands',115),('contiguous_through',1363),
                              ('exports',81),('new_types',{'fake':1}),('result_sha256','0'*64)):
                with self.subTest(key=key),self.assertRaises(ValueError):
                    run.check_review(report,dict(audit,**{key:value}),self.origins)


class Bridge(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from test_hol_committed_fixture import complete
        data = complete()
        cls.state,cls.plan = data[1:3]
        cls.report = s.audit_records(*data)

    def test_witness_values(self):
        run.check_bridge(self.state,self.plan,self.report)
        self.assertEqual(self.report['registered_body_sha256'],run.BODY_SHA)
        self.assertEqual(self.report['registrations']['registered_witnesses'],s.reg.EXPANDED)
        self.assertEqual(len(self.report['auxiliary_witnesses']),13)
        self.assertEqual(len(self.report['witnesses']),6)
        self.assertEqual(self.report['relation']['name'],s.reg.ORIGINAL[0])
        self.assertEqual(self.report['relation']['quotation_sha256'],s.tail.COMMITTED)
        for key in ('proof_acceptance','full_port_complete'):
            self.assertFalse(self.report[key])

    def test_every_relation_formula(self):
        # Hold names, keys, event order, ordinary equations and the registry
        # fixed. Corrupt each one of the seven relation terms in turn.
        formulas = self.report['auxiliary_witnesses']
        labels = [*s.reg.ORIGINAL,*s.reg.EXPANDED,s.reg.EQUIV]
        for current,replacement in zip(labels,labels[1:]+labels[:1],strict=True):
            proofs = dict(formulas)
            proofs[current] = formulas[replacement]
            report = dict(self.report,auxiliary_witnesses=proofs)
            if current == labels[0]:
                item = report['relation']
                report['relation'] = dict(item,actual=dict(item['actual'],hex=proofs[current]))
            with self.subTest(name=current),self.assertRaises(ValueError):
                run.check_bridge(self.state,self.plan,report)

    def test_wrong_registry_or_digest(self):
        for key,value in [('registered_body_sha256','0'*64),('diagnostic_normalization',False),
                          ('proof_acceptance',True),('full_port_complete',True),
                          ('registrations',dict(self.report['registrations'],registered_witnesses=s.reg.ORIGINAL))]:
            with self.subTest(name=key),self.assertRaises(ValueError):
                run.check_bridge(self.state,self.plan,dict(self.report,**{key:value}))
        rows = self.state['terms']['DEFINITION']
        target, = [r for r in rows if r['alpha'][1][2][1] == s.model.HEAD]
        for changed in ([r for r in rows if r is not target], [target]+rows):
            state = dict(self.state,terms=dict(self.state['terms'],DEFINITION=changed))
            with self.assertRaises(ValueError):
                run.check_bridge(state,self.plan,self.report)


if __name__ == '__main__':
    unittest.main()
