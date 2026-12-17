"""Synthetic tests of the four-stage HOL tail. No launches or real build inputs."""
from io import BytesIO
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import hol_knot_joined as run
import hol_joined_exit as monitor
import test_hol_knot_split_long as predecessor


def templates():
    plan,files,units,opens = run.previous.selection(predecessor.fixture_prior(),{})
    return run.previous.long_schedule(run.ROOT,predecessor.templates(),units,opens)


def frame(phase):
    return ('\t'.join(['CLOUD_STAGE2_STATE_END',phase,*map(str,run.STATES[phase])])+'\n').encode()


class Planning(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.prior = run.preview_prior()
        cls.inputs = {}
        cls.plan,cls.files,cls.units,cls.opens = run.selection(cls.prior,cls.inputs)
        cls.jobs = templates()

    def test_exact_controls(self):
        for path,digest in {**run.CHECKERS,**run.split_pin(),**run.previous.history_pin()}.items():
            self.assertEqual(self.inputs[str(path)],digest)
            self.assertEqual(run.sha(path),digest)
        for part,s in zip(self.plan['segments'],run.SEGMENTS,strict=True):
            self.assertEqual(run.history.digest(part),s.PLAN)
            for path,digest in part['inputs'].items():
                self.assertEqual(self.inputs[path],digest)
        for path in (run.previous.__file__,run.target.__file__,run.frontend.__file__,
                     run.normalized.__file__,monitor.__file__,run.hol_split_long_exit.__file__):
            with self.subTest(path=path),self.assertRaises(ValueError):
                run.controls({path:'0'*64})

    def test_authentication(self):
        with patch.object(run,'SPLIT_TEMPLATE','f'*64),self.assertRaises(ValueError):
            run.split_pin()
        with patch.multiple(run.previous,RESULT1128='a'*64,REV1128=None),self.assertRaises(ValueError):
            run.split_pin()
        with patch.object(run,'__file__',str(run.CLOUD/'hol_knot_joined.py')):
            run.installed()
            with patch.object(run.byte,'__file__','/elsewhere/hol_knot_bytes_segment.py'),self.assertRaises(ValueError):
                run.installed()

    def test_four_original_previews(self):
        with patch.object(run.current,'execute',side_effect=AssertionError), \
             patch.object(run.previous,'prepare',side_effect=AssertionError):
            preview = run.static_preview()
        flags = {'preview_only','source_only','predecessor_checked','proof_acceptance','full_port_complete'}
        self.assertEqual(preview['segments'],[{k:v for k,v in d.static_preview().items() if k not in flags}
                                              for d in run.DRIVERS])
        self.assertEqual(preview['plan_sha256'],'17ee28463d914eae35e0522aadd916c39353b048a6e50d1b7481d159ccf4e0dd')
        self.assertEqual([preview[k] for k in ('first','last','units','sources','commands','exports',
                                              'declarations','type_witnesses','relation_witnesses')],
                         [1351,1417,76,67,24,471,419,26,7])
        self.assertTrue(preview['preview_only'] and preview['source_only'])
        self.assertFalse(preview['proof_acceptance'] or preview['full_port_complete'] or preview['predecessor_checked'])
        self.assertEqual(preview['statements_changed'],0)
        self.assertEqual(preview['source_changes'],4)
        for last in (1350,1363,1392,1404,1417.0,True):
            with self.assertRaises(ValueError):
                run.selection(self.prior,{},last)

    def test_staging_and_bindings(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            for name,data in self.files.items():
                (root/name).write_bytes(data)
            blocks = []
            for segment,plan,units in zip(run.SEGMENTS,self.plan['segments'],run.parts(self.units),strict=True):
                segment.staged_bindings(root,plan)
                path = root/(plan['ordered_sources'][0]['unit'].lower()+'.ml')
                path.write_bytes(self.files[path.name]+b'\n')
                with self.assertRaises(ValueError):
                    segment.staged_bindings(root,plan)
                data = segment.continuation(plan,units)
                blocks.append(data)
                self.assertEqual(run.hashlib.sha256(data).hexdigest(),segment.CONTINUATION)
                self.assertEqual(run.sha(root/(segment.AUDITOR.lower()+'.ml')),segment.OBSERVER)
            self.assertEqual(run.continuation(self.plan,self.units),b''.join(blocks))

    def test_require_all_four(self):
        p = self.plan['segments']
        for bad in (p[:-1],p[1:],p[::-1],p*2,p[:3]+[dict(p[3],proof_acceptance=True)]):
            with self.assertRaises(ValueError):
                run.check_plan(dict(self.plan,segments=bad))
        for bad in (self.units[:-1],self.units[::-1],self.units+self.units):
            with self.assertRaises(ValueError):
                run.continuation(self.plan,bad)
        with self.assertRaises(ValueError):
            run.selection(self.prior[:-1],{})

    def test_merged_schedule(self):
        original = run.history.digest(self.jobs)
        jobs = run.schedule(run.ROOT,self.jobs,self.units,self.opens)
        self.assertEqual(original,run.history.digest(self.jobs))
        self.assertEqual(len(jobs),24)
        self.assertEqual([job['seconds'] for job in jobs],[90]*22+[30,3600])
        self.assertEqual([j['label'] for j in jobs[-3:]],['link','ocamlobjinfo','ocamlrun'])
        self.assertEqual([p for job in jobs[1:-3] for p in job['outputs']],
                         [str(run.ROOT/(u.lower()+s)) for u in self.units for s in ('.cmo','.cmi')])
        template = self.jobs[:-1]+[dict(self.jobs[-1],seconds=2400)]
        controls = [run.split,*run.SEGMENTS]
        for i,group in enumerate(run.parts(self.units)):
            opens = {u:self.opens[u] for u in group[:-2]}
            expected = run.common.schedule(run.ROOT,template,group,opens,controls[i],controls[i+1])
            offset = sum((6,8,3,3)[:i])
            self.assertEqual(jobs[1+offset:offset+len(expected)-3],expected[1:-3])
            template = expected

    def test_schedule_mutations(self):
        for index,key,value in [(-1,'seconds',2400),(-1,'seconds',3600.0),(-1,'seconds',3601),
                                (-2,'seconds',90),(0,'seconds',3600),(-4,'label','compile_old')]:
            changed = self.jobs.copy()
            changed[index] = dict(changed[index],**{key:value})
            with self.subTest(index=index,key=key),self.assertRaises(ValueError):
                run.schedule(run.ROOT,changed,self.units,self.opens)
        with self.assertRaises(ValueError):
            run.schedule(run.ROOT,self.jobs,self.units,dict(reversed(self.opens.items())))

    def test_monitor(self):
        argv = [sys.executable,'-B','-u',monitor.DRIVER,'--build',str(run.ROOT)]
        for row in run.ROWS:
            argv += [f'--through{row}',f'/synthetic/{row}','d'*64]
        argv += ['--review-sha256','c'*64,'--last','1417','--execute']
        with patch.object(monitor,'__file__',str(run.CLOUD/'hol_joined_exit.py')):
            self.assertEqual(monitor._execution(argv).RESULT,{monitor.DRIVER:'knot-result.json'})
            for i,value in [(3,'legacy'),(6,'--through166'),(8,'a'),(34,'relative'),(39,'1404'),(40,'--check')]:
                with self.assertRaises(ValueError):
                    monitor._execution(argv[:i]+[value]+argv[i+1:])
            for i in range(6,36,3):
                with self.assertRaises(ValueError):
                    monitor._execution(argv[:i]+argv[i+3:])

    def test_partial_execution_impossible(self):
        with patch.object(run.current,'execute',side_effect=AssertionError), \
             patch.object(run,'prepare',side_effect=AssertionError):
            for args in (['--execute'],['--check'],['--through1350','new','a'*64]):
                with self.assertRaises(ValueError):
                    run.main(args)


class Boundary(unittest.TestCase):
    def test_order_and_completeness(self):
        prior = b'HISTORY_BEGIN\nHABS_END\tAB\nSPLIT_BEGIN\nSPLIT_WITNESS\tS\n'+frame('SPLIT')
        log = prior+b''.join(f'{s}_BEGIN\n{s}_LOADING\tFixture\n'.encode()+frame(s) for s in run.STAGES[-4:])
        def read(data):
            stream = run.common.events(BytesIO(data),run.STAGES,run.PROTOCOL)
            states = [run.match_prefix(BytesIO(prior),stream)]
            phases = run.STAGES[-4:]
            for phase,following in zip(phases,(*phases[1:],None),strict=True):
                state,records = run.read_block(stream,phase,following)
                self.assertEqual(records,[[phase+'_LOADING','Fixture']])
                states.append(state)
            return states
        with patch.object(run.knot,'final_state',side_effect=lambda lines,phase:phase):
            self.assertEqual(read(log),list(run.STATES))
            for phase in run.STATES:
                for bad in (frame(phase)[:-2]+b'0\n',b'',frame(phase)*2):
                    with self.subTest(phase=phase),self.assertRaises(ValueError):
                        read(log.replace(frame(phase),bad))
                token = (phase+'_BEGIN').encode()
                with self.assertRaises(ValueError):
                    read(log.replace(token,token+b'\n'+token))
            for bad in (log[:-1],log+b'garbage\n',log.replace(b'SPLIT_WITNESS',b'SPLIT_HIDDEN'),
                        log.replace(b'HABS_END',b'HABS_ROW'),log.replace(b'Fixture',b'Exception:'),
                        log.replace(b'FINAL_BEGIN',b'FINAL_BEGIN\nHABS_UNKNOWN')):
                with self.assertRaises((AssertionError,ValueError)):
                    read(bad)


class Transfer(unittest.TestCase):
    def setUp(self):
        from test_hol_knot_split_long import EARLIER
        decoder = run.previous.previous.previous
        self.enterContext(patch.multiple(decoder.base,RESULT715='a'*64,REV715='b'*64))
        self.enterContext(patch.multiple(decoder,RESULT715='a'*64,REV715='b'*64))
        self.enterContext(patch.multiple(run.previous.previous,RESULT1001='c'*64,REV1001='d'*64))
        self.enterContext(patch.multiple(run.previous,RESULT1128='e'*64,REV1128='f'*64))
        self.enterContext(patch.multiple(run,RESULT1350='1'*64,REV1350='2'*64))
        pins = (*EARLIER,'a'*64,'c'*64,'e'*64,'1'*64)
        self.origins = [(Path('/synthetic')/str(i),h) for i,h in enumerate(pins)]
        self.old = run.previous.lineage(self.origins[:-1],run.previous.REV1128)

    def test_ten_origins(self):
        self.assertEqual(run.lineage(self.origins,run.REV1350),
                         dict(self.old,knot1350_result_sha256=run.RESULT1350,knot1350_review_sha256=run.REV1350))
        for i in range(len(self.origins)):
            modified = self.origins.copy()
            modified[i] = modified[i][0],'0'*64
            with self.assertRaises(ValueError):
                run.lineage(modified,run.REV1350)
        with self.assertRaises(ValueError):
            run.lineage(self.origins,'0'*64)

    def test_split_report(self):
        import json
        digest = run.hashlib.sha256(b'\x11').hexdigest()
        auxiliary = {str(i):'11' for i in range(11)}
        rename = {'name':run.previous.PROJECTION,'from':'?40,?41','to':'?44,?43'}
        info = dict(auxiliary_witnesses=auxiliary,renamings=[rename],combined_registrations=dict(auxiliaries=['_14']))
        same = dict(first=1129,last=1350,commands=114,declarations=187,new_constants=194,type_witnesses=2,
                    **run.previous.summary(),proof_acceptance=False,full_port_complete=False,
                    plan_sha256=run.split.PLAN,result_sha256=run.RESULT1350,
                    audit_sha256='e'*64,runtime_log_sha256='a'*64)
        audit = dict(**same,**self.old,sources=222,registered_units=1811,exports=780,
                     new_types={'source_split_pending':0},audit_reproduced=True,new_definitions=192,renamings=1)
        report = dict(**same,component_replay_accepted=True,previous_review_sha256=run.previous.REV1128,
                      mathematical_prefix_before=1469,mathematical_prefix_after=1691,
                      mathematical_sources_before=1469,mathematical_sources_after=1691,
                      mathematical_sources_added=222,registered_units_before=1586,registered_units_after=1811,
                      closed_exports=780,bodies=dict(new_definition=133,new_recursive_definition=54),
                      new_type_operators=1,new_basic_definitions=192,preserved_axioms=3,preserved_rewrites=34,
                      snapshots=dict(HISTORY=[3,2715,34,83,2875],SPLIT=[3,2907,34,84,3069]),
                      generated_type_renamings=[run.previous.PROJECTION],
                      generated_type_maps={run.previous.PROJECTION:{'?40':'?44','?41':'?43'}},
                      checked_union_heads=['c_unionTagged','c_unionSet'],
                      checked_history_dependencies=run.semantic.FUTURE,
                      checked_history_heads=sorted(run.previous.previous.previous.DEFERRED_HEADS),
                      observer_sha256=run.previous.OBSERVER,checked_constructor='SourceSplitPending',
                      checked_constructor_alias='_14',auxiliary_witness_sha256=dict.fromkeys(auxiliary,digest),
                      abbreviations=dict(snapshots=226,added=[],final_names=['nat_pin_set','source_promise_payload','string'],
                                         full_port_complete=False))
        with patch.object(run,'checked_bytes',return_value=json.dumps(info).encode()):
            run.check_review(report,audit,self.origins)
            for key,value in (('type_witnesses',False),('deferred_orders',[603]),('tactic_changes',[]),
                              ('source_changes',4),('preserved_axioms',4),('checked_union_heads',[]),
                              ('checked_history_heads',[]),('checked_history_dependencies',{}),
                              ('mathematical_prefix_after',1469),('observer_sha256',run.split.OBSERVER),
                              ('generated_type_maps',{}),('generated_type_renamings',[]),('snapshots',{}),
                              ('checked_constructor_alias','_15'),('auxiliary_witness_sha256',{})):
                with self.subTest(key=key),self.assertRaises(ValueError):
                    run.check_review(dict(report,**{key:value}),audit,self.origins)
            for key,value in (('knot1128_result_sha256','0'*64),('inductive_relations',['source_fueledRun']),
                              ('audit_reproduced',False),('commands',115),('contiguous_through',1128),
                              ('exports',779),('new_types',{'fake':1}),('result_sha256','0'*64)):
                with self.subTest(key=key),self.assertRaises(ValueError):
                    run.check_review(report,dict(audit,**{key:value}),self.origins)



class JoinedReplay(unittest.TestCase):
    """Authenticate a synthetic connected trace and replay its joined receipt checks."""
    @classmethod
    def setUpClass(cls):
        from test_hol_joined_fixture import complete
        limit = sys.getrecursionlimit()
        sys.setrecursionlimit(10000)
        cls.addClassCleanup(sys.setrecursionlimit,limit)
        cls.data = complete()
        cls.prior = cls.data[0][4]
        cls.linked,cls.loaded = cls.prior[:428],cls.prior[428:]
        cls.plan,cls.files,cls.units,cls.opens = run.selection(cls.prior,{})
        cls.states = {'SPLIT':cls.data[0][0]}
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.root = Path(cls.tmp.name).resolve()
        cls.jobs = run.schedule(cls.root,templates(),cls.units,cls.opens)
        cls.old = cls.root/'previous.log'
        cls.old.write_bytes(b'CLOUD_REMAINING100_PASS fixture\nSPLIT_BEGIN\nSPLIT_WITNESS\tkey\n'+frame('SPLIT'))
        cls.prefix = run.prefix_digest(BytesIO(cls.old.read_bytes()))
        for filename,data in cls.files.items():
            (cls.root/filename).write_bytes(data)
        cls.log = cls.root/'evidence'/'24'/'command.log'
        cls.log.parent.mkdir(parents=True)
        with cls.log.open('wb') as output:
            output.write(cls.old.read_bytes())
            for phase,(old,new,plan,events,prior,units) in zip(run.STAGES[-4:],cls.data,strict=True):
                assert old is list(cls.states.values())[-1]
                cls.states[phase] = new
                output.write((phase+'_BEGIN\n').encode())
                for event in events:
                    output.write(('\t'.join(event)+'\n').encode())
                output.write(frame(phase))
        # The synthetic states omit the actual split registry. Supply only
        # decoded state blocks and exercise all stage auditors on them.
        def decode(lines,phase):
            assert lines == [frame(phase).decode().rstrip('\n')]
            return cls.states[phase]
        cls.enterClassContext(patch.object(run.knot,'final_state',side_effect=decode))
        cls.report = run.audit_run(cls.log,cls.old,cls.linked,cls.loaded,cls.units,cls.prefix,cls.plan)

    def test_combined_audit(self):
        self.assertEqual(set(self.report),{'full_port_complete','proof_acceptance','segments'})
        self.assertFalse(self.report['full_port_complete'] or self.report['proof_acceptance'])
        segments = self.report['segments']
        self.assertEqual([len(r['exports']) for r in segments],[82,213,99,77])
        self.assertEqual([len(r['declarations']) for r in segments],[208,62,82,67])
        self.assertEqual([len(r['witnesses']) for r in segments],[12,6,6,2])
        self.assertEqual([len(r['renamings']) for r in segments],[2,1,1,0])
        self.assertEqual(segments[2]['registered_body_sha256'],segments[3]['inherited_body_sha256'])
        self.assertEqual(self.report,json.loads(json.dumps(self.report)))

    def test_one_missing_witness_per_phase(self):
        for i,(old,new,plan,rows,prior,units) in enumerate(self.data):
            tag = run.SEGMENTS[i].TAG+'WITNESS'
            cut = next(n for n,r in enumerate(rows) if r[0] == tag)
            with self.subTest(tag=tag),self.assertRaises(ValueError):
                run.review_block(i,old,new,plan,rows[:cut]+rows[cut+1:],prior,units)

    def test_required_checks(self):
        for module,key,index in [(run,'nested_fingerprint',0),(run.normalized,'check_bridge',2)]:
            with self.subTest(key=key),patch.object(module,key,side_effect=ValueError('fixture failure')), \
                 self.assertRaisesRegex(ValueError,'fixture failure'):
                run.review_block(index,*self.data[index])
        for index,key in ((1,'prelude'),(3,'callback_projections')):
            stage = run.SEGMENTS[index]
            changed = self.report['segments'][index].copy()
            if key == 'prelude':
                changed[key] = dict(changed[key],lines_equation_sha256='0'*64)
            else:
                changed[key] = changed[key][::-1]
            with self.subTest(key=key),patch.object(stage,'audit_records',return_value=changed), \
                 self.assertRaises(ValueError):
                run.review_block(index,*self.data[index])

    def test_wrong_terminal(self):
        for changed in (self.units[:-1],self.units[::-1]):
            with self.assertRaises(ValueError):
                run.audit_run(self.log,self.old,self.linked,self.loaded,changed,self.prefix,self.plan)

    def test_reconstruction(self):
        # Only command-level bytecode and kernel parsing are simulated here.
        # Recheck policy, admitted resources, cumulative maps and real files.
        old = self.root
        def write(name,obj):
            path = old/name
            path.write_text(json.dumps(obj,indent=2,sort_keys=True)+'\n')
            return run.sha(path)
        plan_digest = write('knot-plan.json',self.plan)
        self.assertEqual(plan_digest,run.PLAN)
        inputs = {str(old/name):run.sha(old/name) for name in (*self.files,'knot-plan.json')}
        entries,receipts = [],{}
        for i,job in enumerate(self.jobs,1):
            attempt = old/'evidence'/str(i)
            attempt.mkdir(exist_ok=True)
            write(attempt/'admission.json',{'effective_headroom_bytes':8*run.current.GIB})
            entries.append(dict(attempt=str(attempt),label=job['label'],cwd=str(old),command=job['command']))
            outputs = {p:'f'*64 for p in job['outputs']}
            receipts[str(attempt)] = dict(inputs=inputs.copy(),expected_outputs=job['outputs'],outputs=outputs,
                policy=dict(timeout_seconds=job['seconds'],sampling_seconds=0.1,
                            rss_cap_bytes=run.current.GIB,reserve_bytes=7*run.current.GIB),
                sampled_peak_group_rss_bytes=run.current.GIB,minimum_headroom_bytes=7*run.current.GIB)
            inputs.update(outputs)
        (old/'evidence'/'23'/'command.log').write_text('synthetic object inventory')
        origin = dict(knot1350_result_sha256='5'*64,knot1350_review_sha256='a'*64)
        result = dict(first=1351,last=1417,commands=entries,inputs=inputs,proof_acceptance=False,
                      full_port_complete=False,**origin,stage3_review_sha256=run.knot.PINS[run.knot.REVIEW],
                      baseline_units=self.linked,loaded_units=self.loaded+self.units,
                      audit_sha256=write('knot-audit.json',self.report),
                      status='knot_mathematical_replay_passed_pending_review')
        def prepare(root,last):
            self.assertEqual((root,last),(old,1417))
            return (self.plan,self.jobs,self.files.copy(),{},{},{old},self.linked,self.loaded,
                    self.units,self.old,self.prefix)
        def verify(entry,runner,cache):
            self.assertEqual(runner,run.current.RUNNER_SHA)
            return receipts[entry['attempt']]
        self.enterContext(patch.object(run,'ROOT',old))
        self.enterContext(patch.object(run.current.hol_evidence,'verify_command',side_effect=verify))
        self.enterContext(patch.object(run.current,'linked_units',return_value=self.linked))
        def replay():
            write('knot-result.json',result)
            return run.reconstruct(old,1417,prepare,origin)
        summary = replay()
        self.assertTrue(summary['audit_reproduced'])
        self.assertFalse(summary['proof_acceptance'] or summary['full_port_complete'])
        self.assertEqual(summary['segment_renamings'],[2,1,1,0])
        self.assertEqual(summary['registered_units'],1887)
        self.assertEqual(summary['new_constants'],556)
        self.assertEqual(summary['new_definitions'],524)
        self.assertEqual(len(summary['new_types']),16)
        self.assertEqual(summary['runtime_log_sha256'],run.sha(self.log))
        for entry,key,value in [(entries[-1],'timeout_seconds',2400),(entries[0],'timeout_seconds',3600),
                                (entries[-1],'reserve_bytes',2**30),(entries[3],'sampling_seconds',0.25)]:
            policy = receipts[entry['attempt']]['policy']
            with self.subTest(key=key),patch.dict(policy,{key:value}),self.assertRaises(ValueError):
                replay()
        with patch.dict(result,dict(audit_sha256='0'*64)),self.assertRaises(ValueError):
            replay()
        with patch.dict(result,dict(loaded_units=result['loaded_units'][:-1])),self.assertRaises(ValueError):
            replay()
        with patch.dict(result,dict(proof_acceptance=True)),self.assertRaises(ValueError):
            replay()


if __name__ == '__main__':
    unittest.main()
