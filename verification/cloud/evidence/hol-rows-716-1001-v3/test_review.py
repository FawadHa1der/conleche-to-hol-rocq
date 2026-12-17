"""Lightweight offline controls and synthetic review failures. No proof process."""
from collections import deque
import copy
import io
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import Mock, patch

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import review as r
import hol_knot_decoder_schedule as driver
import hol_decoder_fresh as fresh
import hol_knot_decoder_retry as retry_driver
import hol_knot_decoder as original_driver
from test_hol_knot_inductive import fixture, trace, raw
from test_hol_knot_abbrevs import records
from test_hol_knot_lfp_segment import letter_codes
from hol_stage2_inductives import _all, _app, _bind, _eq, _fun, _join, _type
from hol_stage2_linux_audit_v1 import BOOL, _alpha

c = r.controls


def batch(last):
    prior = c.preview_prefix(last)
    plan, files, units, opens, control = c.recipe(prior, last)
    return prior, plan, files, units, opens, control


class Source(unittest.TestCase):
    def test_recipes_and_selection(self):
        with patch.object(r, 'predecessor', side_effect=AssertionError):
            for last in (716, 735, 829, 1001):
                preview = c.source_fixture(last)
                for k, v in driver.static_preview(last).items():
                    if k != 'observer_sha256':
                        self.assertEqual(preview[k], v, (last, k))
                if last == 1001:
                    for k, v in retry_driver.static_preview(last).items():
                        self.assertEqual(preview[k], v, (last, k))
                self.assertEqual(preview['sources'], last-715)
                self.assertEqual(preview['expected_abbreviation_snapshots'], last-712)
                self.assertFalse(preview['component_replay_accepted'] or preview['proof_acceptance']
                                 or preview['full_port_complete'] or preview['predecessor_checked'])
        self.assertEqual((preview['plan_inputs'], preview['expected_commands']), (617, 284))
        self.assertEqual(preview['bodies'], dict(new_definition=91, new_recursive_definition=7))
        self.assertEqual(preview['expected_new_definitions'], 98)
        for outside in (715, 1002, True, 716.0):
            with self.assertRaises(ValueError):
                c.source_fixture(outside)

    def test_driver_and_hash_policy(self):
        self.assertEqual(r.checker_pins(), c.digest(r.DRIVER.read_bytes()))
        self.assertEqual(driver.RESULT715, r.RESULT715)
        self.assertEqual(driver.REV715, r.REV715)
        retry = r.prior_checker()
        self.assertEqual(retry.BUILD, r.NATIVE/'hol-rows-568-715-v3')
        self.assertEqual(retry.retry.summary(), original_driver.retry.tactics.changes())
        prev = retry.base
        self.assertEqual(prev.prior_checker().DRIVERS['linux_job_parallel.py'], r.PARALLEL_SHA)
        self.assertNotEqual(prev.prior_checker().ext.s2.RUNNER_SHA, r.PARALLEL_SHA)
        with self.assertRaises(ValueError):
            r.original_driver('a'*64, None)
        with patch.object(r, 'DRIVER_TEMPLATE', '0'*64), self.assertRaises(ValueError):
            r.checker_pins()
        with patch.object(r, 'REV715', None), self.assertRaisesRegex(ValueError, 'unverified'):
            r.predecessor(retry, prev.prior_checker())
        with patch.object(r, 'IRUN_REVIEW','0'*64), self.assertRaises(ValueError):
            r.prior_checker()
        with patch.object(r, 'RESULT715','0'*64), patch.object(r,'REV715','a'*64), \
             patch.object(r,'PRIOR',retry.retry.BUILD), self.assertRaisesRegex(ValueError, 'wrong scheduled IRUN build'):
            r.predecessor(retry, prev.prior_checker())

    def test_deferred_registry(self):
        prior, plan, files, units, opens, control = batch(1001)
        self.assertTrue(set(prior+units).isdisjoint(c.DEFERRED.values()))
        for u in c.DEFERRED.values():
            with self.subTest(u=u),self.assertRaisesRegex(ValueError,'different IRUN registry'):
                c.recipe([u]+prior,1001)
        with self.assertRaises(ValueError):
            c.recipe(prior[1:],1001)
        with self.assertRaises(ValueError):
            c.recipe(prior[:567]+[prior[568],prior[567]]+prior[569:],1001)
        with patch.object(c,'PENDING_HEADS',{'c_unionTagged'}),self.assertRaisesRegex(ValueError,'quotation'):
            c.recipe(prior,1001)
        with self.assertRaisesRegex(ValueError,'invalid review selection'):
            r.review(1001,1)
        with self.assertRaisesRegex(ValueError,"invalid review selection"):
            r.review(1001,2)
        with self.assertRaisesRegex(ValueError,"invalid review selection"):
            r.review(999,3)

    def test_reject_edits(self):
        prior, plan, files, units, opens, control = batch(829)
        name = c.UNIT.lower()+'.ml'
        with self.assertRaises(ValueError):
            c.source_review(plan, {**files, name: files[name]+b' '})
        bad = copy.deepcopy(plan)
        decl = bad['expected_exact_declaration_bindings'][1]
        decl['quotation'] = decl['quotation'].replace('n<k', 'k<n')
        decl['quotation_sha256'] = c.digest(decl['quotation'].encode())
        with self.assertRaisesRegex(ValueError, 'disjoint union'):
            c.source_review(bad, files)
        bad = copy.deepcopy(plan)
        bad['expected_exact_declaration_bindings'][-2:] = reversed(bad['expected_exact_declaration_bindings'][-2:])
        with self.assertRaisesRegex(ValueError, 'roster'):
            c.source_review(bad, files)
        bad = copy.deepcopy(plan)
        vis = bad['interface_plan']['source_visibility_candidates']['Source_call_domain_reading']
        vis['resolution']['chosen'] = 'Nat_install'
        with self.assertRaisesRegex(ValueError, 'ST_PIV_CONGR'):
            c.source_review(bad, files)
        vis['resolution']['chosen'] = 'Con_leche'
        vis['candidate_additional_opens'].append('Nat_install')
        with self.assertRaisesRegex(ValueError, 'opens'):
            c.source_review(bad, files)
        bad = copy.deepcopy(plan)
        bad['expected_exact_exports'][0]['quotation'] += ' '
        with self.assertRaisesRegex(ValueError, 'quotation'):
            c.source_review(bad, files)
        with self.assertRaises(ValueError):
            c.recipe(prior[:-1], 829)
        with self.assertRaises(ValueError):
            c.continuation(units[::-1])

    def test_full_schedule(self):
        old = Path("/synthetic/previous")
        build = Path('/synthetic/hol-rows-716-1001-v3')
        def template(unit, parser):
            pp = ['-pp', 'parser'] if parser else []
            return dict(label='compile_'+unit, seconds=90, command=['ocamlc', '-I', str(old), *pp, '-c',
                        unit.lower()+'.ml', '-o', unit.lower()+'.cmo'],
                        outputs=[str(old/(unit.lower()+e)) for e in ('.cmo', '.cmi')])
        def fixed(label):
            return dict(label=label, command=[label], outputs=[], seconds=2400 if label=='ocamlrun' else 90)
        original = [fixed('boot'), template(driver.irun.AUDITOR, True), template(driver.irun.TERMINAL, False),
                    fixed('link'), fixed('ocamlobjinfo'), fixed('ocamlrun')]
        prior, plan, files, units, opens, control = batch(1001)
        actual = driver.schedule(build, driver.pins.relocate(original, old, build), units, opens)
        with patch.object(r, "PRIOR", old):
            independent = r.schedule(dict(commands=original), units, opens, build)
        self.assertEqual(len(independent), 284)
        self.assertEqual(independent, [(a['label'], a['command'], set(a['outputs'])) for a in actual])
        self.assertEqual(c.after_counts(plan), (3, 2699, 34, 83, 2859))


class Inventory(unittest.TestCase):
    def test_only_two_digest_substitutions(self):
        original = r.SCHEDULED.read_text()
        result, review = 'a'*64, 'b'*64
        # Test both before and after the live pins are installed.
        for name, value in [('RESULT715', r.RESULT715), ('REV715', r.REV715)]:
            original = original.replace(f'{name} = {value!r}', f'{name} = None')
        data = original.replace('RESULT715 = None', f'RESULT715 = {result!r}')
        data = data.replace('REV715 = None', f'REV715 = {review!r}').encode()
        fake = Mock()
        fake.resolve.return_value = fake
        with patch.object(r, 'SCHEDULED', fake):
            fake.read_bytes.return_value = data
            self.assertEqual(r.original_driver(result, review), c.digest(data))
            with self.assertRaises(ValueError):
                r.original_driver(review, result)
            fake.read_bytes.return_value = data + b' '
            with self.assertRaisesRegex(ValueError, 'driver change'):
                r.original_driver(result, review)

    def test_retry_handoff(self):
        # Only catalogue bytes and pinned reviewer code are read. Replace the
        # authenticated live boundary with synthetic records and inspect every
        # argument forwarded to the real v3 review helpers.
        retry = r.prior_checker()
        prev = retry.base
        lfp = prev.prior_checker()
        prefix = prev.controls.preview_prefix(715)
        plan, files, units, opens, control = retry.recipe(prefix)
        parent = dict(baseline_units=prefix[:-2],loaded_units=prefix[-2:])
        jobs = [object() for _ in range(139)]
        record = dict(review_sha256='c'*64, command_inputs=6643, proof_acceptance=False,
                      full_port_complete=False, bootstrap_sha256=c.digest(b'boot'+control),
                      observer_sha256=retry.OBSERVER_SHA)
        checked = dict(runtime_log_sha256='runtime',proof_acceptance=False,full_port_complete=False)
        prior = dict(inputs=dict.fromkeys(range(6643)),baseline_units=list(range(428)),
                     loaded_units=list(range(735))+c.PREVIOUS)
        audit = {'synthetic':True}
        with patch.object(r,'RESULT715','a'*64), patch.object(r,'REV715','b'*64), \
             patch.object(r.os,'chdir'), patch.object(lfp,'read',side_effect=[record,checked]) as read, \
             patch.object(prev,'predecessor',return_value=(parent,'prior.log','prior hash',b'boot')), \
             patch.object(prev,'schedule',return_value=jobs) as schedule, \
             patch.object(prev,'inventory',return_value={'stage':'v3'}) as source, \
             patch.object(retry,'inventory',return_value={'exact':'inputs'}) as extended, \
             patch.object(retry,'verify_evidence',return_value=(checked,prior,audit,'runtime.log')) as verify, \
             patch.object(r,'check_previous') as review:
            result = r.predecessor(retry,lfp)
        self.assertEqual(read.call_args_list[0].args,(r.FOLDER/'component-review.json','b'*64))
        self.assertEqual(read.call_args_list[1].args,(r.FOLDER/'checked-replay.json','c'*64))
        self.assertEqual(result[:4],(prior,'runtime.log','runtime',b'boot'+control))
        self.assertTrue(callable(result[4]))
        schedule.assert_called_once_with(parent,units,opens,retry.BUILD)
        files[r.ext.BOOT] = b'boot'+control
        source.assert_called_once_with(lfp,parent,'prior.log','prior hash',retry.BUILD,plan,files,r.IRUN_DRIVER)
        extended.assert_called_once_with({'stage':'v3'},jobs)
        checker,monitor,*rest = verify.call_args.args
        self.assertIs(checker,lfp)
        self.assertEqual(monitor.DRIVER,'verification/cloud/hol_knot_irun_schedule.py')
        self.assertEqual(rest,[parent,prefix,plan,files,units,jobs,{'exact':'inputs'}])
        review.assert_called_once_with(retry,record,checked,audit)

    def test_exact_inherited_objects_and_control_inventory(self):
        retry = r.prior_checker()
        lfp = retry.base.prior_checker()
        prior = Path('/synthetic/irun')
        build = Path('/synthetic/decoder')
        log = prior/'evidence'/'runtime'/'command.log'
        loaded = ['Fixture'+str(i) for i in range(737)]
        old = {str(prior/'old.ml'): 'source', str(prior/'knot-plan.json'): 'discard',
               str(prior/r.ext.BOOT): 'replace', str(prior/'boot.cmi'): 'excluded',
               '/synthetic/external': 'keep'}
        old.update({str(path):pin for path,pin in {**retry.retry.EXTRA,**retry.ADDED}.items()})
        source = str(r.CLOUD.parents[1]/'hol-light'/retry.retry.NAME)
        old[source] = retry.retry.SOURCE_SHA
        old[str(prior/retry.retry.NAME)] = retry.retry.STAGED_SHA
        for u in loaded:
            for suffix in ('.cmo', '.cmi'):
                name = u.lower()+suffix
                old[str(prior/name)] = name
        origin = dict(inputs=old, loaded_units=loaded, audit_sha256='verified audit')
        bound = {}
        preview, _, _, _ = retry_driver.selection(c.preview_prefix(1001), bound, 1001)
        plan = dict(inputs={**preview['inputs'], '/synthetic/extra': 'new source'})
        files = {r.ext.BOOT: b'new entrypoint', 'knot-plan.json': b'new plan'}
        # Only the fixture evidence paths change. All existing driver SHA checks stay on.
        class Evidence:
            def __init__(self, name):
                self.name = name
            def __truediv__(self, name):
                return Evidence(name)
            def __str__(self):
                return '/synthetic/evidence/' + self.name
            def resolve(self, strict):
                return self
            def exists(self):
                return False

        with patch.object(r, 'PRIOR', prior), patch.object(r, 'FOLDER', Evidence('root')), \
             patch.object(r, 'OLD', Evidence('component-review.json')), patch.object(lfp, 'sha', return_value='pin'):
            result = r.inventory(retry, lfp, origin, log, 'verified log', build, plan, files, c.digest(r.DRIVER.read_bytes()))
            self.assertEqual(result[str(build/'old.ml')], 'source')
            self.assertEqual(result[str(build/r.ext.BOOT)], c.digest(files[r.ext.BOOT]))
            self.assertNotIn(str(prior/'old.ml'), result)
            self.assertNotIn(str(prior/'boot.cmi'), result)
            self.assertNotIn(str(build/'boot.cmi'), result)
            self.assertEqual(result['/synthetic/external'], 'keep')
            self.assertEqual(result['/synthetic/extra'], 'new source')
            self.assertEqual(result[str(log)], 'verified log')
            for i, u in enumerate(loaded):
                for suffix in ('.cmo', '.cmi'):
                    key = u.lower()+suffix
                    self.assertEqual(result[str(build/key)], key)
                    self.assertEqual(str(prior/key) in result, i >= 591)
            self.assertEqual({k: result[k] for k in bound}, bound)
            for path, h in r.ORIGINAL.items():
                self.assertEqual(result[str(path)], h)
            self.assertEqual(result[str(r.DRIVER)], r.DRIVER_SHA)
            self.assertEqual(result[str(r.MONITOR)], r.MONITOR_SHA)
            for path, h in retry_driver.CHECKERS.items():
                self.assertEqual(result[str(path)], h)
            for path in [source,str(prior/retry.retry.NAME),*map(str,retry.retry.EXTRA),*map(str,retry.ADDED)]:
                with self.subTest(path=path), patch.dict(old,{path:'changed'}), self.assertRaises(ValueError):
                    r.inventory(retry, lfp, origin, log, 'verified log', build, plan, files, 'driver')
            with patch.dict(old,{str(prior/'source_container_generated_history.ml'):'unexpected'}), \
                 self.assertRaisesRegex(ValueError,'staged deferred'):
                r.inventory(retry,lfp,origin,log,'verified log',build,plan,files,'driver')
            old[str(r.CLOUD/'linux_job_parallel.py')] = 'invalid'
            with self.assertRaisesRegex(ValueError, 'input conflict'):
                r.inventory(retry, lfp, origin, log, 'verified log', build, plan, files, 'driver')


NUM = _type('num')
LESS = ('c', '<', _fun(NUM, NUM, BOOL))
TRUE = ('c', 'T', BOOL)


def prior_steps():
    prior = r.prior_checker().base
    earlier = prior.controls.preview_prefix(568)
    plan, _, units, _, _ = prior.recipe(earlier, 568)
    old, new, proofs, _ = fixture(plan)
    rows = trace(plan, units, earlier, proofs)
    report = driver.irun.audit_records(old, new, plan, rows, earlier, units)
    audit = json.loads(c.encoded(original_driver.previous.combined(report, plan)))
    checked = dict(type_witnesses=0, relation_witnesses=3, inductive_relations=[prior.HEAD],
                   new_constants=1, new_definitions=1, new_types={}, exports=5, declarations=0, renamings=0)
    return prior, old, new, plan, audit, checked, rows


def steps(old, last=716, use_maps=True):
    old = copy.deepcopy(old)
    prior, plan, _, units, _, _ = batch(last)
    a = ('var', 'A')
    core = _type('set_core', a)
    old['types']['set_core'] = 1
    old['constants'].update({'<': LESS[2], 'c_kpair': _fun(core, a, a, a), 'c_app': _fun(core, a, a, a),
                             'c_vnat': _fun(core, NUM, a), 'c_sep': _fun(core, a, _fun(a, BOOL), a),
                             'c_sigmaPairs': _fun(core, a, _fun(a, a), a), 'c_omega': _fun(core, a),
                             'c_natFibre': _fun(core, _fun(NUM, a), a, a)})
    s, v = _type('st_ops'), _type('V')
    x, y = ('var', 'X'), ('var', 'Y')
    pair = _type('prod', x, y)
    old['types']['st_ops'] = 0
    old['constants'].update({'SetTheory': _fun(s, BOOL), 'st_mem': _fun(s, v, v, BOOL),
                             'st_core': _fun(s, _type('set_core', v)), 'FST': _fun(pair, x),
                             'SND': _fun(pair, y), 'c_subset': _fun(core, a, a, BOOL)})
    old.update(type_rows=list(old['types'].items()), constant_rows=list(old['constants'].items()))
    new = copy.deepcopy(old)
    output = [['DECODER_EXPORT', row['name'], '0', '0', raw(TRUE), raw(TRUE)]
              for row in plan['expected_exact_exports']]
    declarations = plan['expected_exact_declaration_bindings']
    for item, eq in zip(declarations[:2], c.union_equations(LESS), strict=True):
        head, body = eq[1][2], eq[2]
        new['constants'][head[1]] = head[2]
        new['constant_rows'].insert(0, (head[1], head[2]))
        new['terms']['DEFINITION'].insert(0, dict(alpha=_alpha(eq), free_variables=0))
        args = []
        while body[0] == 'l':
            args.append(body[1])
            body = body[2]
        theorem = raw(_all(args, _eq(a, _app(head, *args), body)))
        output.append(['DECODER_DECLARATION', item['name'], '0', '0', theorem, theorem])
    left = c.class_formulas(*[('var',n) for n in ('?9','?11','?812')])
    right = c.class_formulas(*[('var',n) for n in ('?2','?99','?12')])
    left.update(c.class_formulas(*[('var',n) for n in ('?9','?11','?812')], fitted=True))
    right.update(c.class_formulas(*[('var',n) for n in ('?2','?99','?12')], fitted=True))
    def register(event, name, source, actual):
        row = [event, name, '0', '0', raw(actual), raw(actual)]
        if use_maps:
            return [['DECODER_RENAME',name,'?11,?812,?9','?99,?12,?2',raw(source)],row]
        return [row]
    def user_form(primitive):
        head, body = primitive[1][2], primitive[2]
        args = []
        while body[0] == 'l':
            args.append(body[1])
            body = body[2]
        return _all(args, _eq(v, _app(head, *args), body))
    if last >= 718:
        for name in ([c.MEMBER, c.SUBSET] + ([c.F_MEMBER, c.F_SUBSET] if last >= 720 else [])):
            at, = [i for i,row in enumerate(output) if row[1]==name]
            output[at:at+1] = register('DECODER_EXPORT',name,left[name],right[name])
    for item in declarations[2:]:
        head, name, ty = item['head'], item['name'], BOOL
        const = ('c', head, ty)
        theorem = raw(_eq(ty, const, TRUE))
        body = TRUE
        if name in (c.CLASS,c.FITTED):
            eq = right[name]
            ty, body = eq[1][2][2], eq[2]
            new['constants'][head] = ty
            new['constant_rows'].insert(0, (head, ty))
            new['terms']['DEFINITION'].insert(0, dict(alpha=_alpha(eq), free_variables=0))
            output.extend(register('DECODER_DECLARATION',name,user_form(left[name]),user_form(eq)))
            continue
        if head in ('source_classUnion', 'source_fittedClassUnion'):
            types = [s, NUM, _fun(NUM, _type('source_lfp_datum')), _fun(NUM, _type('kname'), NUM),
                     _fun(NUM, NUM, v), _fun(NUM, NUM)]
            ty = _fun(*types, v)
            const = ("c",head,ty)
            args = [('v',str(i),t) for i,t in enumerate(types)]
            body = _bind(None,args,_app(args[4],args[1],args[1]))
            theorem = raw(user_form(_eq(ty,('c',head,ty),body)))
        if item['kind'] == 'new_recursive_definition':
            code, code_ty = letter_codes(head)
            g, n = ('v', 'g', _fun(code_ty, ty)), ('v', 'n', code_ty)
            predicate = _bind(None, [g], _all([n], _eq(ty, _app(g, n), TRUE)))
            choice = ('c', '@', _fun(_fun(g[2], BOOL), g[2]))
            body = _app(choice, predicate, code)
            output.append(['DECODER_HEAD', name, head, raw(_eq(ty, ('v', head, ty), TRUE))])
        new['constants'][head] = ty
        new['constant_rows'].insert(0, (head, ty))
        new['terms']['DEFINITION'].insert(0, dict(alpha=_alpha(_eq(ty, const, body)), free_variables=0))
        output.append(['DECODER_DECLARATION', name, '0', '0', theorem, theorem])
    if last > 716:
        def polymorphic(var):
            ty = ('var', var)
            x = ('v', 'x', ty)
            return raw(_all([x], _eq(ty, x, x)))
        output[0][-2:] = [polymorphic('?79')] * 2
        output.insert(0, ['DECODER_RENAME', output[0][1], '?4', '?79', polymorphic('?4')])
    rows = []
    abbr = driver.irun.abbrevs
    table = {**abbr.PRIOR, abbr.PIN: abbr.PIN_TYPE}
    for label, unit, *fields in records(units, table):
        row = [label.replace('NEXT_', 'DECODER_'), unit, *fields]
        if row == ['DECODER_LOADING', c.AUDITOR]:
            rows.extend([row, *output, ['DECODER_COMPLETE']])
        elif row == ['DECODER_LOADING', c.TERMINAL]:
            rows.extend([row, ['DECODER_END']])
        elif row[0] == 'DECODER_UNITS':
            rows.append(row + sorted(prior + units[:units.index(unit)+1]))
        else:
            rows.append(row)
    audit = json.loads(c.encoded(fresh.audit_records(old, new, plan, rows, prior, units)))
    checked = dict(type_witnesses=0, relation_witnesses=0, inductive_relations=[],
                   new_constants=len(declarations), new_definitions=len(declarations), new_types={},
                   exports=len(plan['expected_exact_exports']), declarations=len(declarations), renamings=sum(row[0]=='DECODER_RENAME' for row in output))
    return old, new, plan, audit, checked, prior, units, rows, output


class Decoder(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.before = prior_steps()
        cls.data = steps(cls.before[2])

    def test_rebuild_previous_witnesses(self):
        prev, old, new, plan, audit, checked, rows = self.before
        events = [row for row in rows if row[0] in c.RELATION_FIELDS]
        self.assertEqual(events[0][0], 'IRUN_REGISTER')
        result = prev.mathematical_review(old, new, plan, audit, checked, deque(events))
        proofs = audit['auxiliary_witnesses']
        self.assertEqual(result['relation_witness_sha256'], {
            name: c.digest(bytes.fromhex(proofs[name])) for name in prev.controls.WITNESSES})
        self.assertNotEqual(list(proofs), prev.controls.WITNESSES)
        for key in ('IRUN_REGISTER', 'IRUN_RULES', 'IRUN_WITNESS', 'IRUN_EXPORT'):
            i = next(i for i, event in enumerate(events) if event[0] == key)
            with self.subTest(key=key), self.assertRaises(ValueError):
                prev.mathematical_review(old, new, plan, audit, checked, deque(events[:i]+events[i+1:]))
        bad = copy.deepcopy(audit)
        bad['auxiliary_witnesses'][prev.controls.WITNESSES[0]] = events[-1][-1]
        with self.assertRaisesRegex(ValueError, 'witness coverage'):
            prev.mathematical_review(old, new, plan, bad, checked, deque(events))

    def test_prior_review(self):
        retry = r.prior_checker()
        prev, _, _, _, audit, _, _ = self.before
        proofs = audit['auxiliary_witnesses']
        common = dict(first=568, last=715, inductive_relations=[prev.HEAD], relation_witnesses=3,
                      commands=139, plan_sha256=retry.PLAN_SHA, audit_sha256='audit',
                      runtime_log_sha256='runtime', result_sha256='result', declarations=42,
                      new_constants=43, type_witnesses=0, **retry.summary())
        checked = dict(**common, audit_reproduced=True, sources=144, registered_units=1165,
                       exports=447, new_types={}, new_definitions=43, renamings=1)
        abbr = dict(audit['abbreviations'], snapshots=147)
        record = dict(**common, component_replay_accepted=True, previous_review_sha256=prev.REV567,
                      mathematical_prefix_before=908, mathematical_prefix_after=943, mathematical_sources_after=1052,
                      mathematical_sources_added=144, registered_units_before=1019, registered_units_after=1165,
                      closed_exports=447, bodies=dict(new_definition=39, new_recursive_definition=3),
                      new_type_operators=0, new_basic_definitions=43, preserved_axioms=3, preserved_rewrites=34,
                      snapshots=dict(LFP=list(c.LFP_BASE), IRUN=list(c.BASE)), generated_type_renamings=['U.x'],
                      statements_changed=0, command_inputs=6643, abbreviations=abbr, relation_witness_sha256={
                          name: c.digest(bytes.fromhex(value)) for name, value in proofs.items()})
        report = dict(audit, abbreviations=abbr)
        with patch.object(r, 'RESULT715', 'result'):
            r.check_previous(retry, record, checked, report)
            for field, value in [('deferred_orders',[]),('contiguous_through',715),('source_changes',0), ('source_changes',True),
                                 ('changed_module','Other'), ('tactic_changes',retry.retry.CHANGES[::-1]),
                                 ('original_source_sha256',retry.retry.STAGED_SHA),
                                 ('staged_source_sha256',retry.retry.SOURCE_SHA)]:
                with self.subTest(field=field), self.assertRaises(ValueError):
                    r.check_previous(retry, {**record,field:value}, checked, report)
                with self.subTest(field=field), self.assertRaises(ValueError):
                    r.check_previous(retry, record, {**checked,field:value}, report)
            for field,value in [('mathematical_prefix_after',1052), ('mathematical_sources_after',1056),\
                                ('statements_changed',False),('statements_changed',1),('command_inputs',6650)]:
                with self.subTest(field=field), self.assertRaises(ValueError):
                    r.check_previous(retry, {**record,field:value}, checked, report)
            for field, value in [('relation_witnesses', 0), ('inductive_relations', []),
                                 ('type_witnesses', 3), ('new_constants', 47), ('new_definitions', 47)]:
                with self.subTest(field=field), self.assertRaises(ValueError):
                    r.check_previous(retry, record, {**checked, field: value}, report)
            with self.assertRaisesRegex(ValueError, 'witnesses'):
                r.check_previous(retry, dict(record, relation_witness_sha256={}), checked, report)

    def test_order_constant(self):
        n, d, i = [('v', x, NUM) for x in 'ndi']
        def audit(upper):
            theorem = _all([n, d, i], _join('==>', _app(LESS, i, upper), TRUE))
            return dict(exports=[dict(name=c.ORDER_THEOREM, quotation_sha256=c.ORDER_QUOTE,
                                      actual={'hex': raw(theorem)})])
        self.assertEqual(c.order_constant(audit(n), self.data[0]), LESS)
        with self.assertRaisesRegex(ValueError, 'natural comparison'):
            c.order_constant(audit(d), self.data[0])

    def test_union_and_exports(self):
        old, new, plan, audit, checked, _, _, _, output = self.data
        result = c.mathematical_review(old, new, plan, audit, checked, deque(output), LESS)
        self.assertEqual(result['checked_union_heads'], ['c_unionTagged', 'c_unionSet'])
        self.assertEqual(result['relation_witnesses'], 0)
        self.assertEqual(result['bodies'], {'new_definition': 2})
        self.assertEqual(result['generated_type_renamings'], [])
        for i in range(len(output)):
            with self.subTest(i=i), self.assertRaises(ValueError):
                c.mathematical_review(old, new, plan, audit, checked, deque(output[:i]+output[i+1:]), LESS)
            for k in (2, 3):
                bad = copy.deepcopy(output)
                bad[i][k] = '1'
                with self.subTest(i=i, k=k), self.assertRaises(ValueError):
                    c.mathematical_review(old, new, plan, audit, checked, deque(bad), LESS)
        for trailing in (['DECODER_REGISTER'], ['IRUN_RULES'], output[-1]):
            with self.assertRaisesRegex(ValueError, 'trailing record'):
                c.mathematical_review(old, new, plan, audit, checked, deque([*output, trailing]), LESS)

    def test_recursion_and_generated_names(self):
        old, new, plan, audit, checked, prior, units, rows, output = steps(self.before[2], 829)
        semantic = c.mathematical_review(old, new, plan, audit, checked, deque(output), LESS)
        self.assertEqual(semantic['bodies']['new_recursive_definition'], 3)
        self.assertEqual(semantic['generated_type_renamings'], [output[0][1], c.MEMBER, c.SUBSET, c.F_MEMBER, c.F_SUBSET, c.CLASS, c.FITTED])
        wrong = copy.deepcopy(output)
        wrong[0][3] = '?4'
        with self.assertRaisesRegex(ValueError, 'generated type variable'):
            c.mathematical_review(old, new, plan, audit, checked, deque(wrong), LESS)
        wrong = copy.deepcopy(output)
        heads = [x for x in wrong if x[0] == 'DECODER_HEAD']
        heads[0][-1] = heads[1][-1]
        with self.assertRaisesRegex(ValueError, 'wrong recursive name'):
            c.mathematical_review(old, new, plan, audit, checked, deque(wrong), LESS)
        bad = copy.deepcopy(new)
        definition = bad['terms']['DEFINITION'][0]
        equation = definition['alpha']
        definition['alpha'] = (equation[0], equation[1], (*equation[2][:2], letter_codes('wrong_head')[0]))
        with self.assertRaisesRegex(ValueError, 'bad specification code'):
            c.mathematical_review(old, bad, plan, audit, checked, deque(output), LESS)

    def test_multivariable_rename(self):
        old, new, plan, audit, checked, _prior, _units, _rows, output = steps(self.before[2], 720)
        def review(events=output, report=audit, state=new):
            return c.mathematical_review(old, state, plan, report, checked, deque(events), LESS)
        result = review()
        for name in c.CLASS_QUOTES | c.FITTED_QUOTES:
            self.assertEqual(result['generated_type_maps'][name],{'?11':'?99','?812':'?12','?9':'?2'})
        start, = [i for i,row in enumerate(output) if row[:2] == ['DECODER_RENAME', c.MEMBER]]
        for a,b in [('?11,?812','?99,?12'),('?11,?812,?9','?12,?99,?2'),
                    ('?11,?812,?9','?99,?12,?12'),('?11,?11,?9','?99,?12,?2'),
                    ('?11,?812,?9','?99,?12,?9'),('?11,?812,?9','?99,?12,'),
                    ('?9,?11,?812','?2,?99,?12'),('?11,?812,?9,A','?99,?12,?2,B'),
                    ('?11,?812,?9','?99,?12,V'),('?11,?812,?9','?99,?12,?٥'),
                    ('?11,?812,?9,?99','?99,?12,?2,?5'),('?11,?812,?9,?93','?99,?12,?2,?5')]:
            bad = copy.deepcopy(output)
            bad[start][2:4] = [a,b]
            with self.subTest(a=a,b=b),self.assertRaises(ValueError):
                review(events=bad)
        bad = copy.deepcopy(output)
        bad[start][-1] = raw(TRUE)
        with self.assertRaises(ValueError):
            review(events=bad)
        bad = copy.deepcopy(audit)
        bad['renamings'][1]['to']='?2,?99,?12'
        with self.assertRaisesRegex(ValueError,'fresh type coverage'):
            review(report=bad)
        with self.assertRaises(ValueError):
            review(events=output[:start]+output[start+1:])
        with self.assertRaises(ValueError):
            review(events=output[:start]+[output[start]]+output[start:])
        bad = copy.deepcopy(new)
        index, = [i for i,d in enumerate(plan['expected_exact_declaration_bindings']) if d['name']==c.CLASS]
        bad['terms']['DEFINITION'][len(plan['expected_exact_declaration_bindings'])-index-1]['alpha']=TRUE
        with self.assertRaisesRegex(ValueError,'class predecessor scheme'):
            review(state=bad)

    def test_unrenamed_class_domain(self):
        old, new, plan, audit, checked, _, _, _, output = steps(self.before[2], 720, use_maps=False)
        result = c.mathematical_review(old, new, plan, audit, checked, deque(output), LESS)
        self.assertEqual(result['generated_type_maps'],{output[0][1]:{'?4':'?79'}})
        x, y, z = [('var', t) for t in ('?2','?99','?12')]
        for name in c.CLASS_QUOTES | c.FITTED_QUOTES:
            trial = c.class_formulas(x,y,z) | c.class_formulas(x,y,z,fitted=True)
            c.check_class(name, None, _alpha(trial[name]))
            for args in ((x,y,y),(x,NUM,z),(x,y,('var','X')),(x,y,_type('list',z))):
                with self.subTest(name=name,args=args),self.assertRaises(ValueError):
                    c.check_class(name,None,_alpha(c.class_formulas(*args, fitted=name in c.FITTED_QUOTES)[name]))
            for other in trial.keys()-{name}:
                with self.assertRaises(ValueError):
                    c.check_class(name,None,_alpha(trial[other]))

    def test_rigid_types_and_binders(self):
        def tree(t, named, name='P', body=0):
            x, y = ('v',name,('var',t)), ('v','y',('var',named))
            v = ('v','x',x[2])
            return _alpha(_all([x,y,v],_eq(x[2],x,(v,x)[body])))
        a = tree('?3','A','?3')
        b = tree('?7','A')
        self.assertEqual(c.type_map('?3','?7',a,b,b),({'?3':'?7'},{'?7':'?3'}))
        for wrong in [tree('?7','B'),tree('?7','A',body=1),tree('A','A'),tree('?7','?7')]:
            with self.assertRaises(ValueError):
                c.type_map('?3','?7',a,wrong,wrong)
        rigid = ('free','?3',_fun(('var','A'),('var','?3')))
        self.assertEqual(c.transport(rigid,{'?3':'?7'}),('free','?3',_fun(('var','A'),('var','?7'))))


    def test_changed_state_or_summary(self):
        old, new, plan, audit, checked, _, _, _, output = self.data
        def reject(state=new, report=audit, summary=checked, less=LESS):
            with self.assertRaises(ValueError):
                c.mathematical_review(old, state, plan, report, summary, deque(output), less)
        reject(less=('c', '>', LESS[2]))
        for k in ('DEFINITION', 'AXIOM', 'REWRITE'):
            bad = copy.deepcopy(new)
            bad['terms'][k].append({})
            reject(bad)
        for i in (0, 1, 2):
            bad = copy.deepcopy(new)
            bad['terms']['DEFINITION'][i]['alpha'] = ('c', 'T', BOOL)
            reject(bad)
        bad = copy.deepcopy(new)
        bad['constant_rows'][:2] = reversed(bad['constant_rows'][:2])
        reject(bad)
        reject(report=dict(audit, auxiliary_witnesses={'w': 'fake'}))
        reject(report=dict(audit, combined_registrations={}))
        reject(summary=dict(checked, relation_witnesses=3))
        reject(summary=dict(checked, inductive_relations=['source_fueledRun']))
        reject(summary=dict(checked, new_definitions=3))
        reject(summary=dict(checked, new_constants=1))

    def test_synthetic_monitor_handoff(self):
        prev = self.before[0]
        lfp = prev.prior_checker()
        old, new, plan, audit, stats, earlier, units, rows, output = self.data
        build = Path('/synthetic/hol-rows-716-716-v3')
        prior = dict(stage3_review_sha256='stage3', loaded_units=earlier, baseline_units=[])
        origins = [(Path(lfp.THROUGH[i+1]), lfp.THROUGH[i+2]) for i in range(0, len(lfp.THROUGH), 3)]
        origins += [(lfp.PRIOR, lfp.RESULT355), (prev.PRIOR, prev.RESULT567), (r.PRIOR, 'result715')]
        argv = [sys.executable, '-B', '-u', r.hol_decoder_retry_exit.DRIVER, '--build', str(build)]
        for row, (path, pin) in zip(driver.ROWS, origins, strict=True):
            argv.extend([f'--through{row}', str(path), pin])
        argv.extend(['--review-sha256', 'revision715', '--last', '716', '--execute'])
        flags = dict(proof_acceptance=False, full_port_complete=False)
        files = {'knot-plan.json': c.encoded(plan)}
        with patch.object(driver, 'REV715', 'revision715'), patch.object(driver, 'RESULT715', 'result715'):
            origin = driver.lineage(origins, 'revision715')
        common = dict(**origin, first=716, last=716, **flags, audit_sha256='audit')
        checked = dict(**stats, **common, registered_units=len(earlier+units), sources=1,
                       audit_reproduced=True, result_sha256='result', plan_sha256=c.digest(files['knot-plan.json']),
                       deferred_orders=list(c.DEFERRED),contiguous_through=602)
        job = dict(label='ocamlrun', command=['run'], outputs={}, runner_sha256=r.PARALLEL_SHA)
        result = dict(**common, stage3_review_sha256='stage3', loaded_units=earlier+units, baseline_units=[],
                      commands=[job], inputs={'sample': 'input'}, status='knot_mathematical_replay_passed_pending_review')
        end = dict(wait_status=0, exit_code=0, signal=None, result_sha256='result')
        def check():
            with patch.object(r, 'REV715', 'revision715'), patch.object(r, 'RESULT715', 'result715'), \
                 patch.object(lfp, 'read', side_effect=[checked, result, audit]), \
                 patch.object(lfp, 'receipts', return_value='log') as receipts, \
                 patch.object(r.hol_decoder_retry_exit, 'verify', return_value=end) as monitor, \
                 patch.object(Path, 'is_symlink', return_value=False), \
                 patch.object(Path, 'read_bytes', return_value=files['knot-plan.json']):
                values = r.verify_evidence(prev, lfp, prior, earlier, build, plan, files, units,
                                           [('ocamlrun', ['run'], set())], {'sample': 'input'})
                receipts.assert_called_once_with(build, result, checked, 1)
                monitor.assert_called_once_with(argv)
                self.assertEqual(values, (checked, result, audit, 'log'))
        check()
        for table, key, value in ((checked,'deferred_orders',[]),(checked,'contiguous_through',715),
                                  (checked, 'knot715_review_sha256', 'old'), (result, 'knot567_result_sha256', 'old'),
                                  (result, 'inputs', {}), (job, 'runner_sha256', 'old'), (end, 'exit_code', 1)):
            oldvalue = table[key]
            table[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                check()
            table[key] = oldvalue

    def test_protocol_and_inherited_relation(self):
        old, new, plan, audit, checked, prior, units, rows, output = self.data
        def log(lines):
            buf = ('\n'.join(lines)+'\n').encode()
            f = Mock()
            f.open.side_effect = lambda mode: io.BytesIO(buf)
            return f
        first = ['CLOUD_REMAINING100_PASS sample', 'NAT_BEGIN', 'NAT_MULTI_PARSE\tU\tfixture',
                 'LFP_BEGIN', 'LFP_COMPLETE', 'CLOUD_STAGE2_STATE_END\tLFP\t3\t2558\t34\t83\t2718',
                 'IRUN_BEGIN', *['\t'.join(row) for row in self.before[-1]],
                 'CLOUD_STAGE2_STATE_END\tIRUN\t3\t2601\t34\t83\t2761']
        last = 'CLOUD_STAGE2_STATE_END\tDECODER\t3\t2603\t34\t83\t2763'
        def check(trace, previous=first):
            def compare(rows, before):
                self.assertEqual(rows, [['NAT_MULTI_PARSE', 'U', 'fixture']])
                self.assertIs(before, self.before[1])
            def inherited(before, middle, events):
                self.assertIs(before, self.before[1])
                self.assertIs(middle, old)
                self.assertEqual(list(events), [row for row in self.before[-1] if row[0] in c.RELATION_FIELDS])
                return LESS
            callback, prior_callback = Mock(side_effect=compare), Mock(side_effect=inherited)
            after = previous+['DECODER_BEGIN']+['\t'.join(x) for x in trace]+[last]
            with patch.object(c, 'final_state', side_effect=[self.before[1], old, new]):
                result = c.raw_review(log(first), log(after), prior, units, audit, plan, callback, prior_callback)
            callback.assert_called_once()
            prior_callback.assert_called_once()
            return result
        self.assertEqual(check(rows), (old, new, deque(output), LESS))
        with self.assertRaisesRegex(ValueError, 'predecessor protocol'):
            check(rows, [s+'x' if s.startswith('IRUN_WITNESS') else s for s in first])
        for key in ('DECODER_LOADING', 'DECODER_COMPLETE', 'DECODER_END', 'HABS_ROW', 'HABS_END', 'DECODER_UNITS'):
            i = next(i for i, row in enumerate(rows) if row[0] == key)
            with self.subTest(key=key), self.assertRaises(ValueError):
                check(rows[:i]+rows[i+1:])
        for bad in (['Exception: failure'], ['Fatal error: x'], ['bad\x00line'],
                    ['CLOUD_STAGE2_STATE_END\tIRUN', 'DECODER_END']):
            with self.assertRaises(ValueError):
                list(c.protocol(log(bad)))


if __name__ == '__main__':
    unittest.main()
