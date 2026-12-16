"""Source-only checks for the focused row 127 diagnostic and memo specialization."""

import hashlib
from pathlib import Path
import re
import unittest

import hol_core_loop_tactics as loop
import hol_knot_extension as ext
from test_hol_knot_next_types import select


def conjuncts(terms):
    """Split the known conjunctions at their outermost level."""
    terms = ''.join(terms.split())
    start = depth = 0
    parts = []
    for i, char in enumerate(terms):
        if char == '(':
            depth += 1
        if char == ')':
            depth -= 1
        if depth == 0 and terms.startswith('/\\', i):
            parts.append(terms[start:i])
            start = i + 2
        if depth < 0:
            raise ValueError('unbalanced close')
    if depth:
        raise ValueError('unbalanced open')
    return parts + [terms[start:]]


class CoreLoop(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = select(127, 127)
        row, = cls.plan['ordered_sources']
        cls.name = row['unit'].lower() + '.ml'
        files = {cls.name: ext.stage_source(row)}
        ext.wildcards.stage(cls.plan, files)
        cls.source = files[cls.name].decode('ascii')

    def test_restore_loop_f_diagnostic_input(self):
        """Restore the candidate submitted for the seven-proof diagnostic."""
        self.assertEqual(ext.PINS[Path(loop.__file__).resolve()],
                         hashlib.sha256(Path(loop.__file__).read_bytes()).hexdigest())
        self.assertEqual(ext.STAGED_TACTICS[loop.UNIT], loop.TACTICS[loop.UNIT])
        self.assertEqual(len(self.plan['expected_exact_exports']), 8)
        self.assertEqual(len(self.plan['expected_exact_declaration_bindings']), 3)
        self.assertNotIn('print_goal', self.source)
        self.assertNotIn('let mark ', self.source)
        self.assertNotIn('PROJ %s', self.source)
        marker = (r'  let mark label tactic g = Printf.printf "\nPROJ %s\n%!" label; '
                  'print_goal g; tactic g in\n')
        start = self.source.index('let SOURCE_CACHED_CORE_PROJECTION_STEP = prove')
        end = self.source.index('let SOURCE_CACHED_CORE_STEP_SIMULATION = prove', start)
        body = self.source[start:end]
        for anchor, prefix in [
                ('  REPEAT GEN_TAC THEN DISCH_THEN(fun inputs ->', marker),
                ('(ACCEPT_TAC(call SOURCE_CORE_PROJECTION_MISS_FUEL', 'mark "miss" '),
                ('(ACCEPT_TAC(GEN `out:kexpr`', 'mark "hit" '),
                ('(DISJ_CASES_THEN2 (solve SOURCE_CACHED_CORE_RUN_LOCAL)', 'mark "scrutinee" ')]:
            self.assertEqual(body.count(anchor), 1)
            body = body.replace(anchor, prefix + anchor)
        traced = self.source[:start] + body + self.source[end:]
        self.assertEqual(hashlib.sha256(traced.encode()).hexdigest(),
                         '7683dbf6ca3d4cdab2f47748a08c29e9f19b3cb60621de9333a459ac039d5a72')
        quoted = ext.knot.sources.QUOTED
        self.assertEqual(quoted.findall(traced), quoted.findall(self.source))
        for group, proof in [('expected_exact_exports', True), ('expected_exact_declaration_bindings', False)]:
            self.assertEqual([(m[1], m[3]) for m in quoted.finditer(self.source) if m[2].startswith('prove') == proof],
                             [(b['local_name'], b['quotation']) for b in self.plan[group]])

    def test_memo_specialization(self):
        """Check the eighth proof's wrapper inputs. Full replay must still close it."""
        def parse(quotation, binders):
            names, rest = quotation.split('.', 1)
            self.assertEqual(names.strip(), '!' + binders)
            antecedent, conclusion = rest.rsplit('==>', 1)
            return conjuncts(antecedent), conjuncts(conclusion)

        prior = select(70, 89)
        defs = {e['local_name']: ''.join(e['quotation'].split())
                for e in prior['expected_exact_declaration_bindings'] if e['unit'] == 'Source_cached_memo_lanes'}
        self.assertIn('source_cachedUnaryPure(SourceMemoCorec)renvde=source_call_whnfcorercenvde',
                      defs['SOURCE_CACHED_UNARY_PURE'])
        self.assertIn('source_cachedUnaryBody(SourceMemoCorec)moderenvde=source_whnfCoreBodymoderenvcde',
                      defs['SOURCE_CACHED_UNARY_BODY'])
        memo, = [b['quotation'] for b in prior['expected_exact_exports']
                 if b['name'] == 'Source_cached_memo_wrappers.SOURCE_CACHED_MEMO_UNARY_FROM_BODY']
        specialized = (memo
                       .replace('source_cachedUnaryPure lane(source_pureKnot mode fuel)env d e',
                                'source_call_whnfcore(source_pureKnot mode fuel)cheap env d e')
                       .replace('source_cachedUnaryBody lane mode(source_pureKnot mode fuel)env d e',
                                'source_whnfCoreBody mode(source_pureKnot mode fuel)env cheap d e')
                       .replace('source_cachedMemoUnary lane body',
                                'source_cachedMemoUnary(SourceMemoCore cheap)(source_cachedCoreBody mode r fe cheap)')
                       .replace('body d e st=', 'source_cachedCoreBody mode r fe cheap d e st='))
        wrapper, result = parse(specialized, 'lane mode env body d e st value next')
        goals = {e['local_name']: e['quotation'] for e in self.plan['expected_exact_exports']}
        params = 'mode env fe r cheap d e st value next'
        target, final = parse(goals['SOURCE_CACHED_MEMO_CORE'], params)
        before, after = parse(goals['SOURCE_CACHED_CORE_BODY_SIMULATION'], params)
        self.assertEqual(result, final)
        self.assertEqual((len(wrapper), len(target), len(after)), (8, 10, 3))
        self.assertEqual(wrapper[:6] + wrapper[7:], [target[i] for i in (0, 1, 2, 3, 7, 8, 9)])
        self.assertTrue(wrapper[6].startswith('(!answerafter.') and wrapper[6].endswith(')'))
        run, finish = wrapper[6].removeprefix('(!answerafter.')[:-1].split('==>')

        def rename(text):
            return text.replace('value', 'answer').replace('next', 'after')

        self.assertEqual([target[i] for i in (4, 7, 5, 6, 0, 1, 2, 8)] + [run], list(map(rename, before)))
        self.assertEqual([rename(after[0]), rename(after[2])], conjuncts(finish))
        tactic = self.source.split('let SOURCE_CACHED_MEMO_CORE = prove')[1].split(';;')[0]
        self.assertEqual(re.findall(r'`([^`]+)`', tactic)[1:],
                         ['SourceMemoCore cheap', 'mode:source_mode', 'env:kenv', 'source_cachedCoreBody mode r fe cheap',
                          'd:num', 'e:kexpr', 'st:source_cached_state', 'value:kexpr', 'next:source_cached_state'])
        self.assertEqual(re.findall(r'ACCEPT_TAC \(f (\d+)\)', tactic), list('0123789'))
        self.assertIn('end_itlist CONJ [f 4;f 7;f 5;f 6;f 0;f 1;f 2;f 8;run]', tactic)
        self.assertIn('ACCEPT_TAC(CONJ ok (CONJUNCT2 more))', tactic)
