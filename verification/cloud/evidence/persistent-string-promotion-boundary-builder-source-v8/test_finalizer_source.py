"""Static source and inert two-literal transformation checks; no finalizer execution."""
import ast
import hashlib
import json
from pathlib import Path
import unittest

H = Path(__file__).absolute().parent
BASE = H.parent / 'persistent-string-promotion-boundary-builder-source-v7/finalize-source.py'
OLD = BASE.read_text()
SOURCE = (H / 'finalize-source.py').read_text()
DRAFT = (H / 'materialize_boundary.draft02.py').read_text()
DERIVATION = json.loads((H / 'finalizer-derivation.json').read_text())


def sources_node(tree):
    return next(n for n in tree.body if isinstance(n, ast.Assign) and len(n.targets) == 1
                and isinstance(n.targets[0], ast.Name) and n.targets[0].id == 'SOURCES')


class FinalizerSourceTests(unittest.TestCase):
    def test_exact_baseline_and_draft_pins(self):
        self.assertEqual(hashlib.sha256(OLD.encode()).hexdigest(),
                         '4615d5ff8877628c2206c2348156c6d5165b0bba9cf052f7a780e3d11864adfa')
        self.assertEqual(hashlib.sha256(DRAFT.encode()).hexdigest(),
                         'd669d66b941f382a4a1c915b7e4c42ea4bbbabec5d51121fa3b25e31db514eae')

    def test_exact_five_literal_derivation(self):
        result = OLD
        self.assertEqual(len(DERIVATION['exact_literal_changes']), 5)
        for before, after in DERIVATION['exact_literal_changes'].items():
            self.assertEqual(result.count(before), 1)
            result = result.replace(before, after)
        self.assertEqual(result, SOURCE)
        self.assertEqual(hashlib.sha256(SOURCE.encode()).hexdigest(),
                         DERIVATION['successor']['sha256'])

    def test_finalizer_parses_and_still_requires_two_sha_arguments(self):
        ast.parse(SOURCE)
        self.assertIn('def finalize(root_sha,peer_sha):', SOURCE)
        self.assertIn("re.fullmatch('[0-9a-f]{64}',h)", SOURCE)
        self.assertIn('assert len(sys.argv)==3', SOURCE)

    def test_exact_v13_root_peer_and_linked_review_contract(self):
        for text in (
            "root['schema']=='persistent_string_promotion_recovery_root_source_review_v13' and root['issuer']=='root'",
            "peer['schema']=='persistent_string_promotion_recovery_independent_source_review_v13'",
            "peer['reviewer']!='root'",
            "root['independent_source_review']=={'path':peer_path,'sha256':peer_sha}",
            "record['source_review_passed']is True and record['blocking_findings']==[]",
            "all(record[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete'))",
        ):
            self.assertIn(text, SOURCE)

    def test_draft_and_all_five_concrete_source_pins_checked(self):
        self.assertIn("record['checked_files'].get(str(DRAFT))==DRAFT_SHA", SOURCE)
        self.assertIn("for key in ('plan','guard','outer','helper','source_migration'):", SOURCE)
        self.assertIn("p,h=sources[key];assert record['checked_files'].get(p)==h;raw(p,h)", SOURCE)
        values = ast.literal_eval(sources_node(ast.parse(DRAFT)).value)
        self.assertEqual([key for key, value in values.items() if value[1] is None],
                         ['source_root', 'source_peer'])

    def test_inert_replacement_changes_only_two_source_hashes(self):
        # Reproduce only the string/AST operation with unmistakably fictional
        # hashes. Never import, execute or call the finalizer or MAT module.
        old = ast.parse(DRAFT)
        node = sources_node(old)
        before = ast.literal_eval(node.value)
        after = dict(before)
        after['source_root'] = (before['source_root'][0], 'a' * 64)
        after['source_peer'] = (before['source_peer'][0], 'b' * 64)
        target = ast.get_source_segment(DRAFT, node)
        self.assertEqual(DRAFT.count(target), 1)
        changed = DRAFT.replace(target, 'SOURCES = ' + repr(after), 1)
        self.assertEqual({key for key in after if after[key] != before[key]},
                         {'source_root', 'source_peer'})
        self.assertEqual(DRAFT.split(target), changed.split('SOURCES = ' + repr(after)))
        new = ast.parse(changed)
        old.body.remove(node)
        new.body.remove(sources_node(new))
        self.assertEqual(ast.dump(old), ast.dump(new))
        def definitions(source):
            return {n.name: ast.get_source_segment(source, n) for n in ast.parse(source).body
                    if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
        self.assertEqual(definitions(DRAFT), definitions(changed))

    def test_finalizer_retains_conservation_assertions(self):
        self.assertIn("{k for k in sources if sources[k]!=old_sources[k]}=={'source_root','source_peer'}", SOURCE)
        self.assertIn("assert ast.dump(old)==ast.dump(new),'only two SOURCES pins may change'", SOURCE)

    def test_outputs_are_exclusive_and_finalization_only(self):
        self.assertIn("p=H/'materialize_boundary.py'", SOURCE)
        self.assertIn("with p.open('x')as f:f.write(result)", SOURCE)
        self.assertIn("with(H/'source-finalization.json').open('x')", SOURCE)
        self.assertIn('promotion_boundary_materializer_v8_two_review_pin_finalization_v1', SOURCE)
        tree = ast.parse(SOURCE)
        calls = [n for n in ast.walk(tree) if isinstance(n, ast.Call)]
        self.assertFalse(any(isinstance(n.func, ast.Name) and n.func.id in ('prepare', 'materialize', 'exec', 'eval')
                             for n in calls))
        for field in ('actual_prepare_performed', 'actual_gate_issued', 'execution_authorization',
                      'compiler_launch_authorized', 'proof_acceptance', 'full_port_complete'):
            self.assertIn(repr(field) + ':False', SOURCE)

    def test_concrete_generation_record_and_result_bind_draft(self):
        conservation = json.loads((H / 'conservation-v2.json').read_text())
        result = json.loads((H / 'build-v3-tool-return.json').read_text())
        self.assertEqual(conservation['candidate'], DERIVATION['draft'])
        self.assertEqual(result['result']['exit_code'], 0)
        self.assertEqual(result['result']['chunk_id'], 'a56a63')
        self.assertEqual(json.loads(result['result']['output'])['candidate'], DERIVATION['draft'])

    def test_no_author_finalization_or_acceptance_claim(self):
        for field in ('actual_finalization_performed', 'actual_prepare_performed', 'actual_gate_issued',
                      'source_review_passed', 'execution_authorization', 'proof_acceptance', 'full_port_complete'):
            self.assertIs(DERIVATION[field], False)


if __name__ == '__main__':
    unittest.main()
