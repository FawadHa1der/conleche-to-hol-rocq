#!/usr/bin/env python3
"""Pure metadata refusal/statement-preservation tests, not HOL proof tests."""
import copy
import importlib.util
import json
from pathlib import Path
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("graph_map", HERE / "generate-map.py")
mapping = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mapping)


class MapTests(unittest.TestCase):
    def setUp(self):
        self.process_guard = patch("subprocess.Popen", side_effect=AssertionError("No process launches in source review"))
        self.process_guard.start()
        self.addCleanup(self.process_guard.stop)
        self.lock_guard = patch("fcntl.flock", side_effect=AssertionError("No proof locks in source review"))
        self.lock_guard.start()
        self.addCleanup(self.lock_guard.stop)

    def mutated(self, file, mutate):
        original = mapping.read_pin

        def read(name):
            result = original(name)
            if name == file:
                result = copy.deepcopy(result)
                mutate(result)
            return result

        with patch.object(mapping, "read_pin", read):
            with self.assertRaises(AssertionError):
                mapping.generate()

    def test_exact_regeneration_and_nonacceptance(self):
        actual = mapping.generate()
        self.assertEqual(actual, json.loads(mapping.OUT.read_text()))
        self.assertFalse(actual["proof_acceptance"])
        self.assertFalse(actual["full_port_complete"])
        self.assertIsNone(actual["runtime_budget"])
        self.assertEqual(len(actual["additional_historical_units_for_fifth_law_composition"]), 152)
        self.assertEqual(len(actual["reference_baseline_mathematical_units_not_in_current150"]), 191)

    def test_unknown_initializer_fails(self):
        self.mutated("verification/logs/hol-native-semantic-closure-v2.json", lambda d:
            d["descriptors"]["Source_fitted_actual_graph_induction"]["required_initializers"].append("Missing_graph_dependency"))

    def test_cycle_fails(self):
        self.mutated("verification/logs/hol-native-semantic-closure-v2.json", lambda d:
            d["descriptors"]["Source_fitted_actual_graph_induction"]["required_initializers"].append("Source_fitted_actual_graph_induction"))

    def test_changed_source_pin_fails(self):
        self.mutated("verification/logs/hol-native-semantic-dependency-catalog-v1.json", lambda d:
            d["catalog"]["Source_fitted_actual_graph_induction"].update(source_sha256="0" * 64))

    def test_exact_variant_statements_unchanged(self):
        def quote(path, name):
            source = (mapping.ROOT / "hol-light" / path).read_text()
            start = source.index(" (`", source.index("let " + name + " = prove")) + 3
            return source[start:source.index("`,\n", start)]

        self.assertEqual(
            quote("source_fitted_actual_pass_graph_inputs.ml", "SOURCE_ACTUAL_PASS_GRAPH_STATIC_INPUTS"),
            quote("source_fitted_actual_pass_graph_inputs_exact.ml", "SOURCE_ACTUAL_PASS_GRAPH_STATIC_INPUTS_EXACT"))
        self.assertEqual(
            quote("source_fitted_actual_pass_graph_induction_from_inputs.ml", "SOURCE_ACTUAL_PASS_GRAPH_INDUCTION_FROM_INPUTS"),
            quote("source_fitted_actual_pass_graph_induction_from_inputs_exact.ml", "SOURCE_ACTUAL_PASS_GRAPH_INDUCTION_FROM_INPUTS_EXACT"))


if __name__ == "__main__":
    unittest.main()
