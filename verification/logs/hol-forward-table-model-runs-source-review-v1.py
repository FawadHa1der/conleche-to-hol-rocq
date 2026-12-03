#!/usr/bin/env python3
"""Read-only source/contract review; never compiles or initializes HOL."""
import argparse
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
LOGS = ROOT / 'port/verification/logs'
HOL = ROOT / 'port/hol-light'
PACKET = LOGS / 'hol-forward-table-model-runs-source-v1.json'
EXPECTED = '1ad5d87272eea8cab5e70b917348c572c65fbd1ec961a7f7e4c839a71ef55ef1'

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def statements(text):
    return dict(re.findall(r'let\s+([A-Z][A-Z_0-9]+)\s*=\s*prove\s*\(\s*`([^`]+)`', text, re.S))

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', required=True)
    args = parser.parse_args()
    assert sha(PACKET) == EXPECTED
    packet = json.loads(PACKET.read_text())
    for path, digest in packet['input_pins'].items():
        assert sha(ROOT / path) == digest, path
    for path, source in packet['sources'].items():
        actual = (ROOT / path).read_text()
        assert sha(ROOT / path) == source['sha256']
        assert actual == source['text']
        assert statements(actual) == source['statements']
        assert not re.search(r'\bASSUME\s+`', actual)
        assert not re.search(r'\b(new_axiom|mk_thm)\b', actual)
        assert 'hyp th<>[] || frees(concl th)<>[]' in actual
    old = statements((HOL / 'source_projection_table_history.ml').read_text())
    new = statements((HOL / 'source_projection_table_history_models_exact.ml').read_text())
    for old_name, new_name in packet['history_original_statement_mapping'].items():
        assert old[old_name] == new[new_name]
    plan = json.loads((LOGS / 'hol-native-table-model-source-plan-v1.json').read_text())
    available = set(plan['available_initialized_globals'])
    graph = json.loads((LOGS / 'hol-native-semantic-closure-v2.json').read_text())
    for root, entry in packet['six_available_entry_providers'].items():
        seen, order, unmapped = set(), [], []
        def visit(unit):
            if unit in available or unit in seen:
                return
            seen.add(unit)
            if unit not in graph['descriptors']:
                unmapped.append(unit)
                return
            desc = graph['descriptors'][unit]
            edges = set(desc['required_initializers']) | set(desc['relocation_get_compunits'])
            edges |= set(graph['source_open_dependencies'].get(unit, []))
            for dep in sorted(edges):
                visit(dep)
            order.append(unit)
        visit(root)
        assert order == entry['recorded_missing_closure_topological_order']
        assert len(order) == entry['recorded_missing_closure_count']
        assert unmapped == entry['unmapped']
        assert (root in available) == entry['currently_initialized']
        assert sha(HOL / (root.lower() + '.ml')) == entry['current_root_source_sha256']
    text = (HOL / 'source_projection_table_model_runs_exact.ml').read_text()
    opens = re.findall(r'^open (\w+);;', text, re.M)
    assert opens == packet['first_fresh_source_opens']
    assert [u for u in opens if u not in available] == ['Source_projection_table_model']
    local = set(re.findall(r'^let (\w+)\s*=', text, re.M))
    provider_map = {}
    for unit in opens:
        src = (HOL / (unit.lower() + '.ml')).read_text()
        for name in re.findall(r'^let (\w+)\s*=', src, re.M):
            provider_map[name] = unit
    refs = sorted(set(re.findall(r'\bSOURCE_[A-Z_0-9]+\b', text)) - local)
    assert all(ref in provider_map for ref in refs)
    report = {
        'status': 'source_contract_and_recorded_dependency_review_passed_not_HOL_proof',
        'packet_sha256': EXPECTED,
        'new_sources': 2,
        'source_theorem_bodies': 6,
        'original_history_statements_exact': 2,
        'first_source_exact_named_providers': {ref: provider_map[ref] for ref in refs},
        'first_source_missing_original_units': [],
        'first_source_pending_fresh_unit': 'Source_projection_table_model',
        'available_entry_recorded_missing_closure_counts': {
            unit: entry['recorded_missing_closure_count']
            for unit, entry in packet['six_available_entry_providers'].items()},
        'limits': ['No HOL quotation parsing, tactic execution, typechecking, hyp/frees execution or artifact admission.',
                   'Dependency counts overlap and use the preserved original graph; they are not additive.',
                   'No live parent inspection, compiler, FIFO, process mutation or proof execution.'],
    }
    output = Path(args.output)
    assert not output.exists(), 'refuse to overwrite existing review evidence'
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': report['status'], 'output': str(output), 'sha256': sha(output)}))

if __name__ == '__main__':
    main()
