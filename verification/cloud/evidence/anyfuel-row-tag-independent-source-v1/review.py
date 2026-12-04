#!/usr/bin/env python3
"""Independent source-only frozen-contract and conservative-map corroboration."""
from pathlib import Path
from unittest import mock
import fcntl
import hashlib
import importlib.util
import io
import json
import os
import re
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
PINS = {
    'hol-light/source_anyfuel_container_history_row_tag_representative.ml': '8b3b9458837b38a2c08201d2a0e4e596fec527b04896231feb321ae79eb9eda2',
    'verification/cloud/hol-anyfuel-row-tag-source-plan-v2.json': '3998f3018e236af6085d474a65bf5ae45d24643af8f822ddeb6706272d01dada',
    'verification/cloud/evidence/anyfuel-row-tag-source-v2/manifest.json': 'aa9a85acc9c2b678be6f29da72bb6f1e16460985bd8ee5bffd683db27c4f0530',
    'verification/cloud/hol-anyfuel-row-tag-representative-statement-v1.txt': '6d41afb488ed4b57fc90b0e33d333ff86de512a08fcb4fa352cf40ad58f04a13',
    'verification/cloud/hol-anyfuel-row-tag-root-statement-review-v1.json': 'd945d4fa2272a8690e965012b1bd92ea93a2970230566512025b2f6a70676637',
    'verification/cloud/hol-graphrec-tag-return-source-plan-v1.json': '69bc98b5128bc6f75b73c71c7e608ad74d3789f627901fa9724b5ad216053255',
}
checked = {}


def digest(path):
    path = Path(path)
    full = path if path.is_absolute() else ROOT / path
    resolved = full.resolve()
    assert resolved.is_relative_to(ROOT), str(full)
    assert '/.proof-native/' not in str(full)
    value = hashlib.sha256(full.read_bytes()).hexdigest()
    checked[str(full)] = value
    return value


def denied(*args, **kwargs):
    raise AssertionError('native/process/lock action forbidden in source review')


def main():
    for name, value in PINS.items():
        assert digest(name) == value, name
    parent = json.loads((ROOT / 'verification/cloud/hol-graphrec-tag-return-source-plan-v1.json').read_text())
    plan = json.loads((ROOT / 'verification/cloud/hol-anyfuel-row-tag-source-plan-v2.json').read_text())
    manifest = json.loads((ROOT / 'verification/cloud/evidence/anyfuel-row-tag-source-v2/manifest.json').read_text())
    source = (ROOT / 'hol-light/source_anyfuel_container_history_row_tag_representative.ml').read_text()
    statement = (ROOT / 'verification/cloud/hol-anyfuel-row-tag-representative-statement-v1.txt').read_text()
    term = statement.split('`', 1)[1].rsplit('`', 1)[0]
    matched = re.findall(r'let\s+(\w+)\s*=\s*prove\s*\(\s*`([^`]*)`\s*,', source)
    assert matched == [('SOURCE_ANYFUEL_CONTAINER_HISTORY_ROW_TAG_REPRESENTATIVE', term)]
    assert hashlib.sha256(term.encode()).hexdigest() == '3db367e86684ebc8521a31d43513f6890455300291e17a61dcac3bc7a229c1c3'
    assert term.count('(\\i. st_empty S)') == 4
    assert all(token not in term for token in ['source_containerHistoryInstalledState', 'source_lfpPositiveIndexCoverage',
                                              'source_fittedGraphKit', 'source_core ', 'GradedDenoted', 'source_callsSound'])
    assert len(parent['units']) == 2160 and len(plan['units']) == 2171
    assert plan['units'][:2160] == parent['units']
    assert plan['targets'][:-1] == parent['targets']
    assert plan['historical_reference_baseline_units'] == parent['historical_reference_baseline_units']
    assert plan['conservative_topological_order_not_launch_order'][:2160] == parent['conservative_topological_order_not_launch_order']
    for row in plan['units']:
        assert row['source'].startswith('hol-light/')
        assert digest(row['source']) == row['source_sha256'], row['unit']
    baseline = set(parent['historical_reference_baseline_units'])
    old = {row['unit'] for row in parent['units']}
    index = {p.stem[0].upper()+p.stem[1:]:p for p in (ROOT/'hol-light').glob('*.ml')}
    found, active, done = [], set(), set()
    def visit(name):
        if name in baseline or name in old or name in done:
            return
        assert name not in active and name in index, name
        active.add(name)
        text = index[name].read_text()
        opens = re.findall(r'^open (\w+);;', text, re.M)
        qualified = sorted(set(re.findall(r'\b([A-Z][A-Za-z0-9_]*)\.[A-Za-z_]', text)) & set(index))
        dependencies = list(dict.fromkeys(opens + qualified))
        for dependency in dependencies:
            visit(dependency)
        expected = plan['units'][2160+len(found)]
        assert expected['unit'] == name
        assert expected['explicit_source_opens_in_order'] == opens
        assert expected['qualified_project_module_references'] == qualified
        assert expected['conservative_dependencies'] == dependencies
        assert expected['mathematical_source_authored_by_this_extension'] == (name == plan['targets'][-1])
        assert expected['compiled_or_kernel_accepted_by_this_map'] is False
        found.append(name)
        active.remove(name)
        done.add(name)
    visit(plan['targets'][-1])
    assert found == plan['added_source_nodes'] and len(found) == 11
    order = plan['conservative_topological_order_not_launch_order']
    assert len(order) == len(set(order)) == len(plan['units'])
    pos = {name: i for i, name in enumerate(order)}
    for row in plan['units']:
        assert all(dep in baseline or pos[dep] < pos[row['unit']] for dep in row['conservative_dependencies'])
    assert all(plan[field] is False for field in ['full_port_complete', 'proof_acceptance', 'execution_authorization',
                                                 'compiler_executed', 'HOL_executed', 'proof_lock_acquired'])
    assert plan['runtime_budget'] is None and plan['compile_commands'] is None
    opens = re.findall(r'^open (\w+);;', source, re.M)
    body = source.split('`,', 1)[1]
    references = set(re.findall(r'\b(?:SOURCE_[A-Z0-9_]+|GEM_LEGACY)\b', body)) - {matched[0][0]}
    owners = plan['non_core_proof_value_owners']
    assert len(opens) == 18 and len(owners) == len(references) == 19
    assert {row['value'] for row in owners} == references
    owner_table = {row['value']: row for row in owners}
    for row in owners:
        assert row['owner'] in opens
        assert digest(row['path']) == row['sha256']
        assert re.search(r'let\s+' + row['value'] + r'\s*=', (ROOT/row['path']).read_text())
    call_counts = []
    for arguments, name in re.findall(r'MP_TAC\(SPECL\[(.*?)\]\s*(SOURCE_[A-Z0-9_]+)\)', body, re.S):
        args = re.findall(r'`([^`]+)`', arguments)
        owner = (ROOT/owner_table[name]['path']).read_text()
        formal = re.search(r'let\s+'+name+r'\s*=\s*prove\s*\(\s*`!([^.]*)\.', owner).group(1)
        assert ':' not in formal
        formals = formal.split()
        assert len(args) == len(formals), (name, len(args), len(formals))
        call_counts.append({'theorem':name,'formals':formals,'arguments':args})
    assert [len(row['arguments']) for row in call_counts] == [13,17,16,9,18]
    assert digest('verification/cloud/evidence/anyfuel-row-tag-source-v2/prepare.py') == manifest['preparation_script_sha256']
    assert digest(plan['scope']['path']) == plan['scope']['sha256']
    for row in manifest['preserved_files']:
        assert digest(row['path']) == row['sha256']
        assert digest(row['frozen_copy']) == row['copy_sha256'] == row['sha256']
        assert (ROOT/row['path']).read_bytes() == (ROOT/row['frozen_copy']).read_bytes()
    for name,row in plan['root_reviewed_paths_rechecked'].items():
        assert str(Path(name).resolve()) == row['resolved_path']
        assert digest(name) == row['sha256']
    test_path = ROOT / 'verification/cloud/test_anyfuel_row_tag_source_v2.py'
    digest(test_path)
    spec = importlib.util.spec_from_file_location('independent_row_tag_supplied_tests', test_path)
    module = importlib.util.module_from_spec(spec)
    log = io.StringIO()
    with mock.patch.object(subprocess,'Popen',denied), mock.patch.object(os,'system',denied), \
         mock.patch.object(os,'fork',denied), mock.patch.object(fcntl,'flock',denied):
        spec.loader.exec_module(module)
        result = unittest.TextTestRunner(stream=log,verbosity=2).run(unittest.defaultTestLoader.loadTestsFromModule(module))
    assert result.testsRun == 27 and result.wasSuccessful(), log.getvalue()
    for path,expected in dict(checked).items():
        assert digest(path) == expected, 'source changed during review: '+path
    with (HERE/'tests.log').open('x') as stream:
        stream.write(log.getvalue())
    report = {'status':'independent_source_map_and_pure_contract_checks_passed_not_proof_acceptance',
              'reviewer':'/root/hol_audit/anyfuel_premise_review','input_sha256':checked,
              'old_rows_preserved':2160,'new_prerequisite_rows':10,'new_authored_rows':1,
              'total_source_rows':2171,'independently_reconstructed_additions':found,
              'quoted_term_sha256':hashlib.sha256(term.encode()).hexdigest(),
              'explicit_opens':18,'non_core_value_owners':19,'helper_formal_argument_checks':call_counts,
              'pure_tests_run':27,'pure_test_failures':len(result.failures),'pure_test_errors':len(result.errors),
              'test_process_and_flock_calls_blocked':True,'finite_before_after_source_hashes_checked':len(checked),
              'source_recipe_limit':'Explicit-open/qualified-project dependency map only; unresolved unqualified/compiler namespaces and actual interfaces are not reconstructed.',
              'mathematical_source_review':[
                  'Exact approved statement and its four empty-base frames preserved; no kit, supplied grading/callsSound, positive-index bundle or fixed-fuel endpoint premise.',
                  'The exact j,row selects one c,fvs,major through aligned type/rule loops. The getDefault equality rewrites assumptions and goal consistently before downstream metadata selection.',
                  'History-core and class-constant check derive grading; closed-signature identity aligns readAt0. The same accepted pass supplies the motive slot and ordinary environment model.',
                  'Only one former cv,caps pair is existentially extracted. Its Env_find equation is supplied to the explicit class-call-record specialization; stored member existence comes from the same pass/class.',
                  'FormerValues is extracted from that record; the generic representative is instantiated with identical environment, block list, phi, empty base, c, slot, fvs, major, row type, prefix, cv,caps and tagged i,v.',
                  'Final graph-assignment unfolding uses the proven same-row class/default and generated-major SOME equality. It does not use tuple injectivity or a recursive equation.',
              ],
              'blockers_remaining':[
                  'No ML/HOL parsing or tactic/kernel execution was performed; obvious source-level consistency is not proof acceptance.',
                  'Both new local predecessors remain unreplayed. Frozen stored-return still requires its recorded additional compile namespaces.',
                  'Full future source/interface reconstruction and exact export/axiom/state audit remain required; actual-pass witnesses must be preserved at the prospective caller.',
                  'Whole-domain/all-fields/installed-recursive-equation/source-to-x64 correspondences remain open.',
              ],
              'source_review_passed':True,'compiler_executed':False,'HOL_executed':False,
              'proof_lock_acquired':False,'actual_build_or_acceptance_evidence_read':False,
              'proof_acceptance':False,'full_port_complete':False,'execution_authorization':False}
    report['review_script_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    report['tests_log_sha256']=hashlib.sha256((HERE/'tests.log').read_bytes()).hexdigest()
    output = ROOT/'verification/cloud/hol-anyfuel-row-tag-independent-source-review-v1.json'
    with output.open('x') as stream:
        json.dump(report,stream,indent=2);stream.write('\n')
    print(json.dumps({'report':str(output.relative_to(ROOT)),
                      'sha256':hashlib.sha256(output.read_bytes()).hexdigest(),
                      'tests':result.testsRun,'checked_paths':len(checked)}))


if __name__ == '__main__':
    main()
