#!/usr/bin/env python3
"""New F2 source/import freeze only; no proof tools or live proof artifacts."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
GENERATED = Path('/workspace/.proof-native/linux-generated')
UPSTREAM = Path('/workspace/upstream-con-agua')
DEST = CLOUD / 'evidence/persistent-number-f2-source-v1'
PLAN = CLOUD / 'persistent-number-f2-linux-dependencies-v1.json'
PINS = CLOUD / 'persistent-number-f2-linux-source-pins-v1.json'
PREPARATION = CLOUD / 'persistent-number-f2-source-preparation-v1.json'
SCOPE = CLOUD / 'PERSISTENT_NUMBER_F2_SOURCE_SCOPE_V1.md'
NAMES = ['AguaLArenaPersistentNumberActual', 'AguaLArenaNameNumberPromotionBracket',
         'AguaLArenaPersistentNumberPoolFrame', 'AguaLArenaPersistentNumberPromotion']
ANCHORS = {
    'persistent-name-f1-root-source-review-v1.json': '927b8a734e0d325be16262f393f3e66835dcddc805661a63bbdf9da8e154492d',
    'recursive-name-promotion-root-design-review-v1.json': 'eb8bfc6d93f6b40ac569368af6dbca663f40dabe7ada56d0b843eeb3c50e5ab7',
    'recursive-name-promotion-design-independent-review-v1.json': '9657e8c16b7cb31de04341ef6ff710125c9f7c3dee0a91b1fed970b06cb966ba',
    'recursive-name-promotion-design-v1.json': '594f22f787115b01eaf5e5a828fea79ba14f0fd9829091c8bb5c694782b3eac2',
    'persistent-name-f1-linux-dependencies-v1.json': 'd45ce0ac0ee74967eb5aeed2ce151e1f6c19b567b2b99ccb9df246210470be7e',
    'persistent-name-f1-linux-source-pins-v1.json': 'fe89042d366e1029586cb80dcf203e513a2561fed5509b175c6b35b01f710ddf',
    'evidence/persistent-name-f1-source-v1/manifest.json': 'a3e8a8d98205025833fe1361dd0a5b62119d58d5caca346c2d5e9a2c7b8a4f1f',
    'persistent-string-promotion-linux-dependencies-v1.json': '14148af783dbc1a0e3ba20bba62814054593725bce09fa2fd44030deb24d2fcb',
    'persistent-string-promotion-linux-source-pins-v1.json': 'b9e253015bb7cc778edb6a4f19435ff458835f933da23ce9b14c5a23e1fdd73e',
    'rocq_dependencies.py': 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c',
}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def read(path):
    return json.loads(Path(path).read_bytes())


def write_bytes(path, data):
    with Path(path).open('xb') as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())


def write(path, value):
    write_bytes(path, (json.dumps(value, indent=2, sort_keys=True) + '\n').encode())


def ref(path):
    return {'path': str(path), 'sha256': sha(path)}


def allowed(path):
    path = Path(path)
    return path.is_relative_to(ROOT) or path.is_relative_to(UPSTREAM) or (
        path.is_relative_to(GENERATED) and path.suffix == '.v')


def main():
    for path in (DEST, PLAN, PINS, PREPARATION):
        assert not path.exists() and not path.is_symlink(), str(path)
    controls = {str(CLOUD / name): digest for name, digest in ANCHORS.items()}
    for path, digest in controls.items():
        assert sha(path) == digest, path
    reviewed = read(CLOUD / 'persistent-name-f1-root-source-review-v1.json')
    assert reviewed['checked_files'] == len(reviewed['checked_inputs']) == 801
    for path, digest in reviewed['checked_inputs'].items():
        assert allowed(path), path
        assert path not in controls or controls[path] == digest
        controls[path] = digest
    controls[str(Path(__file__))] = sha(__file__)
    controls[str(SCOPE)] = sha(SCOPE)
    for name in ('persistent-number-f2-preparation-attempt01.py', 'persistent-number-f2-preparation-attempt01.json'):
        path = CLOUD / 'evidence' / name
        controls[str(path)] = sha(path)
    for path, digest in controls.items():
        assert sha(path) == digest, path
    sys.path.insert(0, str(CLOUD))
    import rocq_dependencies as deps
    sys.path.insert(0, str(ROOT / 'verification'))
    import check_rocq_tokens as scanner
    controls[str(ROOT / 'verification/check_rocq_tokens.py')] = sha(ROOT / 'verification/check_rocq_tokens.py')
    old = read(CLOUD / 'persistent-name-f1-linux-dependencies-v1.json')
    old_pins = read(CLOUD / 'persistent-name-f1-linux-source-pins-v1.json')
    base694 = read(CLOUD / 'persistent-string-promotion-linux-dependencies-v1.json')
    assert old_pins == {name: row['sha256'] for name, row in old['modules'].items()}
    plan = deps.plan(old['targets'] + NAMES, extra_roots=[GENERATED])
    assert plan['module_count'] == len(plan['order']) == len(plan['modules']) == 739
    assert plan['order'][:696] == old['order'] and plan['order'][:694] == base694['order']
    assert all(plan['modules'][name] == row for name, row in old['modules'].items())
    assert all(plan['modules'][name] == row for name, row in base694['modules'].items())
    assert plan['targets'] == old['targets'] + NAMES
    added = [name for name in plan['order'] if name not in old['modules']]
    existing_added = [name for name in added if name not in NAMES]
    assert len(added) == 43 and len(existing_added) == 39 and added[-4:] == NAMES
    edges = sum(len(row['imports']) for row in plan['modules'].values())
    assert edges == 7282
    before, seen = {}, set()
    for name in plan['order']:
        row = plan['modules'][name]
        path = (ROOT / row['path']).resolve(strict=True)
        assert allowed(path) and path.suffix == '.v', str(path)
        assert sha(path) == row['sha256'] and deps.imports(path) == row['imports'], name
        assert set(row['imports']) <= seen, name
        seen.add(name)
        before[str(path)] = row['sha256']
    sources = {}
    for name, expected in zip(NAMES, [6, 4, 4, 1]):
        path = ROOT / 'rocq' / (name + '.v')
        text = path.read_text()
        lexical = deps.uncomment(text)
        assert not scanner.forbidden_tokens(text)
        assert lexical.count('Proof.') == lexical.count('Qed.') == expected
        stack = []
        for token in lexical:
            if token in '([{':
                stack.append(token)
            elif token in ')]}':
                assert stack.pop() == '([{'[')]}'.index(token)]
        assert not stack
        statements = re.findall(r'(?m)^((?:Theorem|Lemma)\s+(\w+)\b.*?)(?=\nProof\.)', text, re.S)
        assert len(statements) == expected
        audits = re.findall(r'(?m)^Print Assumptions ([\w.]+)\.$', text)
        assert set(audits) == {name + '.' + theorem for _, theorem in statements}
        sources[name] = {'path': str(path), 'sha256': sha(path), 'line_count': len(text.splitlines()),
            'proof_qed_pairs': expected, 'direct_imports': deps.imports(path), 'print_assumptions_targets': audits,
            'statements': {theorem: {'text': statement, 'sha256': hashlib.sha256(statement.encode()).hexdigest()}
                           for statement, theorem in statements}}
    assert sum(row['line_count'] for row in sources.values()) == 449
    DEST.mkdir(exist_ok=False)
    (DEST / 'sources').mkdir()
    for name in NAMES:
        write_bytes(DEST / 'sources' / (name + '.v'), (ROOT / 'rocq' / (name + '.v')).read_bytes())
    write(PLAN, plan)
    write(PINS, {name: row['sha256'] for name, row in plan['modules'].items()})
    write(DEST / 'closure-source-before.json', before)
    write(DEST / 'bound-controls-before.json', controls)
    write(DEST / 'declaration-statements.json', sources)
    after = {path: sha(path) for path in before}
    after_controls = {path: sha(path) for path in controls}
    assert before == after and controls == after_controls
    write(DEST / 'closure-source-after.json', after)
    write(DEST / 'bound-controls-after.json', after_controls)
    preparation = {
        'schema': 'persistent_number_f2_source_preparation_v1',
        'status': 'four_new_source_companions_pending_independent_review_and_actual_proof_checks',
        'recorded_utc': datetime.now(timezone.utc).isoformat(), 'scope': ref(SCOPE),
        'preparation_script': ref(Path(__file__)), 'root_authorization': ref(CLOUD / 'persistent-name-f1-root-source-review-v1.json'),
        'sources': sources, 'new_modules': 4, 'new_source_lines': 449, 'new_proof_scripts': 15,
        'plan': ref(PLAN), 'source_pins': ref(PINS), 'source_modules': 739, 'local_import_edges': edges,
        'prior694_and696_rows_order_targets_and_hashes_preserved': True,
        'added_existing_prerequisites': existing_added, 'added_new_modules_in_order': NAMES,
        'full_current_source_graph_checked_by_pure_parser': True, 'actual_coqdep_comparison_performed': False,
        'source_statements_frozen': ref(DEST / 'declaration-statements.json'),
        'before_after_all_source_and_bound_control_bytes_equal': True,
        'inherited_root_review_input_count': 801,
        'original_typed_invariant': 'NPromotionWFAt on original st plus explicit NStoreNumbersFit; live persistent typed parent.',
        'off_image': 'Full physical NameStores at nReflag st false and actual number_invoke_actual outcome. No NWFAt or NPromotionWFAt asserted on off image.',
        'projection': 'Original consP plus node fit derives NumberEntriesFit; table-level numeric find/push lemmas and actual physical post capacity construct exact ordinary checked successor.',
        'public_endpoint': 'Successful actual pi_nnum derives nested invocation, checked persistent interning, all11 clauses after exact arbitrary saved flag restoration, complete physical names/pool/slices, existing-query preservation and F1 overlays/old meanings.',
        'explicit_numeric_meaning': 'Full UInt64 num maps to Z.to_nat(U num); no unbounded natural truncation or raw-parent corollary.',
        'forbidden_endpoint_shortcuts_absent': ['No scratch miss', 'No off-image typed WF', 'No assumed interner result or final-store relation',
            'No public frame callback', 'No canonical saved flag guard', 'No new physical/source hash equality'],
        'authorized_scope': 'F2 only; F3 and F4-F9 remain pending separate review.',
        'prior694_or696_queue_or_plan_edited': False, 'existing_v_sources_edited': False,
        'live_build_prefix_object_or_actual_job_artifacts_read': False,
        'compiler_coqdep_kernel_hol_or_native_executed': False, 'proof_lock_acquired': False,
        'actual_job_started': False, 'execution_authorization': False, 'ready': False,
        'proof_acceptance': False, 'full_port_complete': False,
    }
    write(PREPARATION, preparation)
    files = [Path(__file__), SCOPE, PLAN, PINS, PREPARATION,
             *sorted(path for path in DEST.rglob('*') if path.is_file())]
    write(DEST / 'manifest.json', {'schema': 'persistent_number_f2_source_freeze_v1',
        'files': {str(path.relative_to(ROOT)): sha(path) for path in files},
        'source_modules': 739, 'new_proof_scripts': 15, 'proof_tools_executed': False,
        'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False})
    for path in [*files, DEST / 'manifest.json']:
        path.chmod(0o444)
    print(json.dumps({'preparation': ref(PREPARATION), 'manifest': ref(DEST / 'manifest.json'),
        'plan': ref(PLAN), 'pins': ref(PINS), 'sources': {name: row['sha256'] for name, row in sources.items()},
        'source_modules': 739, 'local_import_edges': edges, 'new_source_lines': 449, 'new_proof_scripts': 15,
        'proof_tools_executed': False, 'full_port_complete': False}, indent=2))


if __name__ == '__main__':
    main()
