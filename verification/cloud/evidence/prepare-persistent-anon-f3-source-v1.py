#!/usr/bin/env python3
"""New F3 source/import freeze only; no proof tools or live proof artifacts."""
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
DEST = CLOUD / 'evidence/persistent-anon-f3-source-v1'
PLAN = CLOUD / 'persistent-anon-f3-linux-dependencies-v1.json'
PINS = CLOUD / 'persistent-anon-f3-linux-source-pins-v1.json'
PREPARATION = CLOUD / 'persistent-anon-f3-source-preparation-v1.json'
SCOPE = CLOUD / 'PERSISTENT_ANON_F3_SOURCE_SCOPE_V1.md'
NAMES = ['AguaLArenaPersistentAnonExecution', 'AguaLArenaPersistentAnonActual',
         'AguaLArenaNameAnonPromotionBracket', 'AguaLArenaPersistentAnonPoolFrame',
         'AguaLArenaPersistentAnonPromotion']
ANCHORS = {
    'persistent-number-f2-root-source-review-v1.json': '82662b50005cbb2a54f42f6dddf37074368866ddbe14e3c23550d2cd6f7cda2d',
    'recursive-name-promotion-root-design-review-v1.json': 'eb8bfc6d93f6b40ac569368af6dbca663f40dabe7ada56d0b843eeb3c50e5ab7',
    'recursive-name-promotion-design-independent-review-v1.json': '9657e8c16b7cb31de04341ef6ff710125c9f7c3dee0a91b1fed970b06cb966ba',
    'recursive-name-promotion-design-v1.json': '594f22f787115b01eaf5e5a828fea79ba14f0fd9829091c8bb5c694782b3eac2',
    'persistent-number-f2-linux-dependencies-v1.json': '5ecfe7880e927e7d1341b16c06acfe4e5ad46801497dcfa0d8245f97429fb8e4',
    'persistent-number-f2-linux-source-pins-v1.json': '40ee84d16c5b2424a9ec973facac3ebfb45fe5192f1649a47c9653d38078a780',
    'evidence/persistent-number-f2-source-v1/manifest.json': '495b851be581aadf66ed74d55d802c52b4c79744269df9ee47ea4c6f381d2d48',
    'persistent-name-f1-linux-dependencies-v1.json': 'd45ce0ac0ee74967eb5aeed2ce151e1f6c19b567b2b99ccb9df246210470be7e',
    'persistent-string-promotion-linux-dependencies-v1.json': '14148af783dbc1a0e3ba20bba62814054593725bce09fa2fd44030deb24d2fcb',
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
    reviewed = read(CLOUD / 'persistent-number-f2-root-source-review-v1.json')
    assert reviewed['checked_files'] == len(reviewed['checked_inputs']) == 865
    for path, digest in reviewed['checked_inputs'].items():
        assert allowed(path), path
        assert path not in controls or controls[path] == digest
        controls[path] = digest
    controls[str(Path(__file__))] = sha(__file__)
    controls[str(SCOPE)] = sha(SCOPE)
    for path, digest in controls.items():
        assert sha(path) == digest, path
    sys.path.insert(0, str(CLOUD))
    import rocq_dependencies as deps
    sys.path.insert(0, str(ROOT / 'verification'))
    import check_rocq_tokens as scanner
    controls[str(ROOT / 'verification/check_rocq_tokens.py')] = sha(ROOT / 'verification/check_rocq_tokens.py')
    old = read(CLOUD / 'persistent-number-f2-linux-dependencies-v1.json')
    old_pins = read(CLOUD / 'persistent-number-f2-linux-source-pins-v1.json')
    base696 = read(CLOUD / 'persistent-name-f1-linux-dependencies-v1.json')
    base694 = read(CLOUD / 'persistent-string-promotion-linux-dependencies-v1.json')
    assert old_pins == {name: row['sha256'] for name, row in old['modules'].items()}
    plan = deps.plan(old['targets'] + NAMES, extra_roots=[GENERATED])
    assert plan['module_count'] == len(plan['order']) == len(plan['modules']) == 751
    assert plan['order'][:739] == old['order'] and plan['order'][:696] == base696['order'] and plan['order'][:694] == base694['order']
    assert all(plan['modules'][name] == row for name, row in old['modules'].items())
    assert all(plan['modules'][name] == row for name, row in base694['modules'].items())
    assert all(plan['modules'][name] == row for name, row in base696['modules'].items())
    assert plan['targets'] == old['targets'] + NAMES
    added = [name for name in plan['order'] if name not in old['modules']]
    existing_added = [name for name in added if name not in NAMES]
    assert len(added) == 12 and len(existing_added) == 7 and added[-5:] == NAMES
    edges = sum(len(row['imports']) for row in plan['modules'].values())
    assert edges == 7447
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
    for name, expected in zip(NAMES, [3, 5, 4, 4, 1]):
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
    assert sum(row['line_count'] for row in sources.values()) == 562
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
        'schema': 'persistent_anon_f3_source_preparation_v1',
        'status': 'five_new_source_companions_pending_independent_review_and_actual_proof_checks',
        'recorded_utc': datetime.now(timezone.utc).isoformat(), 'scope': ref(SCOPE),
        'preparation_script': ref(Path(__file__)), 'root_authorization': ref(CLOUD / 'persistent-number-f2-root-source-review-v1.json'),
        'sources': sources, 'new_modules': 5, 'new_source_lines': 562, 'new_proof_scripts': 17,
        'plan': ref(PLAN), 'source_pins': ref(PINS), 'source_modules': 751, 'local_import_edges': edges,
        'prior694_and696_and739_rows_order_targets_and_hashes_preserved': True,
        'added_existing_prerequisites': existing_added, 'added_new_modules_in_order': NAMES,
        'full_current_source_graph_checked_by_pure_parser': True, 'actual_coqdep_comparison_performed': False,
        'source_statements_frozen': ref(DEST / 'declaration-statements.json'),
        'before_after_all_source_and_bound_control_bytes_equal': True,
        'inherited_root_review_input_count': 865,
        'original_typed_invariant': 'Original NPromotionWFAt only; no numeric-fit or parent premise for anonymous payload.',
        'off_image': 'Full physical NameStores at nReflag st false. New WF-free actual nullary execution bridge retains exact full graph, no AnonPost existential shortcut.',
        'projection': 'Original consP plus live zero-handle view yields miss count zero, typed capacity and exact fresh index/word zero. Concrete anonymous table projection identifies the actual append with ordinary checked off-image interning.',
        'public_endpoint': 'Actual pi_nanon success derives nested execution and frame, checked persistent interning, exact zero-to-one miss shape, all11 clauses after restoration, full physical names/pool/slices, old string queries, conditional overlays and old meanings/ranks.',
        'saved_flag': 'The identical arbitrary saved word, not merely its Boolean mode, is restored.',
        'forbidden_endpoint_shortcuts_absent': ['No scratch miss', 'No off-image typed WF', 'No assumed interner result or final-store relation',
            'No public frame callback', 'No canonical saved flag guard', 'No new physical/source hash equality',
            'No assumed anonymous empty table or final count', 'No AnonPost existential graph used for exact correspondence'],
        'authorized_scope': 'F3 only; F4-F9 remain pending separate review.',
        'prior694_or696_or739_queue_or_plan_edited': False, 'existing_v_sources_edited': False,
        'live_build_prefix_object_or_actual_job_artifacts_read': False,
        'compiler_coqdep_kernel_hol_or_native_executed': False, 'proof_lock_acquired': False,
        'actual_job_started': False, 'execution_authorization': False, 'ready': False,
        'proof_acceptance': False, 'full_port_complete': False,
    }
    write(PREPARATION, preparation)
    files = [Path(__file__), SCOPE, PLAN, PINS, PREPARATION,
             *sorted(path for path in DEST.rglob('*') if path.is_file())]
    write(DEST / 'manifest.json', {'schema': 'persistent_anon_f3_source_freeze_v1',
        'files': {str(path.relative_to(ROOT)): sha(path) for path in files},
        'source_modules': 751, 'new_proof_scripts': 17, 'proof_tools_executed': False,
        'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False})
    for path in [*files, DEST / 'manifest.json']:
        path.chmod(0o444)
    print(json.dumps({'preparation': ref(PREPARATION), 'manifest': ref(DEST / 'manifest.json'),
        'plan': ref(PLAN), 'pins': ref(PINS), 'sources': {name: row['sha256'] for name, row in sources.items()},
        'source_modules': 751, 'local_import_edges': edges, 'new_source_lines': 562, 'new_proof_scripts': 17,
        'proof_tools_executed': False, 'full_port_complete': False}, indent=2))


if __name__ == '__main__':
    main()
