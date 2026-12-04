#!/usr/bin/env python3
"""New F4 source/import freeze only; no proof tools or live proof artifacts."""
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
DEST = CLOUD / 'evidence/name-promotion-memo-f4-source-v1'
PLAN = CLOUD / 'name-promotion-memo-f4-linux-dependencies-v1.json'
PINS = CLOUD / 'name-promotion-memo-f4-linux-source-pins-v1.json'
PREPARATION = CLOUD / 'name-promotion-memo-f4-source-preparation-v1.json'
SCOPE = CLOUD / 'NAME_PROMOTION_MEMO_F4_SOURCE_SCOPE_V1.md'
NAMES = ['AguaLArenaNamePromotionMemoCodec', 'AguaLArenaNamePromotionMemoPhysical',
         'AguaLArenaNamePromotionMemoSound', 'AguaLArenaNamePromotionMemoFrames',
         'AguaLArenaNamePromotionMemoCalls']
ANCHORS = {
    'persistent-anon-f3-root-source-review-v1.json': '02bb10cf710767ef089c0d622aac0d7a3bc7f2b6000dd6c61fda27619d32eb70',
    'recursive-name-promotion-root-design-review-v1.json': 'eb8bfc6d93f6b40ac569368af6dbca663f40dabe7ada56d0b843eeb3c50e5ab7',
    'recursive-name-promotion-design-independent-review-v1.json': '9657e8c16b7cb31de04341ef6ff710125c9f7c3dee0a91b1fed970b06cb966ba',
    'recursive-name-promotion-design-v1.json': '594f22f787115b01eaf5e5a828fea79ba14f0fd9829091c8bb5c694782b3eac2',
    'persistent-anon-f3-linux-dependencies-v1.json': '76ba9613aa13593f2f0d654d20674eb687eb6606547ac2c50fcd64852302fe30',
    'persistent-anon-f3-linux-source-pins-v1.json': 'e5b63986f8fccc781f7a6f24a0bc85d7d647f2759d01c32287822bed8e2aeb3b',
    'evidence/persistent-anon-f3-source-v1/manifest.json': '0b9ac5af1a3c23aea72967f97133e108f5e5092fa94fbd46eb9f19ff987146c2',
    'persistent-number-f2-linux-dependencies-v1.json': '5ecfe7880e927e7d1341b16c06acfe4e5ad46801497dcfa0d8245f97429fb8e4',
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
    reviewed = read(CLOUD / 'persistent-anon-f3-root-source-review-v1.json')
    assert reviewed['checked_inputs'] == len(reviewed['checked_files']) == 898
    for path, digest in reviewed['checked_files'].items():
        assert allowed(path), path
        assert path not in controls or controls[path] == digest
        controls[path] = digest
    controls[str(Path(__file__))] = sha(__file__)
    controls[str(SCOPE)] = sha(SCOPE)
    for name in ('name-promotion-memo-f4-preparation-attempt01.py', 'name-promotion-memo-f4-preparation-attempt01.json'):
        path = CLOUD / 'evidence' / name
        controls[str(path)] = sha(path)
    for path, digest in controls.items():
        assert sha(path) == digest, path
    sys.path.insert(0, str(CLOUD))
    import rocq_dependencies as deps
    sys.path.insert(0, str(ROOT / 'verification'))
    import check_rocq_tokens as scanner
    controls[str(ROOT / 'verification/check_rocq_tokens.py')] = sha(ROOT / 'verification/check_rocq_tokens.py')
    old = read(CLOUD / 'persistent-anon-f3-linux-dependencies-v1.json')
    old_pins = read(CLOUD / 'persistent-anon-f3-linux-source-pins-v1.json')
    base739 = read(CLOUD / 'persistent-number-f2-linux-dependencies-v1.json')
    base696 = read(CLOUD / 'persistent-name-f1-linux-dependencies-v1.json')
    base694 = read(CLOUD / 'persistent-string-promotion-linux-dependencies-v1.json')
    assert old_pins == {name: row['sha256'] for name, row in old['modules'].items()}
    plan = deps.plan(old['targets'] + NAMES, extra_roots=[GENERATED])
    assert plan['module_count'] == len(plan['order']) == len(plan['modules']) == 855
    assert plan['order'][:751] == old['order'] and plan['order'][:739] == base739['order'] and plan['order'][:696] == base696['order'] and plan['order'][:694] == base694['order']
    assert all(plan['modules'][name] == row for name, row in old['modules'].items())
    assert all(plan['modules'][name] == row for name, row in base694['modules'].items())
    assert all(plan['modules'][name] == row for name, row in base696['modules'].items())
    assert all(plan['modules'][name] == row for name, row in base739['modules'].items())
    assert plan['targets'] == old['targets'] + NAMES
    added = [name for name in plan['order'] if name not in old['modules']]
    existing_added = [name for name in added if name not in NAMES]
    assert len(added) == 104 and len(existing_added) == 99
    assert [name for name in added if name in NAMES] == NAMES
    edges = sum(len(row['imports']) for row in plan['modules'].values())
    assert edges == 8369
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
    for name, expected in zip(NAMES, [11, 6, 8, 23, 10]):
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
    assert sum(row['line_count'] for row in sources.values()) == 698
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
        'schema': 'name_promotion_memo_f4_source_preparation_v1',
        'status': 'five_new_source_companions_pending_independent_review_and_actual_proof_checks',
        'recorded_utc': datetime.now(timezone.utc).isoformat(), 'scope': ref(SCOPE),
        'preparation_script': ref(Path(__file__)), 'root_authorization': ref(CLOUD / 'persistent-anon-f3-root-source-review-v1.json'),
        'sources': sources, 'new_modules': 5, 'new_source_lines': 698, 'new_proof_scripts': 58,
        'plan': ref(PLAN), 'source_pins': ref(PINS), 'source_modules': 855, 'local_import_edges': edges,
        'prior694_and696_and739_and751_rows_order_targets_and_hashes_preserved': True,
        'added_existing_prerequisites': existing_added, 'added_new_modules_in_order': NAMES,
        'full_current_source_graph_checked_by_pure_parser': True, 'actual_coqdep_comparison_performed': False,
        'source_statements_frozen': ref(DEST / 'declaration-statements.json'),
        'before_after_all_source_and_bound_control_bytes_equal': True,
        'inherited_root_review_input_count': 898,
        'preserved_preparation_failure': ref(CLOUD / 'evidence/name-promotion-memo-f4-preparation-attempt01.json'),
        'typed_codec': 'Exact bounded 32-bit name handle keys with second word zero; stored value equals encoded typed result. Schema146/control140.',
        'physical_relation': 'Transparent typed MemoRelation and proved bridges to/from full-word FrontSparseRelation, including support, stamps, uniqueness and reachability. No renaming shortcut.',
        'semantic_invariant': 'Independent INITIAL NamePromotionMemoSound: live key/result, persistent result and equal canonical denotations. Empty, sound-entry bind and concrete append/checked transport proved separately.',
        'actual_execution': 'Literal Fn1310/Fn1311. Actual current probe followed by both put branches derives typed bind and exact overwrite or fresh/grow memory equations, then frame/name/pool/slice consequences.',
        'second_probe': 'Uses current second-probe slot and found flag; hit overwrites with bindFront, no first-slot reuse or assumed second miss.',
        'reverse_frames': 'Separate schema146 frames for name constructors, reflag, PoolCopyFrame, cp0W and both alloc0Mem header choices. No walkMemos membership assumption.',
        'empty_boundary': 'Empty semantic invariant unconditional; exact empty physical bridge and explicitly zero-initialized memory corollary. Actual epoch-clear/entry composition remains F9.',
        'forbidden_endpoint_shortcuts_absent': ['No public recursive-result premise', 'No public endpoint/frame callback',
            'No guessed final store or semantic result', 'No second-probe miss assumption', 'No false walkMemos membership',
            'No off-image typed WF', 'No function-extensionality axiom', 'No physical boundedness-to-liveness inference'],
        'authorized_scope': 'F4 only; F5-F9 remain pending separate review.',
        'prior694_or696_or739_or751_queue_or_plan_edited': False, 'existing_v_sources_edited': False,
        'live_build_prefix_object_or_actual_job_artifacts_read': False,
        'compiler_coqdep_kernel_hol_or_native_executed': False, 'proof_lock_acquired': False,
        'actual_job_started': False, 'execution_authorization': False, 'ready': False,
        'proof_acceptance': False, 'full_port_complete': False,
    }
    write(PREPARATION, preparation)
    files = [Path(__file__), SCOPE, PLAN, PINS, PREPARATION,
             *sorted(path for path in DEST.rglob('*') if path.is_file())]
    write(DEST / 'manifest.json', {'schema': 'name_promotion_memo_f4_source_freeze_v1',
        'files': {str(path.relative_to(ROOT)): sha(path) for path in files},
        'source_modules': 855, 'new_proof_scripts': 58, 'proof_tools_executed': False,
        'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False})
    for path in [*files, DEST / 'manifest.json']:
        path.chmod(0o444)
    print(json.dumps({'preparation': ref(PREPARATION), 'manifest': ref(DEST / 'manifest.json'),
        'plan': ref(PLAN), 'pins': ref(PINS), 'sources': {name: row['sha256'] for name, row in sources.items()},
        'source_modules': 855, 'local_import_edges': edges, 'new_source_lines': 698, 'new_proof_scripts': 58,
        'proof_tools_executed': False, 'full_port_complete': False}, indent=2))


if __name__ == '__main__':
    main()
