#!/usr/bin/env python3
"""Freeze the authorized one-line proof normalization and complete v2 plans."""
from pathlib import Path
import copy
import datetime
import difflib
import hashlib
import json
import re
import sys

OUT = Path(__file__).resolve().parent
ROOT = OUT.parents[3]
CLOUD = ROOT / 'verification/cloud'
sys.path.insert(0, str(CLOUD))
import rocq_dependencies as dep
sys.path.insert(0, str(ROOT / 'verification'))
import check_rocq_tokens

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def save(path, obj):
    with path.open('x') as stream:
        json.dump(obj, stream, indent=2, sort_keys=True)
        stream.write('\n')

def freeze(path):
    dest = OUT / ('after-' + path.name)
    with dest.open('xb') as stream:
        stream.write(path.read_bytes())
    return {'path': str(path.relative_to(ROOT)), 'copy': dest.name,
            'sha256': sha(path), 'bytes': path.stat().st_size}

before = json.loads((OUT / 'before-manifest.json').read_text())
for rel, row in before.items():
    if 'copy' in row:
        assert sha(OUT / row['copy']) == row['sha256'], rel
    elif rel == 'archive_review':
        assert sha(ROOT / row['path']) == row['sha256'] == '7a625463bd785b44306a532cf572844afd52be7e9f6a84d5276a765003ab199b'
target = 'SourceSchedulerQueueActorHeldReadPhases'
source = ROOT / 'rocq' / (target + '.v')
old_source = OUT / ('before-' + source.name)
old = old_source.read_text()
new = source.read_text()
old_line = ' - subst observer;rewrite At in Active;contradiction.'
new_line = ' - subst observer;change(Q.actors V q who=Q.Ready(next value))in At;rewrite At in Active;contradiction.'
assert old.count(old_line) == 1 and new == old.replace(old_line, new_line)
assert sha(old_source) == 'a29f248cf38160b0f02708430e76fe36fe33ab62e56818168e4d895eced24f64'
assert sha(source) == '9efdaae1fa7e2f453fce1e6ebd99975db6e19d18d38ec0d8d733f3759f9c134d'
assert old.count('Proof.') == new.count('Proof.') == old.count('Qed.') == new.count('Qed.') == 21
def without_proofs(text):
    return re.sub(r'\bProof\..*?\bQed\.', 'Proof. Qed.', text, flags=re.S)
assert without_proofs(old) == without_proofs(new)
assert dep.imports(old_source) == dep.imports(source)
assert not check_rocq_tokens.forbidden_tokens(new)
assert not re.search(r'\b(?:admit|Admitted|Axiom|Axioms|Parameter|Parameters|Abort)\b', dep.uncomment(new))
staged = ROOT.parent / '.proof-native/worker-held-count-phases-linux-fresh-v1' / source.name
assert sha(staged) == sha(old_source)
frozen = [freeze(source)]
plans = []
for prefix, expected_count in [('worker-held-count-phases', 1715), ('worker-count-decision', 1722)]:
    old_path = CLOUD / (prefix + '-linux-dependencies-v1.json')
    old_pins_path = CLOUD / (prefix + '-linux-source-pins-v1.json')
    assert sha(old_path) == before[str(old_path.relative_to(ROOT))]['sha256']
    assert sha(old_pins_path) == before[str(old_pins_path.relative_to(ROOT))]['sha256']
    old_plan = json.loads(old_path.read_text())
    old_pins = json.loads(old_pins_path.read_text())
    assert old_pins == {name: row['sha256'] for name, row in old_plan['modules'].items()}
    expected = copy.deepcopy(old_plan)
    expected['modules'][target]['sha256'] = sha(source)
    actual = dep.plan(old_plan['targets'])
    assert actual == expected and actual['module_count'] == expected_count
    new_pins = {name: row['sha256'] for name, row in actual['modules'].items()}
    assert {name for name in new_pins if new_pins[name] != old_pins[name]} == {target}
    plan_path = CLOUD / (prefix + '-linux-dependencies-v2.json')
    pins_path = CLOUD / (prefix + '-linux-source-pins-v2.json')
    save(plan_path, actual)
    save(pins_path, new_pins)
    frozen.extend([freeze(plan_path), freeze(pins_path)])
    plans.append({'modules': expected_count,
                  'import_edges': sum(len(row['imports']) for row in actual['modules'].values()),
                  'plan': str(plan_path.relative_to(ROOT)), 'plan_sha256': sha(plan_path),
                  'pins': str(pins_path.relative_to(ROOT)), 'pins_sha256': sha(pins_path),
                  'old_plan_sha256': sha(old_path), 'old_pins_sha256': sha(old_pins_path),
                  'only_changed_row_field': 'modules.SourceSchedulerQueueActorHeldReadPhases.sha256',
                  'targets_order_paths_imports_and_other_rows_identical': True})
historical_path = ROOT / 'verification/logs/rocq-parallel-worker-claim-machine-closure-checkpoint.json'
historical = json.loads(historical_path.read_text())['objects']
assert len(historical) == 4440
for name, row in historical.items():
    assert sha(ROOT / 'rocq' / (name + '.v')) == row['source_sha256'], name
prior_drafts = json.loads((CLOUD / 'worker-count-decision-source-preparation-v1.json').read_text())['source_only_modules']
for name, digest in prior_drafts.items():
    if name != target:
        assert sha(ROOT / 'rocq' / (name + '.v')) == digest, name
diagnosis = CLOUD / 'evidence/worker-held-count-phases-failure-diagnosis-v1.json'
assert sha(diagnosis) == 'c019eedebf3a520deacd98eee9755b4ea8a1710bd642f1d3c37f455566fe7d8f'
with (OUT / 'tactic-only.diff').open('x') as stream:
    stream.write('\n'.join(difflib.unified_diff(old.splitlines(), new.splitlines(),
        fromfile='before/' + source.name, tofile='after/' + source.name, lineterm='')) + '\n')
report = {
    'schema': 1, 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'authorized_exact_tactic_repair_frozen_pending_independent_review_and_compilation',
    'authorization': 'Root explicitly authorized exact 9efdaae1 tactic repair after complete failed-build archive review.',
    'source': str(source.relative_to(ROOT)), 'old_source_sha256': sha(old_source), 'new_source_sha256': sha(source),
    'failed_staged_source_unchanged_sha256': sha(staged), 'changed_theorem_proof': 'returned_protocol',
    'changed_source_line': 181, 'old_line': old_line, 'new_line': new_line,
    'statements_definitions_and_commands_outside_proof_blocks_byte_identical': True,
    'only_one_source_line_changed': True, 'imports_identical': True, 'proof_qed_pairs': 21,
    'complete_plan_variants': plans, 'frozen_after_files': frozen,
    'before_manifest_sha256': sha(OUT / 'before-manifest.json'),
    'diagnosis_sha256': sha(diagnosis), 'exact_diff_sha256': sha(OUT / 'tactic-only.diff'),
    'failed_archive_sha256': '4c1d9c39f2dfac7372e9bdcb9c640e0308ff4107a2270ee20ddb8340f4b7ee38',
    'failed_archive_review_sha256': '7a625463bd785b44306a532cf572844afd52be7e9f6a84d5276a765003ab199b',
    'historical_main_sources_rehashed_unchanged': len(historical), 'other_six_draft_sources_unchanged': True,
    'script_sha256': sha(__file__),
    'limits': ['No compiler or kernel job was run for this repair.',
               'Only the observed rewrite normalization is repaired; remaining proof scripts may reveal additional elaboration failures.',
               'All v1 plans/reviews remain immutable historical evidence pinned to a29f248c; only the two new complete v2 variants use 9efdaae1.',
               '269 successful old compilation markers are not a full-origin kernel acceptance; any partial certificate/reuse requires root-scheduled independent audit.'],
    'compiler_attempted': False, 'coqdep_attempted': False, 'kernel_attempted': False,
    'shared_proof_lock_used': False, 'proof_acceptance': False, 'full_port_complete': False,
}
save(OUT / 'source-preparation.json', report)
print(json.dumps({'source_sha256': sha(source), 'plans': plans, 'report_sha256': sha(OUT / 'source-preparation.json')}))
