#!/usr/bin/env python3
"""Read-only source/object provenance check. No copying or proof execution.

The only write is a new JSON report at --output. Root may supply a different
output path to reproduce the exact report independently.
"""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

ROOT = Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port')
NATIVE = ROOT.parent / '.proof-native'
MAIN = 'verification/logs/rocq-parallel-post-commit-closure-checkpoint.json'
PRIOR = 'verification/x64/checker-install-pins-checkpoint.json'
RECURSIVE = 'verification/logs/rocq-deferred-progress-closure-checkpoint.json'
MAIN_COMMIT = '7fb70c94'
PRIOR_COMMIT = '8fdb70eed6fa6adc27e51eb85f2712af94919f1c'
PINS = {
    MAIN: 'b718a160f357edcee84e03e0bc3f3c0427d4984d1950b8839693347fb828b8cd',
    PRIOR: 'ac7c5aab328fb31d255bdf4d890ba5d28855af539fb7e1154302c6a7dffa2c16',
    RECURSIVE: '1e849947aca4092236bf2d0e1b4c02a8120bab14049b14eb42c0724ce1202955',
}
ROOTS = ['SourceCheckerSplit', 'SourceValueInstall']
CATEGORIES = ['Axioms:', 'Constants/Inductives relying on type-in-type:',
              'Constants/Inductives relying on unsafe (co)fixpoints:',
              'Inductives whose positivity is assumed:']


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def saved(path, commit):
    blob = subprocess.check_output(['git', 'show', commit + ':' + path], cwd=ROOT)
    assert hashlib.sha256(blob).hexdigest() == sha(ROOT / path), path


def strip_comments(text):
    result, depth, pos = [], 0, 0
    while pos < len(text):
        if text[pos:pos + 2] == '(*':
            depth += 1
            pos += 2
        elif depth and text[pos:pos + 2] == '*)':
            depth -= 1
            pos += 2
        else:
            result.append(text[pos] if depth == 0 else ' ')
            pos += 1
    assert depth == 0
    return ''.join(result)


def imports(path):
    text = strip_comments(path.read_text())
    matches = list(re.finditer(r'\bFrom\s+(\w+)\s+Require\s+(?:Import|Export)\s+([^.]+)\.', text))
    assert len(matches) == len(re.findall(r'\bRequire\b', text)), path
    assert all(m[1] in ['ConLeche', 'Stdlib', 'Corelib'] for m in matches), path
    return [name for m in matches if m[1] == 'ConLeche' for name in m[2].split()]


def log_ok(path, expected):
    assert sha(path) == expected, path
    text = path.read_text()
    assert all(re.search(re.escape(c) + r'\s*<none>', text) for c in CATEGORIES), path
    assert not re.search(r'(^|\n)(?:Error:|Fatal error:)', text), path


def review():
    for path, expected in PINS.items():
        assert sha(ROOT / path) == expected, path
        saved(path, PRIOR_COMMIT if path == PRIOR else MAIN_COMMIT)
    main = json.loads((ROOT / MAIN).read_text())
    prior = json.loads((ROOT / PRIOR).read_text())
    recursive = json.loads((ROOT / RECURSIVE).read_text())
    assert main['module_count'] == 4418 and main['assumption_categories'] == 'all four empty'
    assert recursive['module_count'] == 3070
    assert recursive['status'] == 'Passed full recursive independent kernel audit after compilation of every new module'
    assert recursive['assumption_categories'] == 'all four empty'
    log_ok(ROOT / main['kernel_log'], main['kernel_log_sha256'])
    log_ok(ROOT / recursive['kernel_log'], recursive['kernel_log_sha256'])
    raw_path = ROOT / main['native_raw_receipt']
    assert sha(raw_path) == main['native_raw_receipt_sha256']
    raw = json.loads(raw_path.read_text())
    assert raw['exit_code'] == 0 and raw['checker_exited_and_reaped']
    assert raw['all_four_assumption_categories_empty'] and not raw['resource_stop'] and raw['monitor_error'] is None
    main_build = Path(main['kernel_checked_build'])
    assert main_build == NATIVE / 'build'
    assert raw['command'][raw['command'].index('-R') + 1] == str(main_build)
    prior_pairs = {**prior['dependencies'], **prior['targets']}
    assert len(prior_pairs) == 5377 and not prior['audit_pending']
    prior_build = Path(prior['canonical_object_root'])
    assert prior_build == NATIVE / 'x64-install-pins5377'
    assert prior['audit']['exit_code'] == 0 and prior['audit']['all_four_assumption_categories_empty']
    graph, order, active = {}, [], set()

    def visit(name):
        assert name not in active, ('cyclic import', name)
        if name in graph:
            return
        active.add(name)
        path = ROOT / 'rocq' / (name + '.v')
        graph[name] = imports(path)
        for dependency in graph[name]:
            visit(dependency)
        active.remove(name)
        order.append(name)

    for name in ROOTS:
        visit(name)
    pairs = {name: main['objects'][name] for name in order}
    new, overlap, observations = {}, {}, {}
    for name, pair in pairs.items():
        assert pair == recursive['objects'][name], ('recursive provenance', name)
        assert sha(ROOT / 'rocq' / (name + '.v')) == pair['source_sha256'], name
        for suffix, key in [('.v', 'source_sha256'), ('.vo', 'object_sha256')]:
            assert sha(main_build / (name + suffix)) == pair[key], (name, suffix)
        if name in prior_pairs:
            assert all(pair[key] == prior_pairs[name][key] for key in ['source_sha256', 'object_sha256']), name
            for suffix, key in [('.v', 'source_sha256'), ('.vo', 'object_sha256')]:
                assert sha(prior_build / (name + suffix)) == pair[key], ('prior', name, suffix)
            overlap[name] = pair
        else:
            new[name] = pair
            path = NATIVE / 'x64-ground-loop-work' / (name + '.vo')
            observations[name] = {'exists': path.exists(), 'sha256': sha(path) if path.exists() else None}
    assert (len(pairs), len(new), len(overlap)) == (196, 120, 76)
    return {
        'status': 'Read-only exact import proposal; no copy, compiler, checker, Docker, or accepted metadata mutation',
        'prior_checkpoint': PRIOR, 'prior_checkpoint_sha256': PINS[PRIOR], 'prior_saved_commit': PRIOR_COMMIT,
        'prior_pair_count': 5377, 'provider_checkpoint': MAIN, 'provider_checkpoint_sha256': PINS[MAIN],
        'provider_saved_commit': subprocess.check_output(['git', 'rev-parse', MAIN_COMMIT], cwd=ROOT, text=True).strip(),
        'provider_object_root': str(main_build), 'provider_raw_receipt': main['native_raw_receipt'],
        'provider_raw_receipt_sha256': sha(raw_path), 'provider_kernel_log': main['kernel_log'],
        'provider_kernel_log_sha256': main['kernel_log_sha256'],
        'fully_recursive_provenance': {'checkpoint': RECURSIVE, 'checkpoint_sha256': PINS[RECURSIVE],
            'module_count': 3070, 'kernel_log': recursive['kernel_log'],
            'kernel_log_sha256': recursive['kernel_log_sha256'], 'all_four_assumption_categories_empty': True,
            'all_196_source_object_pairs_exactly_equal': True},
        'root_modules': ROOTS, 'dependency_order': order, 'direct_imports': graph,
        'dependency_closure_count': len(pairs), 'new_imported_modules': new, 'imported_module_count': len(new),
        'existing_prior_overlap': overlap, 'overlap_count': len(overlap),
        'current_work_object_observation': observations,
        'prospective_import_directory': str(NATIVE / 'x64-install-selection-main4418-imports'),
        'prospective_import_directory_exists': (NATIVE / 'x64-install-selection-main4418-imports').exists(),
        'scope': 'The 120 additional source/object pairs are inherited audited dependencies, not prior5377 pairs and not fresh proof targets. All196 closure pairs match both saved4418 and the full recursive main3070 audit. This host-only check creates no import directory and launches no proof. New source-selection statements are not compiled or accepted by this report.',
        'full_port_complete': False,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert not args.output.exists(), args.output
    report = review()
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'report': str(args.output), 'sha256': sha(args.output),
                      'closure': 196, 'new_imports': 120, 'prior_overlaps': 76}))
