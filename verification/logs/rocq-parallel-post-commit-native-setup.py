from pathlib import Path
import ast, datetime, hashlib, json, os, re, shutil, subprocess

w = Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight')
r, n = w / 'port', w / '.proof-native'
l = r / 'verification/logs'

def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def fresh(path, value):
    assert not path.exists(), path
    path.write_text(json.dumps(value, indent=2) + '\n')

planpath = l / 'rocq-parallel-post-commit-eight-source-plan-v4.json'
assert sha(planpath) == '150db75a6274d3be2c4c115eed06c92c0ce570a68eef58e2de322159878fb1ca'
plan = json.loads(planpath.read_text())
priorpath = r / plan['prior_checkpoint']
assert sha(priorpath) == plan['prior_checkpoint_sha256']
previous = json.loads(priorpath.read_text())
assert previous['module_count'] == len(previous['objects']) == 4410
assert previous['assumption_categories'] == 'all four empty' and previous['final_recursive_audit_required']
commit = subprocess.check_output(['git', 'log', '-1', '--format=%H', '--', plan['prior_checkpoint']], cwd=r, text=True).strip()
assert subprocess.check_output(['git', 'show', commit + ':' + plan['prior_checkpoint']], cwd=r) == priorpath.read_bytes()
mods = plan['new_modules']
assert len(mods) == len(set(mods)) == 8 and not set(mods).intersection(previous['objects'])
experiment = l / 'rocq-parallel-post-commit-import-granularity-experiment.json'
assert sha(experiment) == '23b97271bcb00eff1888d131c13d5fe9e81ed091f7ccccc6a29839375299d96a'
snapshot = n / 'main4418-successful-firstcheck-pairs'
registration = n / 'main4418-proposed-registration'
assert not snapshot.exists() and not registration.exists()
snapshot.mkdir(); registration.mkdir()
objects, sources = {}, {}
for name, pair in previous['objects'].items():
    sources['rocq/' + name + '.v'] = pair['source_sha256']
    assert sha(r / 'rocq' / (name + '.v')) == pair['source_sha256']
    for suffix, key in [('.v', 'source_sha256'), ('.vo', 'object_sha256')]:
        assert sha(n / 'build' / (name + suffix)) == pair[key], (name, suffix)
known = set(previous['objects'])
dependency_order = {}
for name in mods:
    source = r / 'rocq' / (name + '.v')
    assert sha(source) == plan['sources'][name]['sha256']
    assert source.read_text() == plan['sources'][name]['source']
    deps = [d for m in re.finditer(r'From ConLeche Require (?:Import|Export)\s+([^.]*)\.', source.read_text(), re.S) for d in m.group(1).split()]
    assert deps == plan['sources'][name]['direct_local_imports']
    assert set(deps) <= known, (name, set(deps) - known)
    dependency_order[name] = deps; known.add(name)
    pair = {'source_sha256':sha(source), 'object_sha256':sha(n / 'build' / (name + '.vo'))}
    assert sha(n / 'build' / (name + '.v')) == pair['source_sha256']
    objects[name] = pair; sources['rocq/' + name + '.v'] = pair['source_sha256']
    for suffix, key in [('.v', 'source_sha256'), ('.vo', 'object_sha256')]:
        shutil.copyfile(n / 'build' / (name + suffix), snapshot / (name + suffix))
        assert sha(snapshot / (name + suffix)) == pair[key]
oldorder = list(previous['objects']); order = oldorder + mods
assert len(order) == len(set(order)) == 4418
verify_path = r / 'rocq/verify.sh'; oldverify = verify_path.read_text()
runs = list(re.finditer(r'^coqc -R \. ConLeche (\w+)\.v$', oldverify, re.M))
assert [m.group(1) for m in runs] == oldorder
newverify = oldverify[:runs[0].start()] + '\n'.join('coqc -R . ConLeche ' + name + '.v' for name in order) + oldverify[runs[-1].end():]
a = newverify.index('\ncoqchk -'); z = newverify.index('\necho "Rocq modules independently', a)
newverify = newverify[:a] + '\ncoqchk -silent -o -R . ConLeche ' + chr(92) + '\n  ' + (' ' + chr(92) + '\n  ').join('ConLeche.' + name for name in order) + '\n' + newverify[z:]
(registration / 'verify.sh').write_text(newverify)
(registration / 'verify.sh').chmod(verify_path.stat().st_mode & 0o777)
oldproject = (r / 'rocq/_CoqProject').read_text()
assert oldproject == '-R . ConLeche\n' + '\n'.join(name + '.v' for name in oldorder) + '\n'
(registration / '_CoqProject').write_text('-R . ConLeche\n' + '\n'.join(name + '.v' for name in order) + '\n')
passed = {}
for number, expected in [('04', mods[:3]), ('05', mods[3:])]:
    receiptpath = l / ('rocq-parallel-post-commit-firstcheck-attempt' + number + '.json')
    logpath = receiptpath.with_suffix('.log')
    receipt = json.loads(receiptpath.read_text())
    assert sha(logpath) == receipt['log_sha256']
    assert receipt['passed_modules'] == expected and receipt['helper_exited_and_reaped']
    assert receipt['helper_exit_code'] == (241 if number == '04' else 0)
    sections = dict(re.findall(r'^BUILD (\w+)\n(.*?)(?=^BUILD |\Z)', logpath.read_text(), re.M | re.S))
    for name in expected:
        section = sections[name]
        matches = re.findall(r'^EXIT 0 seconds ([\d.]+) peakKiB (\d+) native_min_free_percentage (\d+)$', section, re.M)
        assert len(matches) == 1 and 'RESOURCE STOP' not in section and 'MONITOR ERROR' not in section
        seconds, peak, free = matches[0]
        assert float(seconds) <= 300 and int(peak) <= 12582912 and int(free) >= 20
        passed[name] = {'attempt':number, 'receipt':str(receiptpath.relative_to(r)), 'receipt_sha256':sha(receiptpath),
                        'log':str(logpath.relative_to(r)), 'log_sha256':sha(logpath), 'seconds':float(seconds),
                        'peak_rss_kib':int(peak), 'minimum_free_percentage':int(free), **objects[name]}
assert set(passed) == set(mods)
evidence = {str(path.relative_to(r)):sha(path) for path in sorted(l.glob('rocq-parallel-post-commit-*')) if path.suffix in ['.json', '.log', '.py']}
evidence['verification/compile_rocq_native_increment_strict.py'] = sha(r / 'verification/compile_rocq_native_increment_strict.py')
assert all(json.loads((r / entry['receipt']).read_text())['builder_sha256'] == evidence['verification/compile_rocq_native_increment_strict.py'] for entry in passed.values())
for path, value in previous.get('transcription_files', {}).items(): assert sha(r / path) == value
provenance_path = l / 'rocq-native-toolchain-checkpoint.json'
provenance = json.loads(provenance_path.read_text())
assert len(provenance['native_artifact_sha256']) == 3705
for path, value in provenance['native_artifact_sha256'].items(): assert sha(path) == value
prefix = '/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/coq/'
assert len(previous['installed_library_inventory']) == 703
for path, value in previous['installed_library_inventory'].items():
    assert path.startswith(prefix) and sha(n / 'linux-coqlib' / path[len(prefix):]) == value
nativeprefix = n / 'opam/conleche-native'
environment = {'PATH':str(nativeprefix / 'bin') + os.pathsep + os.environ['PATH'], 'OCAMLPATH':str(nativeprefix / 'lib'),
               'ROCQRUNTIMELIB':str(nativeprefix / 'lib/rocq-runtime'), 'CAML_LD_LIBRARY_PATH':str(nativeprefix / 'lib/stublibs'), 'OCAMLRUNPARAM':'o=20'}
command = [str(nativeprefix / 'bin/coqchk'), '-silent', '-o', '-coqlib', str(n / 'linux-coqlib'), '-R', str(n / 'build'), 'ConLeche',
           'Stdlib.Arith.PeanoNat', 'Corelib.ssr.ssrunder'] + [x for name in mods for x in ['-norec', 'ConLeche.' + name]]
registration_original = {str(path.relative_to(r)):sha(path) for path in [verify_path, r / 'rocq/_CoqProject']}
registration_proposed = {'rocq/verify.sh':sha(registration / 'verify.sh'), 'rocq/_CoqProject':sha(registration / '_CoqProject')}
scope = plan['scope'] + ' Exact4410 audited dependencies plus8 new targets; target-only reuse is not a final recursive audit. The successful source/object split is first3 from attempt04 and last5 from attempt05; original stopped attempts remain intact.'
payloads = {'new':mods, 'order':order, 'frozen':{**sources, **registration_proposed}, 'native-new-objects':objects,
            'prior-verified':{'checkpoint':plan['prior_checkpoint'], 'checkpoint_sha256':sha(priorpath), 'count':4410, 'saved_commit':commit,
                              'build':previous['retained_build']}, 'firstcheck-evidence':passed,
            'extra':evidence, 'registration-original':registration_original, 'registration-proposed':registration_proposed}
for key, value in payloads.items(): fresh(n / ('main4418-' + key + '.json'), value)
proposal = {'status':'metadata_only_frozen_successful_firstcheck_objects_independent_kernel_pending', 'full_port_complete':False,
            'module_count':4418, 'prior_module_count':4410, 'new_module_count':8, 'new_modules':mods,
            'prior_checkpoint':plan['prior_checkpoint'], 'prior_checkpoint_sha256':sha(priorpath), 'prior_saved_commit':commit,
            'source_plan':str(planpath.relative_to(r)), 'source_plan_sha256':sha(planpath),
            'source_import_experiment':str(experiment.relative_to(r)), 'source_import_experiment_sha256':sha(experiment),
            'successful_source_object_snapshot':str(snapshot), 'new_objects':objects,
            'source_files':sources, 'new_dependency_order':dependency_order,
            'proposed_registration_directory':str(registration), 'original_registration_files':registration_original,
            'proposed_registration_files':registration_proposed, 'firstcheck_successes':passed,
            'compilation_evidence_kind':'Three individually passed modules in stopped attempt04 plus five in successful attempt05; no new controlled compilation performed.',
            'firstcheck_seconds_sum':round(sum(x['seconds'] for x in passed.values()), 2),
            'firstcheck_maximum_peak_rss_kib':max(x['peak_rss_kib'] for x in passed.values()),
            'evidence_files':evidence, 'native_provenance':str(provenance_path.relative_to(r)), 'native_provenance_sha256':sha(provenance_path),
            'native_checker':{'path':command[0], 'sha256':sha(command[0])}, 'native_environment':environment, 'command':command,
            'guards':{'seconds':600, 'rss_kib':12582912, 'host_memory_free_percentage_floor':20, 'sampling_seconds':0.5},
            'kernel_log':'verification/logs/rocq-parallel-post-commit-closure-target-kernel.log',
            'audit_receipt':str(n / 'main4418-native-kernel-receipt.json'),
            'expected_checkpoint':'verification/logs/rocq-parallel-post-commit-closure-checkpoint.json',
            'fully_recursive_audited_module_count':previous['fully_recursive_audited_module_count'], 'final_recursive_audit_required':True,
            'scope':scope, 'setup_metadata':{str(n / ('main4418-' + key + '.json')):sha(n / ('main4418-' + key + '.json')) for key in payloads},
            'predecessor_helpers':{str(Path('/tmp') / ('conleche-main4410-' + key + '.py')):sha(Path('/tmp') / ('conleche-main4410-' + key + '.py')) for key in ['setup', 'native-kernel', 'export-native', 'record']},
            'no_compiler_checker_or_docker_export_launched':True}
fresh(n / 'main4418-native-audit-proposal-base.json', proposal)
print('Prepared metadata only:4410 exact prior pairs+8 preserved successful pairs/4420 proposed inputs/703 libraries/3705 native artifacts; no compiler, checker or Docker export.')
