#!/usr/bin/env python3
"""Independent SOURCE-only candidate consistency and archive-JSON review."""
import argparse
import ast
import copy
import hashlib
import json
import os
from pathlib import Path
import tarfile

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT = C / 'evidence/failed-main-prefix1713-independent-launch-review-v1'
G = 1024 ** 3
F = {'proof_acceptance': False, 'full_port_complete': False, 'usable_as_origin': False}
checked = {}

def require(ok, why):
    if not ok:
        raise ValueError(why)

def read_bytes(path):
    path = Path(path)
    require(str(path).startswith(str(C) + '/'), 'repository evidence/source paths only')
    require(path.suffix != '.vo', 'object reads forbidden')
    return path.read_bytes()

def digest(path):
    value = hashlib.sha256(read_bytes(path)).hexdigest()
    checked[str(path)] = value
    return value

def strict_pairs(rows):
    value = {}
    for key, item in rows:
        require(key not in value, 'duplicate JSON key')
        value[key] = item
    return value

def decode(data):
    return json.loads(data, object_pairs_hook=strict_pairs,
                      parse_constant=lambda x: (_ for _ in ()).throw(ValueError('nonfinite JSON')))

def read(path):
    digest(path)
    return decode(read_bytes(path))

def eq(a, b, why):
    require(json.dumps(a, sort_keys=True, separators=(',', ':'), allow_nan=False) ==
            json.dumps(b, sort_keys=True, separators=(',', ':'), allow_nan=False), why)

def ref(path, h=None):
    return {'path': str(path), 'sha256': h if h is not None else digest(path)}

packet_path = C / 'evidence/failed-main-prefix1713-launch-source-v1/source-freeze.json'
require(digest(packet_path) == '4e96602560bbb267e296c5102b16d4103e765747b11d619f87eca9b77a7adc4c', 'packet changed')
packet = read(packet_path)
for name, h in packet['files'].items():
    require(digest(C / name) == h, 'frozen candidate bytes differ')
origin_path = C / 'failed-main-prefix1713-origin-spec-v1.json'
prep_path = C / 'failed-main-prefix1713-preparation-launch-candidate-v1.json'
exec_path = C / 'failed-main-prefix1713-execute-launch-candidate-v1.json'
o, p, e = read(origin_path), read(prep_path), read(exec_path)
design = read(C / 'rocq-failed-main-closed-prefix-design-v1.json')
root_path = C / 'rocq-failed-main-prefix-root-source-review-v2.json'
require(digest(root_path) == '0b1f42d8595623be69692eba56048d94a03b0b3e24af777937f9291e3ad5db40', 'source authority changed')
root_review = read(root_path)
require(root_review['source_review_passed'] is True and root_review['actual_preparation_authorized'] is False, 'authority scope')
old_launch_path = C / 'worker-count-decision-main-root-launch-plan-v1.json'
old_launch = read(old_launch_path)
require(digest(old_launch_path) == 'b7cf2fc2739d5b6ec78c286b06266c6450e61157a1e5690ecda8dcacf82a94ee', 'old launch pin')
preserved = C / 'evidence/worker-count-decision-main-failure-v1'
manifest = read(preserved / 'archive-manifest.json')
inv = read(preserved / 'inventory-before.json')['entries']
require(digest(preserved / 'inventory-before.json') == digest(preserved / 'inventory-after.json') == 'a97c8efe2fef9804496ada3a4e26d5bac1a57094c1f37f9d32e4d12b0966778b', 'inventory anchors')
require(digest(preserved / 'archive-manifest.json') == '9568538503f506ae93d26401756d30fd37c6ef820fbb88d435453cd235748957', 'manifest pin')
archive = Path(manifest['archive']['path'])
require(str(archive).startswith(str(preserved) + '/') and archive.name == 'whole-failed-generation.tar.gz', 'repository archive required')
require(manifest['archive']['sha256'] == 'b8d4cc78325b2f375dfc9fd94f491fdf2559fcae33c61cffc76046e690968e1c', 'archive descriptor')
marker_paths = {n for n in inv if n.startswith('generation/compiled/') and n.endswith('.json')}
want = marker_paths | {'generation/coqdep.json', 'generation/source-plan.json', 'generation/source-pins.json',
                       'generation/request.json', 'generation/identity.json', 'generation/main-partial-extension-result.json'}
rows, member_hashes = {}, {}
with tarfile.open(archive, 'r|gz') as tar:
    for member in tar:
        if member.name not in want:
            continue
        require(member.isfile() and member.name not in rows, 'selected JSON regular and unique')
        require(member.name.endswith('.json'), 'JSON only extraction')
        data = tar.extractfile(member).read()
        h = hashlib.sha256(data).hexdigest()
        require(h == inv[member.name]['sha256'], 'archived JSON digest')
        rows[member.name] = decode(data)
        member_hashes[member.name] = h
require(set(rows) == want and len(rows) == 1719, 'exact selected JSON set')
plan = rows['generation/source-plan.json']
order = rows['generation/coqdep.json']['order']
identity = rows['generation/identity.json']
request = rows['generation/request.json']
failed = rows['generation/main-partial-extension-result.json']
require(len(order) == len(set(order)) == 1722 and set(order) == set(plan['modules']), 'exact full module set')
position = {n: i for i, n in enumerate(order)}
for name, row in plan['modules'].items():
    require(all(d in position and position[d] < position[name] for d in row['imports']), 'actual sorted dependency adjacency')
done = order[:1713]
require({Path(n).stem for n in marker_paths} == set(done), 'markers equal completed actual prefix')
reused = sorted(identity['reused_modules'])
require(len(reused) == len(set(reused)) == 269 and set(reused) <= set(done), 'exact reused count')
kinds = {'compiled': 0, 'reused_partial_certificate': 0}
for name in done:
    row = rows['generation/compiled/' + name + '.json']
    kind = 'reused_partial_certificate' if name in reused else 'compiled'
    require(row['kind'] == kind and row['module'] == name and row['source_sha256'] == plan['modules'][name]['sha256'], 'marker source/kind')
    require(set(plan['modules'][name]['imports']) <= set(done), 'closed subset')
    kinds[kind] += 1
require(kinds == {'compiled': 1444, 'reused_partial_certificate': 269}, 'partition')
frontier = [n for n in done if n not in {d for a in done for d in plan['modules'][a]['imports']}]
require(frontier == ['SourceParallelWorkerStopAvailability'], 'frontier')
closure, stack = set(), list(frontier)
while stack:
    n = stack.pop()
    if n not in closure:
        closure.add(n)
        stack.extend(plan['modules'][n]['imports'])
require(closure == set(done), 'whole closure frontier')
boundary = {'completed': done, 'failed': order[1713], 'suffix': order[1713:], 'reused': reused, 'frontier': frontier}
require(failed['status'] == 'not_passed' and len(failed['commands']) == 1447, 'failed not successful')
eq(failed['commands'][-1], design['failed_generation_anchors']['failed_receipt'], 'terminal failed receipt ref')
old_build = Path(request['build'])
binding_expected = {
    'result': ref(old_build / 'main-partial-extension-result.json', member_hashes['generation/main-partial-extension-result.json']),
    'identity': ref(old_build / 'identity.json', member_hashes['generation/identity.json']),
    'request': ref(old_build / 'request.json', member_hashes['generation/request.json']),
    'launch': ref(old_launch_path),
    'outer': ref(C / 'evidence/worker-count-decision-main-terminal-v1/outer-session-collection.json'),
    'archive_manifest': ref(preserved / 'archive-manifest.json'),
    'inventory_before': ref(preserved / 'inventory-before.json'),
    'inventory_after': ref(preserved / 'inventory-after.json'),
    'archive': ref(archive, manifest['archive']['sha256']),
}
expected_origin = {'schema': 'rocq_failed_main_prefix_origin_v2', 'prefix': request['prefix'], 'bindings': binding_expected, 'boundary': boundary, **F}
source_freeze = read(C / 'evidence/failed-main-prefix-candidate-v2/source-freeze.json')
pins = {**source_freeze['preserved_helpers'], **{n: h for n, h in source_freeze['sources'].items()
        if n in ('rocq_failed_main_prefix_common_v2.py','rocq_failed_main_prefix_v2.py','review_rocq_failed_main_prefix_v2.py')}}
for n, h in pins.items():
    require(digest(C / n) == h, 'producer dependency source pin')
guard_path = C / 'evidence/failed-main-prefix1713-launch-source-v1/guard-program-v1.py'
guard_text = read_bytes(guard_path).decode()
guard_tree = ast.parse(guard_text)
require(not any(isinstance(n, ast.Assert) for n in ast.walk(guard_tree)), 'guard must not rely on optimized assertions')
assignments = {n.targets[0].id: n.value for n in guard_tree.body if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name)}
python = old_launch['python']['resolved_path']
python_sha = old_launch['python']['sha256']
eq(ast.literal_eval(assignments['expected_python']), python, 'historical Python path')
eq(ast.literal_eval(assignments['expected_python_sha']), python_sha, 'historical Python hash')
eq(ast.literal_eval(assignments['allowed']), {str(C/'linux_job.py'): pins['linux_job.py'], str(C/'rocq_failed_main_prefix_v2.py'): pins['rocq_failed_main_prefix_v2.py']}, 'exact guard script whitelist')
require('sys.flags.optimize != 0' in ast.unparse(guard_tree) and 'sys.dont_write_bytecode' in guard_text, 'optimization and bytecode guard')
require(all(s in guard_text for s in ('COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES','PYTHONOPTIMIZE','LD_','DYLD_')), 'override class guards')
require(isinstance(guard_tree.body[-1], ast.Expr) and isinstance(guard_tree.body[-1].value, ast.Call) and ast.unparse(guard_tree.body[-1].value.func) == 'runpy.run_path', 'only final source entry after guards')
common_ast = ast.parse(read_bytes(C/'rocq_failed_main_prefix_common_v2.py').decode())
control_names = next(ast.literal_eval(n.value) for n in common_ast.body if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'CONTROL_NAMES' for t in n.targets))
build = '/workspace/.proof-native/worker-count-decision-prefix1713-v1'
input_pins = {x['path']: x['sha256'] for x in binding_expected.values()}
input_pins.update({str(C / n): h for n,h in pins.items()})
for path in (origin_path, guard_path, root_path, C/'rocq-failed-main-prefix-independent-source-review-v2.json', C/'worker-count-decision-linux-dependencies-v2.json', C/'worker-count-decision-linux-source-pins-v2.json'):
    input_pins[str(path)] = digest(path)
input_pins[python] = python_sha

def validate(origin, prep, execute):
    eq(origin, expected_origin, 'exact origin boundary/bindings')
    eq(prep['source_pins'], pins, 'source pins')
    eq(execute['source_pins'], pins, 'execute source pins')
    for candidate in (origin,prep,execute):
        for name in F:
            require(candidate[name] is False, 'primitive false scope')
    eq(prep['origin_spec'], ref(origin_path), 'origin anchor')
    eq(prep['expected_input_sha256_except_self'], input_pins, 'all input pins')
    inputs = sorted([*input_pins, str(prep_path)])
    outputs = [build + '/' + n for n in control_names]
    eq(prep['runner_input_paths'], inputs, 'literal input set')
    eq(prep['runner_expected_output_paths'], outputs, 'bounded controls')
    require(len(inputs) == 31 and len(outputs) == 8, 'input output counts')
    argv = prep['command_argv']
    eq(argv[:7], [python,'-I','-B','-c',guard_text,str(C/'linux_job.py'),pins['linux_job.py']], 'guarded runner entry')
    parser = argparse.ArgumentParser()
    for name in ('cwd','evidence','lock'):
        parser.add_argument('--' + name, required=True)
    for name in ('timeout','rss-gib','reserve-gib'):
        parser.add_argument('--' + name, type=float, required=True)
    for name in ('input','output'):
        parser.add_argument('--' + name, action='append', default=[])
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args(argv[7:])
    eq(args.input,inputs,'runner inputs');eq(args.output,outputs,'runner outputs')
    eq([args.timeout,args.rss_gib,args.reserve_gib],[1800.0,2.0,7.0],'preparation limits')
    eq(args.lock,'/workspace/.proof-linux/proof.lock','shared lock')
    eq(args.cwd,str(C.parent.parent),'cwd')
    eq(args.evidence,'/workspace/.proof-native/worker-count-decision-prefix1713-prepare-v1-evidence','evidence destination')
    child = [python,'-I','-B','-c',guard_text,str(C/'rocq_failed_main_prefix_v2.py'),pins['rocq_failed_main_prefix_v2.py'],
             'prepare','--origin-spec',str(origin_path),'--origin-spec-sha256',digest(origin_path),'--build',build]
    eq(args.command,['--',*child],'exact child recipe');eq(prep['producer_command_argv'],child,'reported child recipe')
    eq(prep['outer_policy'], {'timeout_seconds':1800.0,'rss_cap_bytes':2*G,'reserve_bytes':7*G,'sampling_seconds':0.1,'minimum_measured_admission_bytes':9*G},'reported exact resource profile')
    require(prep['output_coverage']['outer_runner_does_not_claim_complete_copy_file_set'] is True,'bounded output coverage qualification')
    require(all(prep['output_coverage'][n] is True for n in ('producer_must_verify_full_1713_source_and_object_pairs','producer_must_verify_all_1713_copy_lineages_and_origin_snapshots','producer_must_reconstruct_all_originals_before_and_after')),'full mandatory producer coverage')
    for cand in (prep,execute):
        require(cand['actual_path_absence_or_alias_checks_performed'] is False and cand['actual_preparation'] is False and cand['actual_execution'] is False, 'no fabricated readiness')
        require(cand['new_request_sha256'] is None and cand['new_preflight_sha256'] is None, 'pending actual anchors')
        eq(cand['build'],build,'new build')
    require(execute['command_argv'] is None and execute['launchable'] is False and execute['outer_lock'] is None and execute['outer_shared_runner'] is None, 'not launchable / no nested lock')
    eq(execute['command_argv_template'], child[:7] + ['execute','--build',build,'--request-sha256',{'requires':'actual_verified_request_sha256'},'--preflight-sha256',{'requires':'actual_verified_preflight_sha256'}], 'execute unresolved recipe')
    require(execute['actual_runtime_environment_manifest_sha256'] is None,'runtime anchor not invented')
    eq(execute['exact_roles'],['coqdep_sort','coqdep_adjacency','recursive_kernel'],'mandatory three roles')
    eq(execute['dependency_policy'],{'timeout_seconds':120,'rss_cap_bytes':G,'reserve_bytes':7*G},'dependency policy')
    eq(execute['kernel_policy'],{'timeout_seconds':3600,'rss_cap_bytes':16*G,'reserve_bytes':7*G},'kernel policy')
    eq(execute['whole_recursive_kernel_targets'],frontier,'kernel frontier')
    eq(execute['whole_recursive_kernel_modules'],1713,'kernel count')
    eq(execute['expected_runtime_environment'],{**identity['runtime'],'PATH':request['prefix']+'/bin','LANG':'C','LC_ALL':'C','TZ':'UTC','HOME':build+'/runtime-home','TMPDIR':build+'/runtime-tmp'},'future exact runtime')

validate(o,p,e)
attacks = []
def attack(label, edit):
    oo,pp,ee=copy.deepcopy(o),copy.deepcopy(p),copy.deepcopy(e)
    edit(oo,pp,ee)
    try:
        validate(oo,pp,ee)
    except (ValueError,KeyError,TypeError) as error:
        attacks.append({'case':label,'rejected':True,'reason':str(error)})
    else:
        raise RuntimeError('static candidate mutation accepted: '+label)
attack('changed origin identity anchor',lambda o,p,e:o['bindings']['identity'].__setitem__('sha256','0'*64))
attack('include failed module in completed boundary',lambda o,p,e:o['boundary']['completed'].append(o['boundary']['failed']))
attack('substitute frontier',lambda o,p,e:o['boundary'].__setitem__('frontier',[o['boundary']['failed']]))
attack('omit output control',lambda o,p,e:p['runner_expected_output_paths'].pop())
attack('omit outer input',lambda o,p,e:p['runner_input_paths'].pop())
attack('lower reserve display',lambda o,p,e:p['outer_policy'].__setitem__('reserve_bytes',6*G))
attack('remove isolated Python flag',lambda o,p,e:p['command_argv'].__setitem__(1,'-O'))
attack('change guard inline bytes',lambda o,p,e:p['command_argv'].__setitem__(4,p['command_argv'][4]+'\n'))
attack('fabricate future request anchor',lambda o,p,e:e.__setitem__('new_request_sha256','0'*64))
attack('fabricate future runtime anchor',lambda o,p,e:e.__setitem__('actual_runtime_environment_manifest_sha256','0'*64))
attack('put outer lock around execute',lambda o,p,e:e.__setitem__('outer_lock','/workspace/.proof-linux/proof.lock'))
attack('lower future kernel reserve',lambda o,p,e:e['kernel_policy'].__setitem__('reserve_bytes',6*G))
attack('promote false scope to integer zero',lambda o,p,e:e.__setitem__('usable_as_origin',0))
repair = read(C/'worker-queue-mutex-availability-repair-root-source-review-v1.json')
require(digest(C/'worker-queue-mutex-availability-repair-root-source-review-v1.json') == 'c4856b37ef0dfbc2d36d3423b80ee7a91e3a00014bf7194d21d355c4f6d3f2a3','repair anchor')
eq(repair['source_before']['sha256'],plan['modules'][boundary['failed']]['sha256'],'archived old repair source')
eq(repair['source_after']['sha256'],'a0cd01bf4a4a17b8cb6295ea0b54e0ad6cb5cf764c511c9fc7e44f239466f4da','reviewed current repair')
for name,h in packet['files'].items():
    require(digest(C/name)==h,'candidate changed during independent review')
for name,h in pins.items():
    require(digest(C/name)==h,'frozen helper changed during independent review')
report={'schema':'failed_main_prefix1713_independent_launch_review_v1','status':'source_recipe_clearance_only_root_concrete_approval_and_actual_checks_pending',
        'source_review_passed':True,'blocking_findings':[],'review_script':ref(Path(__file__)),
        'candidate_freeze':ref(packet_path),'candidate_origin':ref(origin_path),'preparation_candidate':ref(prep_path),'execute_candidate':ref(exec_path),
        'independent_archived_json_members':len(rows),'selected_member_sha256':member_hashes,
        'boundary':{'full_plan':1722,'completed':1713,'lineages':kinds,'frontier':frontier,'excluded_suffix':boundary['suffix']},
        'exact_nine_binding_descriptors':binding_expected,'checked_repository_sources_and_metadata_sha256':checked,
        'static_candidate_consistency_cases':{'baseline_passed':True,'mutations':attacks,'mutations_rejected':len(attacks),'guard_or_producer_executed':False},
        'preparation':{'runner_inputs':31,'bounded_control_outputs':8,'rss_cap_bytes':2*G,'timeout_seconds':1800.0,'reserve_bytes':7*G,'full_copy_coverage_requires_frozen_producer_audit':True},
        'execute_nonlaunchable_pending_actual_anchors':True,'original_Q_queue_source_unchanged':'fb07e024922de49bbb5a14d7a76cb87bb44902ebb277e2e37d4b7b05915a53e4',
        'current_repair_from_frozen_review_not_read_live':repair['source_after']['sha256'],
        'qualification':'Archived JSON and source recipe consistency only; no full origin receipt/resource audit, actual object/runtime comparison, destination freshness/admission or proof acceptance.',
        'current_python_or_native_path_read':False,'current_failed_build_or_prefix_scanned':False,'object_members_opened_or_extracted':0,
        'whole_archive_bytes_rehashed':False,'proof_or_provenance_validator_imported':False,'guard_program_executed':False,
        'actual_preparation':False,'actual_execution_authorized':False,'proof_lock_acquired':False,'real_proof_tools_executed':False,**F}
dest=C/'failed-main-prefix1713-independent-launch-review-v1.json'
data=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
for path in (dest,OUT/'review.json'):
    with path.open('xb') as stream:
        stream.write(data);stream.flush();os.fsync(stream.fileno())
    path.chmod(0o444)
print(json.dumps({'report_sha256':hashlib.sha256(data).hexdigest(),'selected_json':len(rows),'static_negative_cases':len(attacks),'source_review_passed':True,**F},sort_keys=True))
