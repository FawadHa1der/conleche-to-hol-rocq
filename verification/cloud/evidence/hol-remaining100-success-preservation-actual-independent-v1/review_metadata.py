"""Finite archive72360 metadata review. No archive decoder or operational import."""
from pathlib import Path
import ast
import base64
import datetime
import hashlib
import json
import math
import os
import re
import shlex
import stat
import traceback

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
E = C / 'evidence'
HERE = E / 'hol-remaining100-success-preservation-actual-independent-v1'
ROOT_OBS = E / 'hol-remaining100-success-preservation-root-launch-v1/root-evidence-observation.json'
ROOT_COLLECTION = ROOT_OBS.parent / 'metadata-review-tool-collection-v1.json'
ROOT_SOURCE = C / 'hol-remaining100-success-preservation-root-source-review-v2.json'
PRIOR = E / 'hol-remaining100-completed-audit-root-finalization-v1/fresh-post-peer-absence.json'
BOOT = {str(ROOT_OBS): 'd17be4d59ae88488fadf51bd6865ce332081f605a54c3785e600f81f6865de19',
        str(ROOT_COLLECTION): '3713e7c5164f302d26e3a2f58a6fe707a43651e69485c805e3c83cb0961a7866',
        str(ROOT_SOURCE): '11dac5c15fbbc6e39c19baee6bde749ab8d2370524722cc624c12df8e215e768',
        str(PRIOR): 'fba615ff66ced4d80b9cae5e64be13078458e25beea8db709cb05ac146e3cb36'}
OUT = E / 'hol-remaining100-success-preservation-outer-v1'
DEST = E / 'hol-remaining100-success-preserved-v1'
JOB = Path('/workspace/.proof-native/hol-remaining100-success-preservation-jobs-v1/20261210T183825-f20deeea39714eb5b272bd0fe4151d71')
ARCHIVE = DEST / 'whole-successful-producer-and-auditor.tar.gz'
SOURCE = E / 'hol-remaining100-success-preservation-source-v1'
OUTER_SOURCE = E / 'hol-remaining100-success-preservation-outer-source-v2'
REPORT = C / 'hol-remaining100-success-preservation-actual-independent-review-v1.json'
FLAGS = {'compiler_launch_authorized': False, 'proof_acceptance': False, 'full_port_complete': False}
allowed, cache, identities, hashes, checks = dict(BOOT), {}, {}, {}, []


def need(value, message):
    if not value:
        raise ValueError(message)
    checks.append(message)


def exact(a, b):
    return json.dumps(a, sort_keys=True, separators=(',', ':'), allow_nan=False) == json.dumps(b, sort_keys=True, separators=(',', ':'), allow_nan=False)


def strict(raw):
    def pairs(items):
        out = {}
        for key, value in items:
            if key in out:
                raise ValueError('duplicate JSON field')
            out[key] = value
        return out
    def constant(value):
        raise ValueError('nonfinite JSON constant: ' + value)
    def floating(value):
        result = float(value)
        if not math.isfinite(result):
            raise ValueError('nonfinite JSON float')
        return result
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=constant, parse_float=floating)


def identity(value):
    return {key: getattr(value, 'st_' + key) for key in ('mode', 'dev', 'ino', 'nlink', 'size', 'mtime_ns', 'ctime_ns')}


def read(path, again=False):
    path = Path(path);name = str(path)
    need(name in allowed and path.is_absolute() and '..' not in path.parts, 'finite allowed path: ' + name)
    for parent in reversed(path.parents):
        value = parent.lstat()
        need(stat.S_ISDIR(value.st_mode) and not stat.S_ISLNK(value.st_mode), 'real ancestor: ' + str(parent))
    before = identity(path.lstat())
    need(stat.S_ISREG(before['mode']) and before['nlink'] == 1, 'single-link regular file: ' + name)
    archive = path == ARCHIVE
    need(before['size'] == 150222118 if archive else before['size'] <= 8 * 2**20, 'finite byte cap: ' + name)
    digest = hashlib.sha256();chunks = []
    with path.open('rb') as stream:
        need(identity(os.fstat(stream.fileno())) == before, 'open identity: ' + name)
        while block := stream.read(1024 * 1024):
            digest.update(block)
            if not archive:
                chunks.append(block)
        need(identity(os.fstat(stream.fileno())) == before, 'unchanged opened file: ' + name)
    need(identity(path.lstat()) == before and digest.hexdigest() == allowed[name], 'unchanged path and exact hash: ' + name)
    if again:
        need(identities[name] == before, 'second-pass file identity: ' + name)
    else:
        identities[name] = before;hashes[name] = digest.hexdigest()
        if not archive:
            cache[name] = b''.join(chunks)
    return None if archive else b''.join(chunks)


def doc(path):
    return strict(cache[str(path)])


def utc(text):
    value = datetime.datetime.fromisoformat(text.replace('Z', '+00:00'))
    need(value.utcoffset() == datetime.timedelta(0), 'UTC timestamp')
    return value


def positive(value):
    return type(value) is int and value > 0


def proc(raw, expected):
    need(type(raw) is str and raw.endswith('\n') and ') ' in raw, 'recorded raw stat text')
    prefix, separator, tail = raw.rstrip('\n').rpartition(') ')
    need(separator and prefix.split(' ', 1)[0].isdigit(), 'recorded raw stat pid prefix')
    fields = tail.split(' ')
    need(len(fields) >= 22 and all(fields), 'recorded raw stat complete fields')
    row = {'pid': int(prefix.split(' ', 1)[0]), 'state': fields[0], 'ppid': int(fields[1]),
           'pgrp': int(fields[2]), 'session': int(fields[3]), 'start_ticks': int(fields[19])}
    need(positive(row['pid']) and positive(row['pgrp']) and positive(row['start_ticks']) and row['ppid'] >= 0, 'recorded positive identity')
    for key in ('pid', 'state', 'pgrp', 'start_ticks', 'ppid', 'session'):
        if key in expected:
            need(exact(row[key], expected[key]), 'raw/stat identity field: ' + key)
    return row


def absence(value):
    leaders = value['leaders'];controls = value['all_known_launcher_pids']
    need(type(leaders) is list and len(leaders) == 234, '234 retained leaders')
    need(all(positive(row['pid']) and positive(row['pgrp']) and positive(row['start_ticks']) for row in leaders), 'typed retained leader identities')
    need(len({(row['pid'], row['start_ticks']) for row in leaders}) == 234 and len({row['pgrp'] for row in leaders}) == 234, 'unique retained leaders and groups')
    need(exact(value['groups'], sorted(row['pgrp'] for row in leaders)), 'exact sorted234 groups')
    need(type(controls) is list and len(controls) == len(set(controls)) == 16 and all(positive(x) for x in controls), '16 distinct retained controls')
    need(all(value[key] == [] for key in ('members', 'errors', 'disappeared')), 'complete empty reported absence')
    rows = [proc(row['raw_stat'], row) for row in value['observations']]
    need(rows and len({row['pid'] for row in rows}) == len(rows), 'unique nonempty raw observations')
    need(all(row['pgrp'] not in value['groups'] and row['pid'] not in controls for row in rows), 'raw observations free of retained groups and controls')
    need(utc(value['started_utc']) <= utc(value['finished_utc']), 'recorded absence chronology')
    need(value['proof_acceptance'] is False and value['full_port_complete'] is False, 'absence is not proof acceptance')
    return rows


def control_chain(outcome, receipt):
    leader = receipt['leader'];launcher = outcome['launcher_identity'];runner = outcome['runner_identity']
    proc(launcher['raw_stat'], launcher);proc(runner['raw_stat'], runner)
    need(all(positive(value) for value in outcome['control_pids']) and len(set(outcome['control_pids'])) == 2, 'two positive distinct controls')
    need(exact(outcome['control_pids'], [launcher['pid'], runner['pid']]), 'complete launcher/runner controls')
    need(outcome['launcher_pid'] == launcher['pid'] and outcome['runner_pid'] == runner['pid'], 'named control identity agreement')
    need(positive(leader['pid']) and leader['pid'] == leader['pgrp'] and positive(leader['ppid']), 'positive actual leader and receipt parent')
    need(leader['ppid'] == runner['pid'] and runner['ppid'] == launcher['pid'], 'actual leader-parent-launcher chain')
    need(leader['ppid'] in outcome['control_pids'], 'actual receipt parent explicitly controlled')


def descriptor(path):
    return {'path': str(path), 'sha256': hashes[str(path)]}


def save(path, value):
    raw = (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()
    with Path(path).open('xb') as stream:
        stream.write(raw)
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}


def main():
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    read(ROOT_OBS);read(ROOT_COLLECTION);read(ROOT_SOURCE)
    root = doc(ROOT_OBS);source = doc(ROOT_SOURCE)
    need(len(root['checked_files']) == 25 and len(source['checked_files']) == 71, 'explicit25 actual and71 source/control authorization')
    for mapping in (root['checked_files'], source['checked_files']):
        for path, digest in mapping.items():
            need(path not in allowed or allowed[path] == digest, 'consistent finite pin union')
            allowed[path] = digest
    for path in allowed:
        if path not in hashes:
            read(path)
    need(source['source_review_passed'] is True and source['blocking_findings'] == [], 'clear exact source review')
    need(source['execution_authorization'] is False and source['proof_acceptance'] is False and source['full_port_complete'] is False, 'source review scope')
    for path, expected in root['input_identities'].items():
        need(identities[path] == expected, 'root observation stable file identity')
    for path, expected in root['directory_membership'].items():
        need(path in (str(OUT), str(DEST), str(JOB)), 'only three finite directory enumerations')
        need(sorted(child.name for child in Path(path).iterdir()) == expected, 'exact finite directory membership')
    mcollection = doc(ROOT_COLLECTION)
    need(mcollection['tool'] == 'exec_command' and type(mcollection['tool_result']['exit_code']) is int and mcollection['tool_result']['exit_code'] == 0, 'root metadata review terminal')
    need(strict(mcollection['tool_result']['output'])['sha256'] == BOOT[str(ROOT_OBS)], 'root metadata terminal anchors observation')
    recipe = doc(SOURCE / 'launch-recipe.json')
    disposition = doc(C / 'hol-remaining100-success-preservation-outer-root-disposition-v2.json')
    peer_ref = disposition['independent_source_review'];peer = doc(peer_ref['path'])
    need(hashes[peer_ref['path']] == peer_ref['sha256'] and peer['source_review_passed'] is True and peer['blocking_findings'] == [], 'exact clear independent source peer')
    need(disposition['issuer'] == 'root' and disposition['source_review_passed'] is True and disposition['blocking_findings'] == [], 'root concrete source admission')
    need(all(disposition[key] is True for key in ('one_shot','serial_slot_assigned','no_intervening_actual_jobs_since_pinned_absence')), 'root one-shot history assertions')
    need(disposition['proof_acceptance'] is False and disposition['full_port_complete'] is False, 'root activation no mathematical acceptance')
    need(all(disposition['checked_files'].get(path) == digest for path, digest in source['checked_files'].items()), 'complete source pins in disposition')
    need(disposition['checked_files'][str(PRIOR)] == BOOT[str(PRIOR)], 'exact prior absence disposition anchor')
    prior = doc(PRIOR);fresh = doc(OUT / 'fresh-absence.json')
    need(prior['schema'] == 'hol_remaining100_completed_audit_root_absence_v3' and fresh['schema'] == 'hol_remaining100_success_preservation_fresh_absence_v1', 'prior/fresh absence schemas')
    prior_rows = absence(prior);fresh_rows = absence(fresh)
    for key in ('leaders','groups','all_known_launcher_pids'):
        need(exact(prior[key], fresh[key]), 'fresh absence exact prior union: ' + key)
    start = doc(OUT / 'launch-start.json');runner_start = doc(OUT / 'runner-start.json');outcome = doc(OUT / 'outer-outcome.json')
    receipt = doc(JOB / 'receipt.json');request = doc(JOB / 'request.json')
    need(exact(start['command_argv'], recipe['runner_command_argv']), 'actual runner argv equals frozen recipe')
    for key in ('source','recipe','root_disposition','launcher_identity','launcher_pid','started_utc'):
        need(exact(start[key], outcome[key]), 'start/outcome linkage: ' + key)
    need(exact(runner_start['runner_identity'], outcome['runner_identity']) and runner_start['runner_pid'] == outcome['runner_pid'] and runner_start['launcher_pid'] == outcome['launcher_pid'], 'runner start/outcome linkage')
    for ref in (outcome['source'], outcome['recipe'], outcome['root_disposition']):
        need(ref['path'] in hashes and hashes[ref['path']] == ref['sha256'], 'actual source/recipe/disposition descriptor')
    control_chain(outcome, receipt)
    need(receipt['leader']['pid'] == 46300 and outcome['control_pids'] == [46296,46299], 'observed concrete identity census')
    need(not set(outcome['control_pids']) & set(prior['all_known_launcher_pids']) and receipt['leader']['pgrp'] not in prior['groups'], 'new job identities distinct from prior union')
    collection = doc(ROOT_OBS.parent / 'tool-terminal-collection.json')
    actual_request = doc(E / 'hol-remaining100-success-preservation-actual-tool-request-v1.json')
    template = doc(OUTER_SOURCE / 'outer-command-template.json')
    argv = list(template['argv']);need(argv[-1] is None, 'only outer disposition template hole');argv[-1] = outcome['root_disposition']['sha256']
    need(shlex.split(actual_request['cmd']) == argv and actual_request['workdir'] == str(ROOT), 'exact literal actual outer tool command')
    need(collection['start']['tool'] == 'exec_command' and exact(collection['start']['arguments'], actual_request), 'complete actual tool start request')
    first = collection['start']['tool_result']
    need(first.get('session_id') == 72360 and first.get('exit_code') is None and first['output'] == '', 'actual started session without invented terminal')
    polls = collection['collections'];need(type(polls) is list and len(polls) == 1, 'complete one-poll terminal collection')
    poll = polls[0]
    need(poll['tool'] == collection['tool'] == 'write_stdin' and poll['arguments']['session_id'] == collection['session_id'] == 72360 and poll['arguments']['chars'] == '', 'exact poll session and read-only input')
    need(exact(poll['arguments'], collection['arguments']) and exact(poll['tool_result'], collection['tool_result']), 'terminal summary is exact returned poll')
    terminal = collection['tool_result']
    need(type(terminal['exit_code']) is int and terminal['exit_code'] == 0 and 'session_id' not in terminal, 'actual collected exit-zero terminal')
    need(terminal['output'].encode() == cache[str(OUT / 'outer-outcome.json')], 'complete raw tool stdout equals persisted outcome bytes')
    need(collection['direct_tool_terminal_collected'] is True and outcome['direct_tool_terminal_collected'] is False, 'terminal collection external to process')
    raw = cache[str(OUT / 'runner-combined-output.bin')];envelope = outcome['runner_combined_output']
    need(base64.b64decode(envelope['data'], validate=True) == raw and envelope['byte_count'] == len(raw) and envelope['sha256'] == hashes[str(OUT / 'runner-combined-output.bin')], 'lossless raw runner transcript envelope')
    runner_report = strict(raw)
    need(set(runner_report) == {'attempt','status','failure'} and runner_report['attempt'] == str(JOB) and runner_report['status'] == receipt['status'] and runner_report['failure'] is None, 'actual runner transcript binds sole receipt')
    need(outcome['receipt_refs'] == [descriptor(JOB / 'receipt.json')] and outcome['all_command_receipts_listed'] is True, 'one complete actual receipt reference')
    need(all(type(outcome[key]) is int and outcome[key] == 0 for key in ('runner_exit_code','outer_exit_code')) and outcome['error'] is None and outcome['unrecorded_child_group_identity'] is False, 'successful outcome without omitted child identity')
    need(receipt['status'] == 'command_passed_not_proof_accepted' and type(receipt['exit_code']) is int and receipt['exit_code'] == 0 and receipt['failure'] is None, 'successful actual command receipt')
    need(receipt['command'] == recipe['worker_command_argv'] and receipt['inputs'] == recipe['exact_input_sha256'] and len(receipt['inputs']) == 1524, 'exact worker argv and1524 retained input hashes')
    need(receipt['cwd'] == str(ROOT) and receipt['runner_sha256'] == recipe['runner']['sha256'], 'runner/cwd provenance')
    need(receipt['executable'] == {'path': recipe['python']['path'], 'sha256': recipe['python']['sha256']}, 'recorded selected executable metadata')
    need(request['status'] == 'not_started' and request['exit_code'] is None and request['failure'] is None, 'immutable initial request state')
    for key in request:
        if key not in ('status','exit_code','failure'):
            need(exact(request[key], receipt[key]), 'immutable request/receipt field: ' + key)
    expected_policy = {key: value for key,value in recipe['policy'].items() if key != 'lock'}
    need("parser.add_argument('--timeout', type=float, required=True)" in cache[str(C/'linux_job.py')].decode(), 'frozen CLI timeout is a float')
    expected_policy['timeout_seconds'] = float(recipe['policy']['timeout_seconds'])
    expected_policy.update(admission='headroom >= RSS cap + reserve', live='headroom >= reserve; summed process-group RSS <= cap', warning='sampling is not an allocation reservation or hard cgroup limit')
    need(exact(receipt['policy'], expected_policy), 'exact2GiB600s7GiB resource policy')
    need(set(receipt['evidence_files']) == {'request.json','admission.json','command.log','samples.jsonl','final-memory.json'}, 'closed receipt evidence set')
    for basename, digest in receipt['evidence_files'].items():
        need(hashes[str(JOB / basename)] == digest, 'actual evidence hash: ' + basename)
    need(set(receipt['outputs']) == set(recipe['expected_output_paths']) == set(receipt['expected_outputs']) and len(receipt['outputs']) == 4, 'exact four output paths')
    for path,digest in receipt['outputs'].items():
        need(hashes[path] == digest, 'actual output hash: ' + path)
    observations = doc(OUT / 'input-observations.json')
    need(set(observations) == set(recipe['exact_input_sha256']), 'outer input observations complete1524')
    for path,row in observations.items():
        need(row['path'] == path and row['kind'] == 'file' and row['nlink'] == 1 and row['sha256'] == recipe['exact_input_sha256'][path], 'outer recorded input identity')
    before = doc(DEST / 'inventory-before.json');after = doc(DEST / 'inventory-after.json')
    original_path = E / 'hol-remaining100-success-preservation-inventory-v1/inventory.json';original = doc(original_path)
    need(cache[str(DEST / 'inventory-before.json')] == cache[str(DEST / 'inventory-after.json')] and exact(before,after), 'exact before/after inventory byte equality')
    need(len(original) == 1639 and len(before) == 1645 and all(exact(before[name], row) for name,row in original.items()), 'complete original1639 metadata plus6 controls')
    need(sum(row['kind'] == 'file' for row in original.values()) == 1518 and sum(row['size'] for row in original.values() if row['kind'] == 'file') == 641464318, 'original1518 file census and bytes')
    extra_plan = doc(SOURCE / 'extra-controls.json')
    extra_paths = {**extra_plan['extra_controls'], str(SOURCE / 'extra-controls.json'): hashes[str(SOURCE / 'extra-controls.json')]}
    extras = {name:row for name,row in before.items() if name not in original}
    need(len(extra_paths) == len(extras) == 6 and {row['path']:row['sha256'] for row in extras.values()} == extra_paths, 'exact six source-control additions')
    manifest = doc(DEST / 'archive-manifest.json')
    need(manifest['archive'] == {'path': str(ARCHIVE),'bytes':150222118,'sha256':hashes[str(ARCHIVE)]}, 'raw archive size and SHA only')
    need(manifest['inventory_before_sha256'] == manifest['inventory_after_sha256'] == hashes[str(DEST / 'inventory-before.json')] and manifest['original_inventory_sha256'] == hashes[str(original_path)], 'archive inventory hash bindings')
    need(manifest['source_control_plan_sha256'] == hashes[str(SOURCE / 'extra-controls.json')] and manifest['members'] == 1645, 'archive controls/member count bindings')
    need(manifest['original42729_terminal_still_lost'] is True and manifest['original_tool_terminal_collected'] is False and manifest['original_parent_exit_reobserved'] is False and manifest['accepted_HOL_replay_units_unchanged'] == 342, 'historical terminal gap and342 acceptance unchanged')
    need(manifest['standalone_full_prior_evidence_closure'] is False and manifest['external_legacy_payloads_embedded'] is False and len(manifest['external_legacy_payloads']) == 4, 'external legacy payload limitation retained')
    need(all(manifest[key] is False for key in ('kernel_executed','compiler_launch_authorized','usable_as_origin','proof_acceptance','full_port_complete')), 'no new proof/compiler/origin claim')
    command_report = strict(cache[str(JOB / 'command.log')])
    need(command_report['manifest'] == str(DEST / 'archive-manifest.json') and command_report['manifest_sha256'] == hashes[str(DEST / 'archive-manifest.json')] and command_report['archive'] == manifest['archive'] and command_report['members'] == 1645, 'complete worker stdout binds manifest/archive')
    names = {'natural','finite_seconds','memory_headroom','process_identity','verify_resource_evidence'}
    raw_source = cache[str(C / 'hol_remaining100_evidence_v3.py')]
    selected = [node for node in ast.parse(raw_source).body if isinstance(node,ast.FunctionDef) and node.name in names]
    need({node.name for node in selected} == names, 'exact five pure resource functions')
    ns = {'Path': Path, 'math': math, 'strict_json_loads': strict}
    exec(compile(ast.Module(body=selected,type_ignores=[]),'frozen-pure-resource-functions','exec'),ns)
    class Retained:
        def json(self,path): return doc(path)
        def lines(self,path): return cache[str(path)].decode().splitlines()
    samples = ns['verify_resource_evidence'](Retained(),JOB,receipt)
    need(samples == 149 and receipt['sampled_peak_group_rss_bytes'] == 31186944 and receipt['minimum_headroom_bytes'] == 32461127680, 'independent149 sample recomputation')
    resources = doc(OUT / 'resources.json')
    headroom = ns['memory_headroom'](resources['memory'])
    need(resources['minimum_headroom_bytes'] == 9 * 2**30 and headroom >= resources['minimum_headroom_bytes'] and resources['minimum_free_disk_bytes'] == 4 * 2**30 and resources['disk_free_bytes'] >= resources['minimum_free_disk_bytes'], 'recorded outer memory/disk admission')
    issued=utc(disposition['issued_utc']);dispatch=utc(runner_start['dispatch_started_utc'])
    sequence=[utc(prior['finished_utc']),issued,utc(start['started_utc']),utc(start['recorded_utc']),utc(fresh['started_utc']),utc(fresh['finished_utc']),utc(resources['recorded_utc']),dispatch,utc(runner_start['recorded_utc']),utc(receipt['started_utc']),utc(receipt['finished_utc']),utc(outcome['finished_utc']),utc(poll['recorded_utc']),utc(collection['recorded_utc'])]
    need(sequence == sorted(sequence) and 0 <= (dispatch-issued).total_seconds() <= 120, 'complete actual activation/absence/dispatch/receipt/terminal chronology')
    negatives=[]
    def refuses(label,function,*args):
        try: function(*args)
        except (ValueError,KeyError): negatives.append(label);return
        raise ValueError('required negative case accepted: '+label)
    mutated=json.loads(json.dumps(receipt));mutated['sampled_peak_group_rss_bytes']+=1
    refuses('wrong sampled peak',ns['verify_resource_evidence'],Retained(),JOB,mutated)
    mutated=json.loads(json.dumps(receipt));mutated['minimum_headroom_bytes']+=1
    refuses('wrong minimum',ns['verify_resource_evidence'],Retained(),JOB,mutated)
    mutated=json.loads(json.dumps(receipt));mutated['leader']['start_ticks']+=1
    refuses('wrong sampled leader identity',ns['verify_resource_evidence'],Retained(),JOB,mutated)
    mutated=json.loads(json.dumps(outcome));mutated['control_pids']=[46296]
    refuses('omitted receipt parent control',control_chain,mutated,receipt)
    mutated=json.loads(json.dumps(outcome));mutated['runner_pid']=46300
    refuses('named runner disagreement',control_chain,mutated,receipt)
    mutated=json.loads(json.dumps(fresh));mutated['observations'][0]['pgrp']=fresh['groups'][0]
    refuses('raw observation disagreement',absence,mutated)
    refuses('bool resource integer',ns['natural'],True,'synthetic',True)
    need(len(negatives)==7,'seven independent metadata boundary refusals')
    for path in allowed: read(path,again=True)
    snapshots={}
    target=HERE/'retained-job';target.mkdir(exist_ok=False)
    for basename in ('admission.json','command.log','final-memory.json','receipt.json','request.json','samples.jsonl'):
        path=JOB/basename;raw=cache[str(path)]
        with (target/basename).open('xb') as stream:stream.write(raw)
        snapshots[str(path)]={'path':str(target/basename),'bytes':len(raw),'sha256':hashes[str(path)]}
    report={'schema':'hol_remaining100_success_preservation_actual_independent_metadata_review_v1',
        'reviewer':'native_transport_route_recovery','started_utc':started,'finished_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'scope':'independent finite collected terminal, provenance, resource and raw-output hash review; archive not decoded',
        'actual_metadata_review_passed':True,'blocking_findings':[], 'root_observation':descriptor(ROOT_OBS),
        'exact_actual_files':25,'exact_source_control_pins':71,'finite_input_files':len(allowed),
        'checked_files':hashes,'input_identities':identities,'all_inputs_reread_unchanged':True,
        'actual_session_id':72360,'actual_tool_exit_code':0,'complete_start_poll_terminal_checked':True,
        'receipt':descriptor(JOB/'receipt.json'),'leader':receipt['leader'],'control_pids':outcome['control_pids'],
        'prior_leaders':234,'prior_controls':16,'fresh_raw_absence_observations':len(fresh_rows),
        'recorded_prior_absence_and_fresh_union_equal':True,'recorded_activation_chronology_and_policy_checked':True,
        'resource_samples':samples,'sampled_peak_group_rss_bytes':receipt['sampled_peak_group_rss_bytes'],
        'minimum_headroom_bytes':receipt['minimum_headroom_bytes'],'elapsed_seconds':receipt['elapsed_seconds'],
        'archive':manifest['archive'],'archive_manifest':descriptor(DEST/'archive-manifest.json'),
        'inventory_before_after_byte_identical':True,'original_members':1639,'preserved_members':1645,
        'new_job_metadata_copies':snapshots,'independent_negative_cases':negatives,
        'independent_archive_decoding_complete':False,'archive_crc_tar_or_payload_validation_by_this_review':False,
        'original1518_payloads_read':False,'archive_bytes_read_only_for_raw_size_and_hash':True,
        'current_process_or_resource_scan_performed':False,'shared_lock_used':False,
        'original42729_tool_terminal_still_lost':True,'original42729_parent_exit_reobserved':False,
        'accepted_HOL_replay_units_unchanged':342,'portable_parts_complete':False,'usable_as_origin':False,
        'scope_does_not_authenticate_every_original_payload_or_execute_proofs':True,**FLAGS}
    rdesc=save(REPORT,report)
    save(HERE/'checks.json',{'passed_checks':len(checks),'checks':checks,'negative_cases':negatives,**FLAGS})
    save(HERE/'input-pins.json',{'files':{path:{'sha256':hashes[path],'bytes':identities[path]['size']} for path in allowed},'job_snapshots':snapshots,**FLAGS})
    print(json.dumps({'report':str(REPORT),'report_sha256':rdesc['sha256'],'finite_files':len(allowed),
        'checks':len(checks),'negative_cases':len(negatives),'resource_samples':samples,'archive_bytes':150222118,
        'actual_session_id':72360,'archive_decoded':False,**FLAGS},sort_keys=True))


if __name__=='__main__':
    try:main()
    except BaseException:
        for index in range(1,10):
            path=HERE/('failure-%02d'%index)
            if not path.exists():
                path.mkdir();raw=Path(__file__).read_bytes()
                with (path/'review_metadata.py').open('xb')as stream:stream.write(raw)
                save(path/'failure.json',{'source_sha256':hashlib.sha256(raw).hexdigest(),'traceback':traceback.format_exc(),
                    'checks_before_failure':len(checks),'original_payload_read':False,'archive_decoded':False,**FLAGS})
                break
        raise
