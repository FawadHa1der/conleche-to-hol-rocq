"""Pure AST predicates and fake /proc; all source records are repository copies.

The fake Snapshot deliberately bypasses immutable digest rejection to exercise
the semantic guards even when a record is changed. No launcher import/preflight,
real process, native build/prefix/object read, proof tool or lock is permitted.
"""
import ast
import copy
import datetime
import hashlib
import json
import math
import re
from pathlib import Path
from types import SimpleNamespace

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
E = C / 'evidence/persistent-string-promotion-launcher-source-review-v4'
P = C / 'evidence/launch-persistent-string-promotion-actual-v4.py'
OLD = C / 'evidence/launch-hol-remaining100-actual-v3.py'
PLAN = C / 'persistent-string-promotion-launcher-candidate-v4.json'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
plan = read(PLAN)
native = plan['predecessors']['native']
promotion = plan['predecessors']['promotion694']
tree = ast.parse(P.read_text())
oldtree = ast.parse(OLD.read_text())
selected = {'require', 'integer', 'utc', 'timestamp', 'collected', 'terminal_receipt',
            'failed_native', 'failed_promotion', 'failed_prefix', 'predecessors', 'scan_groups', 'parse_proc_stat', 'validate_leader', 'validate_absence', 'prefix_timestamp', 'verify_recipe'}
nodes = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name in selected]
snap = ast.parse((C / 'hol_remaining100_snapshot_v2.py').read_text())
nodes += [n for n in snap.body if isinstance(n, ast.FunctionDef) and n.name in ('same_json', 'strict_json_loads')]
ns = dict(datetime=datetime, json=json, math=math, Path=Path,
          ROOT=C.parent.parent, BUILD=Path('/workspace/.proof-native/linux-persistent-string-promotion-v2'), RUNNER_SHA='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6', re=re, hashlib=hashlib, contract=SimpleNamespace(RUNNER_SHA='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'))
exec(compile(ast.Module(body=nodes, type_ignores=[]), str(P), 'exec'), ns)
records = {}
source = C / 'evidence/native-conagua-default-failure-v1'
for path, digest in native['failure_control_sha256'].items():
    local = Path(path) if str(path).startswith(str(C)) else source / Path(path).name
    assert str(local).startswith(str(C))
    assert sha(local) == digest, str(local)
    if path.endswith('.json'): records[path] = read(local)
for path, digest in promotion['failure_control_sha256'].items():
    if path == promotion['outer_log']: continue  # Only descriptor used now; root-preserved hash.
    local = Path(path) if str(path).startswith(str(C)) else C / 'evidence/hol-remaining100-outer-source-v4/source694/generation' / Path(path).relative_to(promotion['build'])
    assert str(local).startswith(str(C))
    assert sha(local) == digest, str(local)
    if path.endswith('.json'): records[path] = read(local)

prefix = plan['predecessors']['prefix1713']
fixture_paths=read(E/'prefix-fixture-paths.json')
for path,digest in prefix['failure_control_sha256'].items():
    local=Path(fixture_paths[path]); assert str(local).startswith(str(C)); assert sha(local)==digest
    if path.endswith('.json'): records[path]=read(local)
for field in ('recipe','root_recipe_review','independent_recipe_review'):
    descriptor=plan[field]; local=Path(descriptor['path']); assert sha(local)==descriptor['sha256']; records[str(local)]=read(local)

class FakeSnapshot:
    def __init__(self, rows=None):
        self.rows = copy.deepcopy(records if rows is None else rows)
        self.files = []
        self.json_pins = []
    def file(self, path, expected=None):
        self.files.append((str(path), expected))
    def json(self, path, expected=None):
        self.json_pins.append((str(path), expected))
        return copy.deepcopy(self.rows[str(path)])
    def bind(self, path):
        path = str(path)
        if path in native['command_inputs_sha256']:
            digest = native['command_inputs_sha256'][path]
            candidates = [key for key, value in self.rows[native['receipt_path']]['inputs'].items() if value == digest]
            assert len(candidates) == 1
            return Path(path), Path(candidates[0])
        return Path(path), Path(path)

baselines = {}
for label, function, gate in (('native', 'failed_native', native), ('promotion694', 'failed_promotion', promotion), ('prefix1713','failed_prefix',prefix)):
    baseline = FakeSnapshot()
    baselines[label] = ns[function](baseline, gate)
    assert baseline.files[:len(gate['failure_control_sha256'])] == list(gate['failure_control_sha256'].items())
    for path, expected in baseline.json_pins:
        assert expected == gate['failure_control_sha256'][path], path
combined = ns['predecessors'](FakeSnapshot(), plan)
assert len(combined['native']['leaders']) == 1 and len(combined['promotion694']['leaders']) == 37 and len(combined['prefix1713']['leaders']) == 1
recipe_baseline=FakeSnapshot(); ns['verify_recipe'](recipe_baseline,plan)
assert all(row['proof_acceptance'] is False for row in combined.values())
cases = []

def reject(label, function, gate, record_path, keys, replacement, synchronize_output=False):
    data = copy.deepcopy(records)
    target = data[record_path]
    for key in keys[:-1]: target = target[key]
    target[keys[-1]] = replacement
    if synchronize_output:
        data[gate['collection_path']]['tool_result']['output'] = json.dumps(data[gate['outcome_path']])
    try: ns[function](FakeSnapshot(data), gate)
    except (ValueError, KeyError, TypeError):
        cases.append({'case': label, 'rejected': True})
        return
    raise RuntimeError('counterexample accepted: ' + label)

cp, op, rp = native['collection_path'], native['outcome_path'], native['receipt_path']
ip = str(Path(rp).with_name('request.json'))
pp, ap, dp = native['phase_path'], native['recorded_absence_path'], native['failure_diagnosis_path']
native_cases = [
    ('native-success-collection', cp, ['tool_result', 'exit_code'], 0),
    ('native-bool-exit', cp, ['tool_result', 'exit_code'], True),
    ('wrong-native-collected-session', cp, ['session_id'], 2971),
    ('native-collection-output-mismatch', cp, ['tool_result', 'output'], '{}'),
    ('native-receipt-success', rp, ['exit_code'], 0),
    ('native-receipt-bool-schema', rp, ['schema'], True),
    ('native-receipt-resource-stop', rp, ['status'], 'resource_stopped'),
    ('native-receipt-unexpected-outputs', rp, ['outputs'], {}),
    ('native-request-policy-coercion', ip, ['policy', 'rss_cap_bytes'], float(16 * 1024**3)),
    ('native-request-command-mismatch', ip, ['command'], ['fake']),
    ('native-phase-success', pp, ['status'], 'passed'),
    ('wrong-native-phase-error', pp, ['error'], 'other'),
    ('native-build-failed', pp, ['commands', 0, 'exit_code'], 1),
    ('native-freshness-bool', pp, ['commands', 1, 'exit_code'], False),
    ('native-phase-log-hash-mismatch', pp, ['commands', 0, 'log_sha256'], '0' * 64),
    ('native-diagnosis-accepted', dp, ['build_integrity_accepted'], True),
    ('native-diagnosis-wrong-admissions', dp, ['admitted_declarations'], []),
    ('native-absence-wrong-receipt', ap, ['receipt', 'sha256'], '0' * 64),
    ('native-absence-live-member', ap, ['members'], [{}]),
    ('native-absence-error', ap, ['errors'], [{}]),
    ('native-absence-incomplete', ap, ['observations'], records[ap]['observations'][:-1]),
    ('native-absence-hidden-member', ap, ['observations', 0, 'pgrp'], 159566),
    ('native-absence-before-finish', ap, ['started_utc'], '2026-12-04T01:00:00+00:00'),
    ('native-proof-acceptance', pp, ['proof_acceptance'], True),
]
for args in native_cases: reject(args[0], 'failed_native', native, *args[1:])

cp, op = promotion['collection_path'], promotion['outcome_path']
qp, zp = promotion['request_path'], promotion['result_path']
rp = promotion['failed_command_reference']['receipt']
ip = str(Path(rp).with_name('request.json'))
ap, dp = promotion['recorded_absence_path'], promotion['failure_diagnosis_path']
first = records[zp]['commands'][0]['receipt']
promotion_cases = [
    ('694-success-collection', cp, ['tool_result', 'exit_code'], 0),
    ('694-bool-exit', cp, ['tool_result', 'exit_code'], True),
    ('694-wrong-collected-session', cp, ['session_id'], 58411),
    ('694-collection-output-mismatch', cp, ['tool_result', 'output'], '{}'),
    ('694-original-request-changed', qp, ['compile_rss_gib'], 8),
    ('694-result-success', zp, ['status'], 'passed'),
    ('694-result-driver-changed', zp, ['driver_sha256'], '0' * 64),
    ('694-result-unknown-resource-contract', zp, ['resource_contract'], {}),
    ('694-result-wrong-partial-certificate', zp, ['partial_certificate_sha256'], '0' * 64),
    ('694-result-kernel-claim', zp, ['recursive_kernel_checked'], True),
    ('694-result-kernel-receipt', zp, ['kernel_receipt'], {}),
    ('694-result-kernel-assumptions', zp, ['assumption_categories'], {}),
    ('694-result-short-command-list', zp, ['commands'], records[zp]['commands'][:-1]),
    ('694-result-kernel-label', zp, ['commands', 0, 'label'], 'recursive_kernel'),
    ('694-result-wrong-failed-reference', zp, ['commands', -1, 'receipt_sha256'], '0' * 64),
    ('694-receipt-success', rp, ['exit_code'], 0),
    ('694-receipt-bool-schema', rp, ['schema'], True),
    ('694-receipt-resource-stop', rp, ['status'], 'resource_stopped'),
    ('694-receipt-stop-action', rp, ['stop_action'], {}),
    ('694-receipt-unexpected-output', rp, ['outputs'], {}),
    ('694-receipt-wrong-source', rp, ['inputs', promotion['failed_source']['staged_path']], '0' * 64),
    ('694-receipt-wrong-request', rp, ['inputs', qp], '0' * 64),
    ('694-receipt-policy-coercion', rp, ['policy', 'rss_cap_bytes'], float(4 * 1024**3)),
    ('694-receipt-policy-expanded', rp, ['policy', 'rss_cap_bytes'], 8 * 1024**3),
    ('694-receipt-wrong-command', rp, ['command'], ['fake']),
    ('694-initial-policy-coercion', ip, ['policy', 'timeout_seconds'], 300.0),
    ('694-initial-already-started', ip, ['status'], 'running'),
    ('694-diagnosis-usable-origin', dp, ['usable_as_origin'], True),
    ('694-diagnosis-kernel', dp, ['kernel_executed'], True),
    ('694-diagnosis-no-whole-archive', dp, ['whole_generation_preserved'], False),
    ('694-diagnosis-wrong-count', dp, ['successful_markers'], 612),
    ('694-diagnosis-old-source-mismatch', dp, ['source_before_sha256'], '0' * 64),
    ('694-diagnosis-terminal-pin-mismatch', dp, ['pins', qp], '0' * 64),
    ('694-absence-missing-earlier-group', ap, ['leaders'], records[ap]['leaders'][1:]),
    ('694-absence-reordered-receipts', ap, ['leaders'], list(reversed(records[ap]['leaders']))),
    ('694-absence-fake-earlier-leader', ap, ['leaders', 0, 'leader', 'start_ticks'], 1),
    ('694-earlier-receipt-failed', first, ['exit_code'], 1),
    ('694-earlier-receipt-acceptance', first, ['proof_acceptance'], True),
    ('694-absence-live-member', ap, ['members'], [{}]),
    ('694-absence-observation-error', ap, ['errors'], [{}]),
    ('694-absence-disappeared-entry', ap, ['disappeared'], [123]),
    ('694-absence-short-observations', ap, ['observations'], records[ap]['observations'][:-1]),
    ('694-absence-hidden-earlier-group', ap, ['observations', 0, 'pgrp'], records[ap]['leaders'][0]['leader']['pgrp']),
    ('694-absence-before-finish', ap, ['started_utc'], '2026-12-04T01:00:00+00:00'),
    ('694-proof-acceptance', zp, ['proof_acceptance'], True),
]
for args in promotion_cases: reject(args[0], 'failed_promotion', promotion, *args[1:])
reject('694-synchronized-wrong-outcome-exit', 'failed_promotion', promotion, op, ['outer_exit_code'], 0, True)
reject('694-synchronized-wrong-outcome-request', 'failed_promotion', promotion, op, ['expected_request_sha256'], '0' * 64, True)

# Native failure alone never satisfies the second collected failure gate.
only_native = {p: row for p, row in records.items() if p in native['failure_control_sha256']}
try: ns['predecessors'](FakeSnapshot(only_native), plan)
except KeyError:
    cases.append({'case': 'native-alone-does-not-bypass-694-terminal', 'rejected': True})
else: raise RuntimeError('694 gate bypassed')

# Evaluate the actual preflight argument expression with fake predecessor data.
functions = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
old_functions = {n.name: n for n in oldtree.body if isinstance(n, ast.FunctionDef)}
group_call = [n for n in ast.walk(functions['preflight']) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == 'scan_groups']
assert len(group_call) == 1
leaders = eval(compile(ast.Expression(group_call[0].args[0]), '<fake-predecessor-expression>', 'eval'), {'previous': combined})
assert len(leaders) == 39
assert {row['pgrp'] for row in leaders} == {row['leader']['pgrp'] for row in records[ap]['leaders']} | {records[native['receipt_path']]['leader']['pgrp'],records[prefix['receipt_path']]['leader']['pgrp']}

class FakeEntry:
    def __init__(self, pid, group, malformed=False):
        self.name = str(pid)
        fields=['0']*50;fields[0]='S';fields[1]='1';fields[2]=str(group);fields[3]='1';fields[19]='123'
        self.raw = 'malformed' if malformed else f'{pid} (fixture process) '+ ' '.join(fields)
    def __truediv__(self, key):
        assert key == 'stat'; return self
    def read_text(self): return self.raw
class FakeProc:
    def __init__(self, rows): self.rows = rows
    def iterdir(self): return iter(self.rows)

assert ns['scan_groups'](leaders, FakeProc([FakeEntry(100, 100)]))['members'] == []
for label, entries in [('live-earliest-694-group', [FakeEntry(100, leaders[1]['pgrp'])]),
                       ('live-final-694-group', [FakeEntry(100, leaders[-1]['pgrp'])]),
                       ('live-native-group', [FakeEntry(100, leaders[0]['pgrp'])]),
                       ('live-incomplete-proc-stat', [FakeEntry(100, 100, True)])]:
    try: ns['scan_groups'](leaders, FakeProc(entries))
    except ValueError: cases.append({'case': label, 'rejected': True})
    else: raise RuntimeError('live absence counterexample accepted: ' + label)


# Additional independent-style prefix, recipe and raw process cases follow.
cp,op,rp=prefix['collection_path'],prefix['outcome_path'],prefix['receipt_path']
ip,ap,dp=prefix['request_path'],prefix['absence_path'],prefix['diagnosis_path']
for args in [
    ('prefix-collected-success',cp,['tool_result','exit_code'],0),
    ('prefix-collected-bool',cp,['tool_result','exit_code'],True),
    ('prefix-wrong-session',cp,['session_id'],21441),
    ('prefix-invented-outcome',cp,['tool_result','output'],'{}'),
    ('prefix-receipt-success',rp,['exit_code'],0),
    ('prefix-receipt-bool-schema',rp,['schema'],True),
    ('prefix-resource-stop',rp,['stop_action'],{}),
    ('prefix-output-claim',rp,['outputs'],{}),
    ('prefix-policy-coercion',rp,['policy','timeout_seconds'],1800),
    ('prefix-policy-expanded',rp,['policy','rss_cap_bytes'],4*1024**3),
    ('prefix-initial-policy-coercion',ip,['policy','rss_cap_bytes'],float(2*1024**3)),
    ('prefix-started-request',ip,['status'],'running'),
    ('prefix-wrong-command',rp,['command'],['fake']),
    ('prefix-unbound-historical-inputs',rp,['inputs'],{}),
    ('prefix-wrong-expected-outputs',rp,['expected_outputs'],[]),
    ('prefix-wrong-raw-log',rp,['evidence_files','command.log'],'0'*64),
    ('prefix-wrong-diagnosis',dp,['failure'],'other'),
    ('prefix-diagnosis-proof-execution',dp,['actual_proof_tools_run'],True),
    ('prefix-diagnosis-build-created',dp,['build_directory_created'],True),
    ('prefix-diagnosis-usable-origin',dp,['usable_as_origin'],True),
    ('prefix-diagnosis-modified-archive',dp,['original_archive_modified'],True),
    ('prefix-diagnosis-wrong-collection',dp,['outer_collection','sha256'],'0'*64),
    ('prefix-absence-wrong-leader',ap,['leader','start_ticks'],1),
    ('prefix-absence-member',ap,['members'],[{}]),
    ('prefix-absence-error',ap,['errors'],[{}]),
    ('prefix-absence-disappeared',ap,['disappeared'],[123]),
    ('prefix-absence-short-rows',ap,['observations'],records[ap]['observations'][:-1]),
    ('prefix-absence-ppid-raw-mismatch',ap,['observations',0,'ppid'],1),
    ('prefix-absence-before-finish',ap,['started_utc'],'2026-12-04T01:00:00+00:00'),
    ('prefix-diagnosis-accepted',dp,['proof_acceptance'],True),
]: reject(args[0],'failed_prefix',prefix,*args[1:])
reject('prefix-synchronized-outer-success','failed_prefix',prefix,op,['outer_exit_code'],0,True)
reject('prefix-synchronized-proof-claim','failed_prefix',prefix,op,['actual_proof_execution'],True,True)
for label, gate in [('native',native),('694',promotion),('prefix',prefix)]:
    absence_path=gate.get('recorded_absence_path',gate.get('absence_path'))
    fn={'native':'failed_native','694':'failed_promotion','prefix':'failed_prefix'}[label]
    for suffix,key,value in [('boolpid','pid',True),('boolgroup','pgrp',False),('negstart','start_ticks',-1),('wrongstate','state','UNKNOWN'),('header-mismatch','raw_stat',records[absence_path]['observations'][0]['raw_stat'].replace('1 (','999 (',1))]:
        reject(label+'-raw-structured-'+suffix,fn,gate,absence_path,['observations',0,key],value)

for label, descriptor, keys, value in [
    ('recipe-wrong-driver','recipe',['driver_sha256'],'0'*64),
    ('recipe-changed-argv','recipe',['command_argv'],['fake']),
    ('recipe-changed-request','recipe',['outer_request_expected','compile_seconds'],301.0),
    ('recipe-expanded-policy','recipe',['resource_contract','baseline_compile_policy','rss_cap_bytes'],8*1024**3),
    ('root-not-source-cleared','root_recipe_review',['source_review_passed'],False),
    ('root-incomplete-input-count','root_recipe_review',['checked_input_count'],1521),
    ('root-bool-input-count','root_recipe_review',['checked_input_count'],True),
    ('root-wrong-request','root_recipe_review',['expected_request_sha256'],'0'*64),
    ('root-claims-actual-execution','root_recipe_review',['execution_authorization'],True),
    ('peer-not-source-cleared','independent_recipe_review',['source_review_pass'],False),
    ('peer-wrong-candidate','independent_recipe_review',['candidate_sha256'],'0'*64),
    ('peer-claims-proof-acceptance','independent_recipe_review',['proof_acceptance'],True),
]: reject(label,'verify_recipe',plan,plan[descriptor]['path'],keys,value)

class ErrorEntry(FakeEntry):
    def __init__(self,error): super().__init__(100,100); self.error=error
    def read_text(self): raise self.error
def scan_reject(label, entries):
    try: ns['scan_groups'](leaders,FakeProc(entries))
    except ValueError as exc:
        assert hasattr(exc,'scan_report') and 'observations' in exc.scan_report
        cases.append({'case':label,'rejected':True,'failed_scan_retained':True});return
    raise RuntimeError('fresh scan counterexample accepted: '+label)
for label,error in [('file-disappeared',FileNotFoundError()),('process-disappeared',ProcessLookupError()),('permission-error',PermissionError())]:
    scan_reject(label,[FakeEntry(200,200),ErrorEntry(error)])
scan_reject('empty-live-scan',[])
scan_reject('duplicate-live-pid',[FakeEntry(100,100),FakeEntry(100,100)])
for label,change in [
    ('raw-header-different',lambda raw:raw.replace('100 (','999 (',1)),
    ('raw-header-nonnumeric',lambda raw:raw.replace('100 (','abc (',1)),
    ('raw-header-leading-zero',lambda raw:raw.replace('100 (','0100 (',1)),
    ('raw-state-unknown',lambda raw:raw.replace(') S ',') UNKNOWN ',1)),
    ('raw-negative-pgrp',lambda raw:raw.replace(') S 1 100 ',') S 1 -1 ',1)),
    ('raw-negative-ppid',lambda raw:raw.replace(') S 1 100 ',') S -1 100 ',1)),
    ('raw-negative-start',lambda raw:raw.replace('123','-1',1)),
    ('raw-short-tail',lambda raw:'100 (fixture) S 1 1'),
    ('raw-nonnumeric-field',lambda raw:raw+' NaN'),
    ('raw-NUL',lambda raw:raw+'\x00'),
]:
    entry=FakeEntry(100,100);entry.raw=change(entry.raw);scan_reject(label,[entry])
entry=FakeEntry(100,0);entry.raw=entry.raw.replace('(fixture process)','(a ) difficult ( comm)')
assert ns['scan_groups'](leaders,FakeProc([entry]))['observations'][0]['pgrp']==0
for text in ['{"x":1,"x":2}','{"x":NaN}','{"x":Infinity}','{"x":1e999}']:
    try: ns['strict_json_loads'](text)
    except ValueError:cases.append({'case':'strict-json-'+text,'rejected':True})
    else:raise RuntimeError('ambiguous/nonfinite JSON accepted')

# Latest predecessor must be included; the last actual observation follows
# complete snapshot.finish(), and failed scan details survive the failure path.
assert len(leaders)==39 and leaders[-1]==records[prefix['receipt_path']]['leader']
assert P.read_text().index('bindings=snapshot.finish()') < P.read_text().index("scan=scan_groups([leader for row in previous.values()")
assert "'failed_group_scan':getattr(error,'scan_report',None)" in P.read_text()
assert plan['driver_sha256']=='0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417'
oldrecipe=read(C/'persistent-string-promotion-root-launch-plan-v1.json')
newrecipe=records[plan['recipe']['path']]
assert [(i,a,b) for i,(a,b) in enumerate(zip(oldrecipe['command_argv'],newrecipe['command_argv'])) if a!=b]==[
    (7,oldrecipe['command_argv'][7],newrecipe['outer_request_expected']['plan']),
    (9,oldrecipe['command_argv'][9],newrecipe['outer_request_expected']['source_pins']),
    (15,oldrecipe['command_argv'][15],newrecipe['outer_request_expected']['build'])]
assert ns['same_json'](oldrecipe['expected_request']['resource_contract'],newrecipe['resource_contract'])
assert oldrecipe['partial_certificate_sha256']==plan['partial_certificate_sha256']
assert len(recipe_baseline.files)>=1526
assert all(plan[key] is False for key in ('authorized','ready','actual_job_started','actual_preflight','proof_acceptance','full_port_complete'))
record={'schema':'persistent_string_promotion_outer_v4_pure_tests_v1','source_sha256':sha(P),'plan_sha256':sha(PLAN),'harness_sha256':sha(Path(__file__)),
        'positive_count':7,'negative_count':len(cases),'negative_cases':cases,'historical_raw_observations_checked':501,
        'all39_prior_groups_checked':True,'root_recipe_inputs_count':1522,'three_argv_path_changes_only':True,'original583_origin_unchanged':True,
        'resource_contract_unchanged':True,'failed_scan_reports_retained':True,'strict_JSON':True,
        'actual_launcher_import_or_execution':False,'actual_preflight':False,'live_proc_build_prefix_object_read':False,
        'proof_tools_or_lock':False,'proof_acceptance':False,'full_port_complete':False}
with (E/'pure-tests-v1.json').open('x')as out:json.dump(record,out,indent=2,sort_keys=True);out.write('\n')
print(json.dumps({'positive':7,'negative':len(cases),'source_sha256':sha(P)},sort_keys=True))
