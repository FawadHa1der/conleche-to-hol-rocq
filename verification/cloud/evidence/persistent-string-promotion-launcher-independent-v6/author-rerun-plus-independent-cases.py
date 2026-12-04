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
E = C / 'evidence/persistent-string-promotion-launcher-source-review-v6'
E5 = C / 'evidence/persistent-string-promotion-launcher-source-review-v5'
E4 = C / 'evidence/persistent-string-promotion-launcher-source-review-v4'
P = C / 'evidence/launch-persistent-string-promotion-actual-v6.py'
OLD = C / 'evidence/launch-hol-remaining100-actual-v3.py'
PLAN = C / 'persistent-string-promotion-launcher-candidate-v6.json'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
plan = read(PLAN)
native = plan['predecessors']['native']
promotion = plan['predecessors']['promotion694']
tree = ast.parse(P.read_text())
oldtree = ast.parse(OLD.read_text())
selected = {'require', 'integer', 'utc', 'timestamp', 'collected', 'terminal_receipt',
            'failed_native', 'failed_promotion', 'failed_prefix', 'predecessors', 'scan_groups', 'parse_proc_stat', 'validate_leader', 'validate_absence', 'prefix_timestamp', 'verify_recipe'}
nodes = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name not in ('main','preflight','load_helpers','fresh','save')]
snap = ast.parse((C / 'hol_remaining100_snapshot_v2.py').read_text())
nodes += [n for n in snap.body if isinstance(n, ast.FunctionDef) and n.name in ('same_json', 'strict_json_loads')]
ns = dict(datetime=datetime, json=json, math=math, Path=Path,
          ROOT=C.parent.parent, BUILD=Path('/workspace/.proof-native/linux-persistent-string-promotion-v4'), RUNNER_SHA='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6', re=re, hashlib=hashlib, contract=SimpleNamespace(RUNNER_SHA='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'))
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
fixture_paths=read(E4/'prefix-fixture-paths.json')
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


ns.update(CLOUD=C,PLAN=PLAN,PLAN_SHA=sha(PLAN),__file__=str(P),LOG=Path('/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v4.log'),OUT=C/'evidence/persistent-string-promotion-actual-launch-v4')
fixture_paths_v2=read(E5/'fixture-paths.json')
v2=plan['predecessors']['promotion694v2']
for path,digest in v2['failure_control_sha256'].items():
    local=Path(path) if str(path).startswith(str(C)) else Path(fixture_paths_v2[path])
    assert str(local).startswith(str(C)),str(local)
    assert sha(local)==digest,str(local)
    if path.endswith('.json'): records[path]=read(local)
for name in ('preservation_collection','metadata_copy_manifest'):
    d=v2[name];assert sha(Path(d['path']))==d['sha256'];records[d['path']]=read(Path(d['path']))
for name in ('hol18897','prefix28530','audit38403','preservation2664'):
    g=plan['predecessors'][name]
    for path,digest in g['pins'].items():
        local=Path(path);assert str(local).startswith(str(C));assert sha(local)==digest,str(local)
        if path.endswith('.json'):records[path]=read(local)
for d in (plan['concrete_recipe'],read(Path(plan['concrete_recipe']['path']))['expected_request']):
    assert sha(Path(d['path']))==d['sha256'];records[d['path']]=read(Path(d['path']))
import stat
ns['stat']=stat
cases=[]
def good(label, fn):
    value=fn();cases.append({'case':label,'accepted':True});return value
baselines={}
for label,fn in [('native','failed_native'),('promotion694','failed_promotion'),('prefix1713','failed_prefix'),('promotion694v2','failed_promotion_v2')]:
    baselines[label]=good(label,lambda label=label,fn=fn:ns[fn](FakeSnapshot(),plan['predecessors'][label]))
good('preservation63652',lambda:ns['preserved_v2'](FakeSnapshot(),v2))
previous=good('all-collected-boundaries124',lambda:ns['predecessors'](FakeSnapshot(),plan))
good('exact-V4-recipe',lambda:ns['verify_recipe'](FakeSnapshot(),plan))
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


leaders=previous["leaders"]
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
    ('root-incomplete-input-count','root_recipe_review',['checked_inputs'],1521),
    ('root-bool-input-count','root_recipe_review',['checked_inputs'],True),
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

cp, op = v2['collection_path'], v2['outcome_path']
qp, zp = v2['request_path'], v2['result_path']
rp = v2['failed_command_reference']['receipt']
ip = str(Path(rp).with_name('request.json'))
ap, dp = v2['recorded_absence_path'], v2['failure_diagnosis_path']
first = records[zp]['commands'][0]['receipt']
v2_cases = [
    ('694v2-success-collection', cp, ['tool_result', 'exit_code'], 0),
    ('694v2-bool-exit', cp, ['tool_result', 'exit_code'], True),
    ('694v2-wrong-collected-session', cp, ['session_id'], 58411),
    ('694v2-collection-output-mismatch', cp, ['tool_result', 'output'], '{}'),
    ('694v2-original-request-changed', qp, ['compile_rss_gib'], 8),
    ('694v2-result-success', zp, ['status'], 'passed'),
    ('694v2-result-driver-changed', zp, ['driver_sha256'], '0' * 64),
    ('694v2-result-unknown-resource-contract', zp, ['resource_contract'], {}),
    ('694v2-result-wrong-partial-certificate', zp, ['partial_certificate_sha256'], '0' * 64),
    ('694v2-result-kernel-claim', zp, ['recursive_kernel_checked'], True),
    ('694v2-result-kernel-receipt', zp, ['kernel_receipt'], {}),
    ('694v2-result-kernel-assumptions', zp, ['assumption_categories'], {}),
    ('694v2-result-short-command-list', zp, ['commands'], records[zp]['commands'][:-1]),
    ('694v2-result-kernel-label', zp, ['commands', 0, 'label'], 'recursive_kernel'),
    ('694v2-result-wrong-failed-reference', zp, ['commands', -1, 'receipt_sha256'], '0' * 64),
    ('694v2-receipt-success', rp, ['exit_code'], 0),
    ('694v2-receipt-bool-schema', rp, ['schema'], True),
    ('694v2-receipt-resource-stop', rp, ['status'], 'resource_stopped'),
    ('694v2-receipt-stop-action', rp, ['stop_action'], {}),
    ('694v2-receipt-unexpected-output', rp, ['outputs'], {}),
    ('694v2-receipt-wrong-source', rp, ['inputs', v2['failed_source']['staged_path']], '0' * 64),
    ('694v2-receipt-wrong-request', rp, ['inputs', qp], '0' * 64),
    ('694v2-receipt-policy-coercion', rp, ['policy', 'rss_cap_bytes'], float(4 * 1024**3)),
    ('694v2-receipt-policy-expanded', rp, ['policy', 'rss_cap_bytes'], 8 * 1024**3),
    ('694v2-receipt-wrong-command', rp, ['command'], ['fake']),
    ('694v2-initial-policy-coercion', ip, ['policy', 'timeout_seconds'], 300.0),
    ('694v2-initial-already-started', ip, ['status'], 'running'),
    ('694v2-diagnosis-usable-origin', dp, ['usable_as_origin'], True),
    ('694v2-diagnosis-kernel', dp, ['kernel_executed'], True),
    ('694v2-diagnosis-no-whole-archive', dp, ['whole_generation_preserved'], False),
    ('694v2-diagnosis-wrong-count', dp, ['successful_markers'], 612),
    ('694v2-diagnosis-old-source-mismatch', dp, ['source_before_sha256'], '0' * 64),
    ('694v2-diagnosis-terminal-pin-mismatch', dp, ['pins', qp], '0' * 64),
    ('694v2-absence-missing-earlier-group', ap, ['leaders'], records[ap]['leaders'][1:]),
    ('694v2-absence-reordered-receipts', ap, ['leaders'], list(reversed(records[ap]['leaders']))),
    ('694v2-absence-fake-earlier-leader', ap, ['leaders', 0, 'leader', 'start_ticks'], 1),
    ('694v2-earlier-receipt-failed', first, ['exit_code'], 1),
    ('694v2-earlier-receipt-acceptance', first, ['proof_acceptance'], True),
    ('694v2-absence-live-member', ap, ['members'], [{}]),
    ('694v2-absence-observation-error', ap, ['errors'], [{}]),
    ('694v2-absence-disappeared-entry', ap, ['disappeared'], [123]),
    ('694v2-absence-short-observations', ap, ['observations'], records[ap]['observations'][:-1]),
    ('694v2-absence-hidden-earlier-group', ap, ['observations', 0, 'pgrp'], records[ap]['leaders'][0]['leader']['pgrp']),
    ('694v2-absence-before-finish', ap, ['started_utc'], '2026-12-04T01:00:00+00:00'),
    ('694v2-proof-acceptance', zp, ['proof_acceptance'], True),
]
for args in v2_cases: reject(args[0], 'failed_promotion_v2', v2, *args[1:])
reject('694v2-synchronized-wrong-outcome-exit', 'failed_promotion_v2', v2, op, ['outer_exit_code'], 0, True)
reject('694v2-synchronized-wrong-outcome-request', 'failed_promotion_v2', v2, op, ['expected_request_sha256'], '0' * 64, True)


def bad(label, fn):
    try:fn()
    except (ValueError,KeyError,TypeError):cases.append({'case':label,'rejected':True});return
    raise RuntimeError('counterexample accepted: '+label)
def changed(path,keys,value):
    data=copy.deepcopy(records);target=data[path]
    for key in keys[:-1]:target=target[key]
    target[keys[-1]]=value;return data
def chain_bad(label,path,keys,value):
    data=changed(path,keys,value);bad(label,lambda:ns['predecessors'](FakeSnapshot(data),plan))
# All newly retained boundaries are tested as part of the full collected chain.
for label,path,keys,value in [
 ('v2-missing-preservation',v2['preservation_collection']['path'],['terminal','tool_result','exit_code'],1),
 ('v2-preservation-wrong-session',v2['preservation_collection']['path'],['terminal','arguments','session_id'],63653),
 ('v2-preservation-not-collected',v2['preservation_collection']['path'],['terminal','tool'],'exec_command'),
 ('v2-preservation-invented-output',v2['preservation_collection']['path'],['terminal','tool_result','output'],'{}'),
 ('v2-preservation-proof-claim',v2['preservation_collection']['path'],['proof_acceptance'],True),
 ('v2-preserved-fresh37',v2['failure_diagnosis_path'],['fresh_compiles'],34),
 ('v2-preserved-marker614',v2['failure_diagnosis_path'],['successful_markers'],611),
 ('v2-preserved-source-old',v2['failure_diagnosis_path'],['source_before_sha256'],'0'*64),
]:chain_bad(label,path,keys,value)
hol=plan['predecessors']['hol18897']
for label,field,keys,value in [
 ('HOL-wrong-session','collection',['session_id'],18898),('HOL-collected-pending','collection',['tool_result','exit_code'],None),
 ('HOL-commands-started','diagnosis',['actual_recipe_commands_started'],1),('HOL-receipt-invented','diagnosis',['proof_receipt_created'],True),
 ('HOL-wrong-phase','diagnosis',['failure_phase'],'other'),('HOL-log-pin','diagnosis',['checked_files',records[hol['outcome']]['outer_log']],'0'*64),
 ('HOL-child-invented','absence',['hol_child_group_identity'],{}),('HOL-child-unrecorded-claim','absence',['hol_child_group_identity_not_recorded'],False),
 ('HOL-launcher-not-absent','absence',['launcher_pid_absent'],False),('HOL-drop-group','absence',['leaders'],records[hol['absence']]['leaders'][:-1]),
 ('HOL-drop-row','absence',['observations'],records[hol['absence']]['observations'][:-1]),('HOL-live-member','absence',['members'],[{}]),
 ('HOL-bad-raw','absence',['observations',0,'raw_stat'],'malformed'),('HOL-acceptance','diagnosis',['proof_acceptance'],True),
]:chain_bad(label,hol[field],keys,value)
for name in ('prefix28530','audit38403'):
    g=plan['predecessors'][name]
    for label,field,keys,value in [
      ('wrong-session','collection',['session_id'],g['session_id']+1),('pending','collection',['tool_result','exit_code'],None),
      ('receipt-nonzero','receipt',['exit_code'],1),('receipt-bool','receipt',['schema'],True),('receipt-policy','receipt',['policy','rss_cap_bytes'],4*1024**3),
      ('receipt-command','receipt',['command'],['changed']),('receipt-inputs','receipt',['inputs'],{}),('receipt-outputs','receipt',['outputs'],{}),
      ('raw-log-pin','receipt',['evidence_files','command.log'],'0'*64),('receipt-acceptance','receipt',['proof_acceptance'],True),
      ('terminal-usable','terminal',['usable_as_origin'],True),('terminal-other-receipt','terminal',['receipt','sha256'],'0'*64),
      ('absence-wrong-leader','absence',['leader','start_ticks'],1),('absence-drop-group','absence',['leaders'],records[g['absence']]['leaders'][:-1]),
      ('absence-drop-row','absence',['observations'],records[g['absence']]['observations'][:-1]),('absence-disappearance','absence',['disappeared'],[123]),
      ('absence-raw-mismatch','absence',['observations',0,'start_ticks'],999999),('absence-old','absence',['started_utc'],'2026-12-04T01:00:00Z'),
    ]:chain_bad(name+'-'+label,g[field],keys,value)
chain_bad('preparation-claims-kernel',plan['predecessors']['prefix28530']['terminal'],['actual_kernel_execution'],True)
chain_bad('audit-claims-kernel',plan['predecessors']['audit38403']['terminal'],['actual_dependency_compiler_or_kernel_commands'],1)


# Additional immutable2664 metadata semantics, independent of its byte hashes.
g2664=plan['predecessors']['preservation2664']
for label,field,keys,value in [
 ('not-collected','collection',['tool'],'exec_command'),('pending','collection',['tool_result','exit_code'],None),('wrong-session','collection',['session_id'],2665),
 ('receipt-failed','receipt',['exit_code'],1),('receipt-status','receipt',['status'],'command_failed'),('wrong-runner','receipt',['runner_sha256'],'0'*64),
 ('receipt-resource','receipt',['policy','rss_cap_bytes'],0),('request-resource','request',['policy','rss_cap_bytes'],0),('receipt-outputs','receipt',['outputs'],{}),
 ('receipt-inputs','receipt',['inputs'],{}),('receipt-raw-map','receipt',['evidence_files','command.log'],'0'*64),('claims-origin','terminal',['usable_as_origin'],True),
 ('claims-proof','terminal',['proof_acceptance'],True),('no-preservation','terminal',['whole_generation_preservation_verified'],False),
 ('drop-leader','absence',['leaders'],records[g2664['absence']]['leaders'][:-1]),('change-leader','absence',['leaders',0,'start_ticks'],1),
 ('drop-raw','absence',['observations'],records[g2664['absence']]['observations'][:-1]),('raw-mismatch','absence',['observations',0,'pgrp'],records[g2664['absence']]['observations'][0]['pgrp']+1),
 ('wrong-last-leader','absence',['leader','start_ticks'],1),('disappeared','absence',['disappeared'],[123]),('error','absence',['errors'],[{}]),
 ('launcher-present','absence',['launcher_pid_absent'],False),('old-time','absence',['started_utc'],'2026-12-04T01:00:00Z'),
]:chain_bad('2664-'+label,g2664[field],keys,value)
for descriptor_name,keys,value in [('concrete_recipe',['producer_argv'],[]),('concrete_recipe',['ready'],True),('concrete_recipe',['serial_slot_assigned'],True),('concrete_recipe',['fresh_build'],'/tmp/wrong'),('concrete_recipe',['proposed_outer_log'],'/tmp/wrong'),('concrete_recipe',['environment'],{}),('concrete_recipe',['expected_request','sha256'],'0'*64),('concrete_recipe',['producer','sha256'],'0'*64),('concrete_recipe',['pins','sha256'],'0'*64),('concrete_recipe',['python_historical_identity','sha256'],'0'*64),('independent_recipe_review',['actual_jobs_launched'],True),('independent_recipe_review',['expected_fresh_compile'],118),('independent_recipe_review',['expected_original_reuse'],576),('root_recipe_review',['known_failed_generations_not_reused'],False)]:
    data=changed(plan[descriptor_name]['path'],keys,value);bad('V4-'+descriptor_name+'-'+str(keys),lambda data=data:ns['verify_recipe'](FakeSnapshot(data),plan))

# Canonical path predicates see fake metadata only, including every ancestor.
realPath=Path;canonical_fault={}
class FakeCanonicalPath(type(Path())):
    def lstat(self):
        leaf=str(self)==gatepath
        mode=stat.S_IFREG|0o444 if leaf else stat.S_IFDIR|0o755
        if canonical_fault.get('symlink_leaf') and leaf:mode=stat.S_IFLNK|0o777
        if canonical_fault.get('nonregular') and leaf:mode=stat.S_IFIFO|0o600
        if canonical_fault.get('parent_nondir') and str(self)==str(E):mode=stat.S_IFREG|0o444
        return SimpleNamespace(st_mode=mode,st_nlink=2 if leaf and canonical_fault.get('hardlink') else 1)
    def is_symlink(self):return bool(canonical_fault.get('parent_symlink') and str(self)==str(E))
    def resolve(self,strict=True):
        if canonical_fault.get('alias_leaf') and str(self)==gatepath:return FakeCanonicalPath('/alias-leaf')
        if canonical_fault.get('alias_parent') and str(self)==str(E):return FakeCanonicalPath('/alias-parent')
        return self
class GateSnapshot(FakeSnapshot):
    def bind(self,path):
        p=realPath(path)
        return p,realPath('/snapshot-alias') if canonical_fault.get('snapshot_alias') and str(p)==gatepath else p
fakebase=str(E/'FICTIONAL-ONLY');gatepath=fakebase+'/root-gate.json';absencepath=fakebase+'/root-absence.json';collectionpath=fakebase+'/collection42729.json';outcomepath=fakebase+'/outcome42729.json';rpath1=fakebase+'/receipt1.json';rpath2=fakebase+'/receipt2.json';diagpath=fakebase+'/root-precommand-refusal.json'
desc=lambda path:{'path':path,'sha256':'a'*64}
def later_receipt(pid,start,finish):
    receipt=copy.deepcopy(records[g2664['receipt']]);receipt['leader']['pid']=pid;receipt['leader']['pgrp']=pid;receipt['started_utc']=start;receipt['finished_utc']=finish;return receipt
r1=later_receipt(900000,'2026-12-04T13:00:01Z','2026-12-04T13:00:10Z');r2=later_receipt(900002,'2026-12-04T13:00:11Z','2026-12-04T13:00:20Z')
outcome={'schema':'FICTIONAL_outer_terminal','started_utc':'2026-12-04T13:00:00Z','finished_utc':'2026-12-04T13:00:21Z','outer_exit_code':0,'proof_acceptance':False,'full_port_complete':False}
collection={'schema':'FICTIONAL_collection','session_id':42729,'arguments':{'session_id':42729},'tool':'write_stdin','tool_result':{'exit_code':0,'chunk_id':'fictional','wall_time_seconds':1.0,'output':json.dumps(outcome)},'recorded_utc':'2026-12-04T13:00:22Z','proof_acceptance':False,'full_port_complete':False}
absence=copy.deepcopy(records[g2664['absence']]);absence.update(schema='persistent_string_promotion_root_one_shot_absence_v2',started_utc='2026-12-04T13:00:23Z',finished_utc='2026-12-04T13:00:24Z',leaders=previous['leaders']+[r1['leader'],r2['leader']]);absence['groups']=sorted(v['pgrp']for v in absence['leaders'])
job={'session_id':42729,'collection':desc(collectionpath),'outcome':desc(outcomepath),'collection_schema':collection['schema'],'outcome_schema':outcome['schema'],'exit_code':0,'receipt_refs':[desc(rpath1),desc(rpath2)],'unrecorded_child_group_identity':False,'launcher_pid':900001,'all_command_receipts_listed':True,'actual_command_count':2,'root_precommand_diagnosis':None}
gate={'schema':'persistent_string_promotion_root_one_shot_schedule_v2','issuer':'root','one_shot':True,'serial_slot_assigned':True,'all_intervening_jobs_listed':True,'issued_utc':'2026-12-04T13:00:25Z','plan':{'path':str(PLAN),'sha256':sha(PLAN)},'launcher':{'path':str(P),'sha256':sha(P)},'recipe_sha256':plan['recipe']['sha256'],'expected_request_sha256':plan['expected_request_sha256'],'concrete_recipe':plan['concrete_recipe'],'command_argv':plan['command_argv'],'resource_contract':plan['resource_contract'],'destinations':{'build':str(ns['BUILD']),'log':str(ns['LOG']),'outer_evidence':str(ns['OUT'])},'baseline_preservation_absence':{'path':g2664['absence'],'sha256':g2664['pins'][g2664['absence']]},'intervening_jobs':[job],'fresh_root_absence':desc(absencepath),'proof_acceptance':False,'full_port_complete':False}
records.update({gatepath:gate,absencepath:absence,collectionpath:collection,outcomepath:outcome,rpath1:r1,rpath2:r2})
def gatecall(data=None,path=None):
    ns['Path']=FakeCanonicalPath
    try:return ns['root_scheduling_gate'](GateSnapshot(data),plan,gatepath if path is None else path,'a'*64,previous)
    finally:ns['Path']=realPath
good('FICTIONAL42729-passed-two-receipts126groups',gatecall)
for label,path,keys,value in [
 ('missing42729',gatepath,['intervening_jobs'],[]),('wrong-root',gatepath,['issuer'],'child'),('slot-unassigned',gatepath,['serial_slot_assigned'],False),('not-one-shot',gatepath,['one_shot'],False),('incomplete-jobs',gatepath,['all_intervening_jobs_listed'],False),
 ('wrong-plan',gatepath,['plan','sha256'],'0'*64),('wrong-launcher-path',gatepath,['launcher','path'],str(OLD)),('bad-launcher-sha',gatepath,['launcher','sha256'],'bad'),('wrong-recipe',gatepath,['recipe_sha256'],'0'*64),('wrong-concrete',gatepath,['concrete_recipe','sha256'],'0'*64),('wrong-command',gatepath,['command_argv'],[]),('wrong-resource',gatepath,['resource_contract'],{}),('wrong-request',gatepath,['expected_request_sha256'],'0'*64),('wrong-destination',gatepath,['destinations','build'],'/tmp/wrong'),('wrong-baseline',gatepath,['baseline_preservation_absence','sha256'],'0'*64),
 ('duplicate-job',gatepath,['intervening_jobs'],[job,job]),('bool-session',gatepath,['intervening_jobs',0,'session_id'],True),('pending-job',gatepath,['intervening_jobs',0,'exit_code'],None),('receipt-count-bool',gatepath,['intervening_jobs',0,'actual_command_count'],True),('receipt-count-low',gatepath,['intervening_jobs',0,'actual_command_count'],1),('receipt-omitted',gatepath,['intervening_jobs',0,'receipt_refs'],[desc(rpath1)]),('all-receipts-omitted',gatepath,['intervening_jobs',0,'receipt_refs'],[]),('completeness-not-attested',gatepath,['intervening_jobs',0,'all_command_receipts_listed'],False),('started-and-refusal',gatepath,['intervening_jobs',0,'root_precommand_diagnosis'],desc(diagpath)),('recorded-marked-unrecorded',gatepath,['intervening_jobs',0,'unrecorded_child_group_identity'],True),
 ('not-collected',collectionpath,['tool'],'exec_command'),('collection-session-mismatch',collectionpath,['arguments','session_id'],42730),('collection-output-mismatch',collectionpath,['tool_result','output'],'{}'),('collection-pending',collectionpath,['tool_result','exit_code'],None),('collection-no-chunk',collectionpath,['tool_result','chunk_id'],''),('collection-duration-bool',collectionpath,['tool_result','wall_time_seconds'],True),
 ('receipt-pending',rpath1,['exit_code'],None),('receipt-status',rpath1,['status'],'running'),('receipt-status-exit',rpath1,['exit_code'],1),('receipt-runner',rpath1,['runner_sha256'],'0'*64),('receipt-scope',rpath1,['scope'],'proof accepted'),('receipt-proof',rpath1,['proof_acceptance'],True),('receipt-outside-interval',rpath2,['finished_utc'],'2026-12-04T13:10:00Z'),
 ('absence-missing-later-group',absencepath,['leaders'],previous['leaders']+[r1['leader']]),('absence-empty',absencepath,['observations'],[]),('absence-raw',absencepath,['observations',0,'raw_stat'],'bad'),('absence-disappeared',absencepath,['disappeared'],[1]),('absence-errors',absencepath,['errors'],[{}]),('absence-before-terminal',absencepath,['started_utc'],'2026-12-04T10:00:00Z'),('gate-before-absence',gatepath,['issued_utc'],'2026-12-04T13:00:23Z'),('gate-proof',gatepath,['proof_acceptance'],True),
]:bad('gate-'+label,lambda path=path,keys=keys,value=value:gatecall(changed(path,keys,value)))
# Drop a receipt and its declared count: the exact fresh leader union still rejects it.
data=changed(gatepath,['intervening_jobs',0,'receipt_refs'],[desc(rpath1)]);data[gatepath]['intervening_jobs'][0]['actual_command_count']=1;bad('gate-receipt-and-count-omitted',lambda:gatecall(data))
# Later command failure is terminal scheduling evidence, never a proof acceptance.
data=copy.deepcopy(records);data[gatepath]['intervening_jobs'][0]['exit_code']=1;data[outcomepath]['outer_exit_code']=1;data[collectionpath]['tool_result']['exit_code']=1;data[collectionpath]['tool_result']['output']=json.dumps(data[outcomepath]);data[rpath2]['exit_code']=1;data[rpath2]['status']='command_failed'
good('FICTIONAL42729-failed-after-recorded-command126groups',lambda:gatecall(data))
# Honest precommand refusal: no invented receipt/leader, exact root diagnosis.
refusal=copy.deepcopy(records);rjob=refusal[gatepath]['intervening_jobs'][0];rjob.update(exit_code=1,receipt_refs=[],actual_command_count=0,unrecorded_child_group_identity=True,root_precommand_diagnosis=desc(diagpath));refusal[outcomepath]['outer_exit_code']=1;refusal[collectionpath]['tool_result']['exit_code']=1;refusal[collectionpath]['tool_result']['output']=json.dumps(refusal[outcomepath]);refusal[absencepath]['leaders']=previous['leaders'];refusal[absencepath]['groups']=sorted(v['pgrp']for v in previous['leaders']);refusal[diagpath]={'schema':'persistent_string_promotion_root_precommand_refusal_v1','issuer':'root','session_id':42729,'outer_collection':desc(collectionpath),'outer_outcome':desc(outcomepath),'launcher_pid':900001,'actual_commands_started':0,'actual_command_receipts':[],'child_group_identity':None,'precommand_refusal':True,'proof_acceptance':False,'full_port_complete':False}
good('FICTIONAL42729-precommand-refusal124groups-no-invented-receipt',lambda:gatecall(refusal))
for label,path,keys,value in [('diagnosis-missing',gatepath,['intervening_jobs',0,'root_precommand_diagnosis'],None),('wrong-issuer',diagpath,['issuer'],'child'),('wrong-session',diagpath,['session_id'],42730),('wrong-collection',diagpath,['outer_collection','sha256'],'0'*64),('wrong-outcome',diagpath,['outer_outcome','sha256'],'0'*64),('wrong-launcher',diagpath,['launcher_pid'],900003),('commands-started',diagpath,['actual_commands_started'],1),('bool-zero',diagpath,['actual_commands_started'],False),('receipt-present',diagpath,['actual_command_receipts'],[{}]),('identity-invented',diagpath,['child_group_identity'],{}),('not-refusal',diagpath,['precommand_refusal'],False),('proof-claim',diagpath,['proof_acceptance'],True),('claimed-count-one',gatepath,['intervening_jobs',0,'actual_command_count'],1)]:
    data=copy.deepcopy(refusal);target=data[path]
    for key in keys[:-1]:target=target[key]
    target[keys[-1]]=value;bad('precommand-'+label,lambda data=data:gatecall(data))
data=copy.deepcopy(refusal);data[gatepath]['intervening_jobs'][0]['exit_code']=0;data[outcomepath]['outer_exit_code']=0;data[collectionpath]['tool_result']['exit_code']=0;data[collectionpath]['tool_result']['output']=json.dumps(data[outcomepath]);bad('precommand-optimistic-success-with-no-receipts',lambda:gatecall(data))
for label in ('symlink_leaf','nonregular','hardlink','parent_nondir','parent_symlink','alias_leaf','alias_parent','snapshot_alias'):
    canonical_fault[label]=True;bad('canonical-'+label,gatecall);canonical_fault.clear()
for label,path in [('relative','relative/gate.json'),('outside','/tmp/gate.json'),('directory',str(C/'evidence')),('normalization',str(E)+'/FICTIONAL-ONLY/../root-gate.json'),('double-slash',str(E)+'//FICTIONAL-ONLY/root-gate.json'),('Path-object',Path(gatepath))]:bad('canonical-'+label,lambda path=path:gatecall(path=path))
for label,pid,group in [('newgroup1',900010,900000),('newgroup2',900011,900002),('later-launcher',900001,900001),('old-launcher',previous['required_absent_pids'][0],888888)]:
    data=copy.deepcopy(records);entry=FakeEntry(pid,group);data[absencepath]['observations'].append(ns['parse_proc_stat'](entry.raw,pid));bad('gate-live-'+label,lambda data=data:gatecall(data))

# A later collected job after42729 must contribute its own receipt and group.
second=copy.deepcopy(records);c2=fakebase+'/collection-later.json';o2=fakebase+'/outcome-later.json';rr2=fakebase+'/receipt-later.json'
second[o2]=copy.deepcopy(outcome);second[o2].update(started_utc='2026-12-04T13:01:00Z',finished_utc='2026-12-04T13:01:20Z')
second[c2]=copy.deepcopy(collection);second[c2].update(session_id=42800,arguments={'session_id':42800},recorded_utc='2026-12-04T13:01:21Z');second[c2]['tool_result']['output']=json.dumps(second[o2])
second[rr2]=later_receipt(900004,'2026-12-04T13:01:01Z','2026-12-04T13:01:19Z');job2=copy.deepcopy(job);job2.update(session_id=42800,collection=desc(c2),outcome=desc(o2),receipt_refs=[desc(rr2)],actual_command_count=1,launcher_pid=900005)
second[gatepath]['intervening_jobs'].append(job2);second[gatepath]['issued_utc']='2026-12-04T13:01:24Z';second[absencepath].update(started_utc='2026-12-04T13:01:22Z',finished_utc='2026-12-04T13:01:23Z');second[absencepath]['leaders'].append(second[rr2]['leader']);second[absencepath]['groups']=sorted(r['pgrp']for r in second[absencepath]['leaders'])
good('FICTIONAL42729-plus-later-collected-job127groups',lambda:gatecall(second))
for label,path,keys,value in [('job-omitted',gatepath,['intervening_jobs'],[job]),('later-receipt-omitted',gatepath,['intervening_jobs',1,'receipt_refs'],[]),('later-pending',c2,['tool_result','exit_code'],None),('later-overlap',o2,['started_utc'],'2026-12-04T13:00:01Z'),('latest-scan-too-early',absencepath,['started_utc'],'2026-12-04T13:00:23Z'),('later-group-missing',absencepath,['leaders'],absence['leaders']),('required42729-omitted',gatepath,['intervening_jobs'],[job2])]:
    data=copy.deepcopy(second);target=data[path]
    for key in keys[:-1]:target=target[key]
    target[keys[-1]]=value;bad('later-job-'+label,lambda data=data:gatecall(data))

# Exact inherited predicate ASTs and exact reviewed canonical helper.
f5={n.name:n for n in ast.parse((C/'evidence/launch-persistent-string-promotion-actual-v5.py').read_text()).body if isinstance(n,ast.FunctionDef)};f6={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
unchanged=[name for name in f5 if name not in ('predecessors','verify_recipe','root_scheduling_gate','preflight','main')]
for name in unchanged:assert ast.dump(f5[name],include_attributes=False)==ast.dump(f6[name],include_attributes=False),name
node=copy.deepcopy(f6['historical_predecessors']);node.name='predecessors';assert ast.dump(node,include_attributes=False)==ast.dump(f5['predecessors'],include_attributes=False)
hol=ast.parse((C/'evidence/launch-hol-remaining100-actual-v6.py').read_text());canonical=next(n for n in hol.body if isinstance(n,ast.FunctionDef) and n.name=='canonical_gate_path');assert ast.dump(canonical,include_attributes=False)==ast.dump(f6['canonical_gate_path'],include_attributes=False)
assert "parser.add_argument('--root-scheduling-gate',required=True)" in P.read_text()
assert P.read_text().index('bindings=snapshot.finish()')<P.read_text().index("scan=scan_groups(gate['leaders'])")
assert "'failed_group_scan':getattr(error,'scan_report',None)" in P.read_text()
assert all(plan[key]is False for key in ('authorized','ready','actual_job_started','actual_preflight','proof_acceptance','full_port_complete'))
assert plan['launcher_argv_template'][1:4]==['-I','-B','-c'] and plan['launcher_argv_template'][4]=={'requires':'root_reviewed_preimport_guard_program'}
assert plan['preimport_root_guard_required']is True and plan['preimport_root_guard_contract']['actual_guard_program']is None
assert plan['root_gate_contract']['known_HOL_session_outcome']is None and plan['root_gate_contract']['root_gate_path']is None and plan['root_gate_contract']['root_gate_sha256']is None
oldrecipe=read(C/'persistent-string-promotion-root-launch-plan-v1.json');recipe=records[plan['recipe']['path']];assert ns['same_json'](oldrecipe['expected_request']['resource_contract'],recipe['resource_contract']);assert oldrecipe['partial_certificate_sha256']==plan['partial_certificate_sha256']
record={'schema':'persistent_string_promotion_outer_v6_pure_tests_v3','source_sha256':sha(P),'plan_sha256':sha(PLAN),'harness_sha256':sha(Path(__file__)),'positive_count':sum(v.get('accepted',False)for v in cases),'negative_count':sum(v.get('rejected',False)for v in cases),'cases':cases,'inherited_predicates_exact_AST':unchanged+['predecessors renamed historical_predecessors'],'canonical_helper_exact_HOL_V6_AST':True,'baseline_groups':124,'baseline_raw_rows':189,'prior_historical_raw_rows':1208,'required_collected_HOL_session':42729,'future_outcome_fixtures_are_fictional_only':True,'root_precommand_zero_receipt_form_tested':True,'actual_launcher_or_preflight_or_guard_invoked':False,'actual_process_prefix_build_toolchain_archive_or_lock_read':False,'proof_acceptance':False,'full_port_complete':False}
with Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-launcher-independent-v6/author-suite-rerun.json').open('x')as out:json.dump(record,out,indent=2,sort_keys=True);out.write('\n')
print(json.dumps({key:record[key]for key in ('positive_count','negative_count','source_sha256','plan_sha256')},sort_keys=True))

PEER_OUT='/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-launcher-independent-v6'

# Independent extra probes; all objects below remain fictional.
extra_cases=[]
def peer_reject(label,data):
    before=len(cases);bad(label,lambda:gatecall(data));extra_cases.append(cases[-1]);assert len(cases)==before+1
data=copy.deepcopy(records);data[gatepath]['intervening_jobs'][0]['receipt_refs']=[desc(rpath1),desc(rpath1)]
peer_reject('peer-duplicate-receipt-identity',data)
data=copy.deepcopy(records);data[rpath2]['leader']=copy.deepcopy(data[rpath1]['leader'])
peer_reject('peer-aliased-receipt-leader',data)
data=copy.deepcopy(records);data[absencepath]['observations']*=2
peer_reject('peer-duplicate-raw-observation',data)
data=copy.deepcopy(records);data[collectionpath]['tool_result']['wall_time_seconds']=float('nan')
peer_reject('peer-nonfinite-duration',data)
data=copy.deepcopy(records);data[collectionpath]['tool_result']['output']='{"outer_exit_code":0,"outer_exit_code":0}'
peer_reject('peer-duplicate-terminal-JSON-key',data)
data=copy.deepcopy(records);data[rpath1]['exit_code']=-9;data[rpath1]['status']='resource_stopped'
peer_reject('peer-negative-signal-receipt-fails-closed',data)
data=copy.deepcopy(second);data[gatepath]['intervening_jobs'].reverse()
peer_reject('peer-reversed-serial-jobs',data)
data=copy.deepcopy(second);data[c2]['recorded_utc']='2026-12-04T13:01:25Z'
peer_reject('peer-final-absence-before-latest-collection',data)
data=copy.deepcopy(second);data[gatepath]['intervening_jobs'][1]['receipt_refs']=[desc(rpath1)]
peer_reject('peer-receipt-reused-across-jobs',data)
assert gatecall(refusal)['intervening_sessions']==[42729]
# This generic fictional branch was valid when outcome was unknown. It is
# explicitly inapplicable to actual42729 after root observed its first8 commands.
activation={'schema':'persistent_string_promotion_outer_v6_peer_activation_conditions_v1',
    'known_eight_lower_bound':{'path':str(C/'evidence/hol-remaining100-actual-launch-v6/root-known-command-lower-bound-v1.json'),'sha256':'24e7d85d0f4759ea1f70133e1431f6a523d46f34a259e093f30456fe62c97cc6'},
    'actual42729_zero_command_branch_forbidden':True,'all_eight_exact_receipts_and_every_later_receipt_required':True,
    'exact_collected_terminal_and_all_later_jobs_required':True,'external_guard_source_review_and_exact_buffer_execution_required':True,
    'canonical_fresh_destinations_and_actual_runtime_revalidation_required':True,
    'source_review_does_not_authorize_activation':True,'proof_acceptance':False,'full_port_complete':False}
with Path(PEER_OUT+'/activation-conditions.json').open('x')as f:json.dump(activation,f,indent=2,sort_keys=True);f.write('\n')
with Path(PEER_OUT+'/independent-extra-cases.json').open('x')as f:json.dump({'cases':extra_cases,'negative_count':len(extra_cases),'generic_zero_branch_characterized_not_actual_authorized':True,'actual_reads_or_execution':False,'proof_acceptance':False,'full_port_complete':False},f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'independent_negative_cases':len(extra_cases),'activation_conditions_required':True}))
