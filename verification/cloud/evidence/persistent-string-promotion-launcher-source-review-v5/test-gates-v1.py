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
E = C / 'evidence/persistent-string-promotion-launcher-source-review-v5'
E4 = C / 'evidence/persistent-string-promotion-launcher-source-review-v4'
P = C / 'evidence/launch-persistent-string-promotion-actual-v5.py'
OLD = C / 'evidence/launch-hol-remaining100-actual-v3.py'
PLAN = C / 'persistent-string-promotion-launcher-candidate-v5.json'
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
          ROOT=C.parent.parent, BUILD=Path('/workspace/.proof-native/linux-persistent-string-promotion-v3'), RUNNER_SHA='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6', re=re, hashlib=hashlib, contract=SimpleNamespace(RUNNER_SHA='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'))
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


ns.update(CLOUD=C,PLAN=PLAN,PLAN_SHA=sha(PLAN),__file__=str(P),LOG=Path('/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v3.log'),OUT=C/'evidence/persistent-string-promotion-actual-launch-v3')
fixture_paths_v2=read(E/'fixture-paths.json')
v2=plan['predecessors']['promotion694v2']
for path,digest in v2['failure_control_sha256'].items():
    local=Path(path) if str(path).startswith(str(C)) else Path(fixture_paths_v2[path])
    assert str(local).startswith(str(C)),str(local)
    assert sha(local)==digest,str(local)
    if path.endswith('.json'): records[path]=read(local)
for name in ('preservation_collection','metadata_copy_manifest'):
    d=v2[name];assert sha(Path(d['path']))==d['sha256'];records[d['path']]=read(Path(d['path']))
for name in ('hol18897','prefix28530','audit38403'):
    g=plan['predecessors'][name]
    for path,digest in g['pins'].items():
        local=Path(path);assert str(local).startswith(str(C));assert sha(local)==digest,str(local)
        if path.endswith('.json'):records[path]=read(local)
cases=[]
def good(label, fn):
    value=fn();cases.append({'case':label,'accepted':True});return value
baselines={}
for label,fn in [('native','failed_native'),('promotion694','failed_promotion'),('prefix1713','failed_prefix'),('promotion694v2','failed_promotion_v2')]:
    baselines[label]=good(label,lambda label=label,fn=fn:ns[fn](FakeSnapshot(),plan['predecessors'][label]))
good('preservation63652',lambda:ns['preserved_v2'](FakeSnapshot(),v2))
previous=good('all-collected-boundaries81',lambda:ns['predecessors'](FakeSnapshot(),plan))
good('exact-V3-recipe',lambda:ns['verify_recipe'](FakeSnapshot(),plan))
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

# Entirely fictional FUTURE root-gate fixtures; they are never scheduling evidence.
fakebase=str(E/'FICTIONAL-ONLY')
gatepath=fakebase+'/root-gate.json';absencepath=fakebase+'/root-absence.json';collectionpath=fakebase+'/collection53314.json';outcomepath=fakebase+'/outcome53314.json';receiptpath=fakebase+'/receipt53314.json'
desc=lambda path:{'path':path,'sha256':'a'*64}
fakereceipt=copy.deepcopy(records[plan['predecessors']['audit38403']['receipt']]);fakereceipt['leader']['pid']=900000;fakereceipt['leader']['pgrp']=900000;fakereceipt['started_utc']='2026-12-04T11:00:01Z';fakereceipt['finished_utc']='2026-12-04T11:01:00Z'
fakeoutcome={'schema':'FICTIONAL_outer_terminal','started_utc':'2026-12-04T11:00:00Z','finished_utc':'2026-12-04T11:01:01Z','outer_exit_code':0,'proof_acceptance':False,'full_port_complete':False}
fakecollection={'schema':'FICTIONAL_collection','session_id':53314,'arguments':{'session_id':53314},'tool':'write_stdin','tool_result':{'exit_code':0,'chunk_id':'fictional','wall_time_seconds':1.0,'output':json.dumps(fakeoutcome)},'recorded_utc':'2026-12-04T11:01:02Z','proof_acceptance':False,'full_port_complete':False}
fakeabsence=copy.deepcopy(records[plan['predecessors']['audit38403']['absence']]);fakeabsence.update(schema='persistent_string_promotion_root_one_shot_absence_v1',started_utc='2026-12-04T11:02:00Z',finished_utc='2026-12-04T11:02:01Z',leaders=previous['leaders']+[fakereceipt['leader']]);fakeabsence['groups']=sorted(r['pgrp'] for r in fakeabsence['leaders'])
fakejob={'session_id':53314,'collection':desc(collectionpath),'outcome':desc(outcomepath),'collection_schema':fakecollection['schema'],'outcome_schema':fakeoutcome['schema'],'exit_code':0,'receipt_refs':[desc(receiptpath)],'unrecorded_child_group_identity':False,'launcher_pid':900001,'all_command_receipts_listed':True}
fakegate={'schema':'persistent_string_promotion_root_one_shot_schedule_v1','issuer':'root','one_shot':True,'serial_slot_assigned':True,'all_intervening_jobs_listed':True,'issued_utc':'2026-12-04T11:02:02Z','plan':{'path':str(PLAN),'sha256':sha(PLAN)},'launcher':{'path':str(P),'sha256':sha(P)},'recipe_sha256':plan['recipe']['sha256'],'expected_request_sha256':plan['expected_request_sha256'],'destinations':{'build':str(ns['BUILD']),'log':str(ns['LOG']),'outer_evidence':str(ns['OUT'])},'baseline_audit_absence':{'path':plan['predecessors']['audit38403']['absence'],'sha256':plan['predecessors']['audit38403']['pins'][plan['predecessors']['audit38403']['absence']]},'intervening_jobs':[fakejob],'fresh_root_absence':desc(absencepath),'proof_acceptance':False,'full_port_complete':False}
records.update({gatepath:fakegate,absencepath:fakeabsence,collectionpath:fakecollection,outcomepath:fakeoutcome,receiptpath:fakereceipt})
def gatecall(data=None):return ns['root_scheduling_gate'](FakeSnapshot(data),plan,gatepath,'a'*64,previous)
good('FICTIONAL-collected53314-root-gate82',gatecall)
for label,path,keys,value in [
 ('missing-known53314',gatepath,['intervening_jobs'],[]),('wrong-issuer',gatepath,['issuer'],'child'),('slot-unassigned',gatepath,['serial_slot_assigned'],False),
 ('automatic-gate',gatepath,['one_shot'],False),('incomplete-jobs',gatepath,['all_intervening_jobs_listed'],False),('wrong-plan',gatepath,['plan','sha256'],'0'*64),
 ('wrong-launcher-path',gatepath,['launcher','path'],str(OLD)),('wrong-launcher-sha-format',gatepath,['launcher','sha256'],'bad'),('wrong-recipe',gatepath,['recipe_sha256'],'0'*64),
 ('wrong-request',gatepath,['expected_request_sha256'],'0'*64),('wrong-build',gatepath,['destinations','build'],'/tmp/fake'),('wrong-baseline',gatepath,['baseline_audit_absence','sha256'],'0'*64),
 ('duplicate-session',gatepath,['intervening_jobs'],[fakejob,fakejob]),('boolean-session',gatepath,['intervening_jobs',0,'session_id'],True),
 ('unknown-knownsession',gatepath,['intervening_jobs',0,'session_id'],53315),('later-pending',gatepath,['intervening_jobs',0,'exit_code'],None),
 ('incomplete-receipts',gatepath,['intervening_jobs',0,'all_command_receipts_listed'],False),('missing-receipt',gatepath,['intervening_jobs',0,'receipt_refs'],[]),
 ('invented-unrecorded',gatepath,['intervening_jobs',0,'unrecorded_child_group_identity'],True),('relative-descriptor',gatepath,['intervening_jobs',0,'collection','path'],'relative'),
 ('bad-descriptor-sha',gatepath,['intervening_jobs',0,'collection','sha256'],'bad'),('not-collected',collectionpath,['tool'],'exec_command'),
 ('wrong-collected-session',collectionpath,['arguments','session_id'],53315),('wrong-collected-output',collectionpath,['tool_result','output'],'{}'),
 ('pending-terminal',collectionpath,['tool_result','exit_code'],None),('no-terminal-chunk',collectionpath,['tool_result','chunk_id'],''),('invalid-duration',collectionpath,['tool_result','wall_time_seconds'],True),
 ('receipt-no-terminal',receiptpath,['exit_code'],None),('receipt-wrong-status',receiptpath,['status'],'running'),('receipt-status-exit',receiptpath,['exit_code'],1),
 ('receipt-wrong-time',receiptpath,['finished_utc'],'2026-12-04T11:05:00Z'),('receipt-proof-claim',receiptpath,['proof_acceptance'],True),
 ('root-absence-drop-group',absencepath,['leaders'],previous['leaders']),('root-absence-empty',absencepath,['observations'],[]),('root-absence-raw',absencepath,['observations',0,'raw_stat'],'bad'),
 ('root-absence-errors',absencepath,['errors'],[{}]),('root-absence-disappeared',absencepath,['disappeared'],[1]),('root-absence-early',absencepath,['started_utc'],'2026-12-04T10:00:00Z'),
 ('root-issued-before-scan',gatepath,['issued_utc'],'2026-12-04T11:01:59Z'),('root-proof-claim',gatepath,['proof_acceptance'],True),
]:bad('root-gate-'+label,lambda path=path,keys=keys,value=value:gatecall(changed(path,keys,value)))
bad('root-gate-unpinned',lambda:ns['root_scheduling_gate'](FakeSnapshot(),plan,gatepath,'',previous))
bad('root-gate-outside-evidence',lambda:ns['root_scheduling_gate'](FakeSnapshot(),plan,'/tmp/gate.json','a'*64,previous))
# A later explicitly collected failure is also a terminal scheduling boundary.
data=copy.deepcopy(records);data[gatepath]['intervening_jobs'][0]['exit_code']=1;data[outcomepath]['outer_exit_code']=1;data[collectionpath]['tool_result']['exit_code']=1;data[collectionpath]['tool_result']['output']=json.dumps(data[outcomepath]);data[receiptpath]['exit_code']=1;data[receiptpath]['status']='command_failed'
good('FICTIONAL-collected53314-failure-gate82',lambda:gatecall(data))
# Hidden group/raw and hidden launcher PID cases use coherent raw stat edits.
for label,pid,group in [('latest-group',900010,900000),('later-launcher',900001,900001),('HOL-launcher',previous['required_absent_pids'][0],888888)]:
    data=copy.deepcopy(records);entry=FakeEntry(pid,group);row=ns['parse_proc_stat'](entry.raw,pid);data[absencepath]['observations'].append(row)
    bad('root-gate-live-'+label,lambda data=data:gatecall(data))

# All unchanged V4 predicate bodies remain exactly identical (including raw parser).
t4=ast.parse((C/'evidence/launch-persistent-string-promotion-actual-v4.py').read_text());f4={n.name:n for n in t4.body if isinstance(n,ast.FunctionDef)};f5={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
unchanged=['load_helpers','parse_proc_stat','validate_leader','validate_absence','scan_groups','prefix_timestamp','failed_prefix','optimization_guard','require','integer','utc','timestamp','fresh','save','failed_native','failed_promotion']
for name in unchanged:assert ast.dump(f4[name],include_attributes=False)==ast.dump(f5[name],include_attributes=False),name
n=copy.deepcopy(f5['legacy_predecessors']);n.name='predecessors';assert ast.dump(f4['predecessors'],include_attributes=False)==ast.dump(n,include_attributes=False)
assert P.read_text().index('bindings=snapshot.finish()')<P.read_text().index("scan=scan_groups(gate['leaders'])")
assert "'failed_group_scan':getattr(error,'scan_report',None)" in P.read_text()
for key in ('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP'):assert key in ast.get_source_segment(P.read_text(),f5['preflight'])
for key in ('--root-scheduling-gate','--root-scheduling-gate-sha256'):assert key in ast.get_source_segment(P.read_text(),f5['main'])
oldrecipe=read(C/'persistent-string-promotion-root-launch-plan-v1.json');recipe=records[plan['recipe']['path']]
assert ns['same_json'](oldrecipe['expected_request']['resource_contract'],recipe['resource_contract'])
assert [(i,a,b) for i,(a,b) in enumerate(zip(oldrecipe['command_argv'],recipe['command_argv'])) if a!=b]==[(i,oldrecipe['command_argv'][i],recipe['command_argv'][i]) for i in (7,9,15)]
assert plan['partial_certificate_sha256']==oldrecipe['partial_certificate_sha256']
for flag in ('authorized','ready','actual_job_started','actual_preflight','proof_acceptance','full_port_complete'):assert plan[flag] is False
assert plan['root_gate_contract']['future_path'] is None and plan['root_gate_contract']['future_sha256'] is None and plan['root_gate_contract']['known_running_session_terminal_evidence'] is None
record={'schema':'persistent_string_promotion_outer_v5_pure_tests_v1','source_sha256':sha(P),'plan_sha256':sha(PLAN),'harness_sha256':sha(Path(__file__)),'positive_count':sum(c.get('accepted',False) for c in cases),'negative_count':sum(c.get('rejected',False) for c in cases),'cases':cases,'unchanged_V4_predicates':unchanged+['predecessors renamed legacy_predecessors'],'retained_baseline_groups':81,'historical_raw_observations_checked':501+174+174+178+181,'root_gate_positive_fixtures':'fictional terminal outcomes only; not evidence or authorization','mandatory_known_intervening_session':53314,'actual_launcher_import_or_execution':False,'actual_preflight':False,'live_proc_build_prefix_object_read':False,'proof_tools_or_lock':False,'proof_acceptance':False,'full_port_complete':False}
with (E/'pure-tests-v1.json').open('x') as out:json.dump(record,out,indent=2,sort_keys=True);out.write('\n')
print(json.dumps({key:record[key] for key in ('positive_count','negative_count','source_sha256','plan_sha256')},sort_keys=True))
