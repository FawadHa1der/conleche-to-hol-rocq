"""Source-only fictional tests. Never read runtime metadata or invoke validate()."""
import ast
import base64
import copy
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE / 'validate-retained-terminal.py'
GUARD = HERE.parent / 'guard-hol-remaining100-completed-audit-v3.py'
source = SOURCE.read_bytes()
ns = {'__name__': '_fictional_post_validator', '__file__': str(SOURCE)}
exec(compile(source, str(SOURCE), 'exec'), ns)
checks = []
def check(name, good, call):
    try:
        call()
    except Exception as error:
        if good:
            raise AssertionError(name + ': ' + str(error)) from error
        checks.append({'name': name, 'expected': 'refused', 'passed': True})
    else:
        if not good:
            raise AssertionError(name + ': accepted negative fixture')
        checks.append({'name': name, 'expected': 'accepted', 'passed': True})

def mutate(value, action):
    value = copy.deepcopy(value)
    action(value)
    return value

for raw in [b'{"x":1,"x":2}', b'NaN', b'Infinity', b'-Infinity', b'1e999', b'{"x":1e999}']:
    check('strict JSON ' + raw.decode(), False, lambda raw=raw: ns['strict_json'](raw))
check('ordinary strict JSON', True, lambda: ns['strict_json'](b'{"x":1.5}'))
for value in [True, -1, 1.0, '1', None]:
    check('integer refusal ' + repr(value), False, lambda value=value: ns['integer'](value))

argv = ['/fictional/python', '-I', '-B', '-c', 'print("fixture")']
outcome = {'fictional_fixture': True, 'runner_exit_code': 0}
output = ns['canon'](outcome) + '\n'
def result(text, terminal=False):
    return {'chunk_id': 'fictional-chunk', 'wall_time_seconds': 0.1, 'original_token_count': 10,
            'output': text, **({'exit_code': 0} if terminal else {'session_id': 999})}
start = {'tool': 'exec_command', 'arguments': {'cmd': ns['shlex'].join(argv), 'workdir': ns['ROOT'],
          'max_output_tokens': 16000, 'yield_time_ms': 1000}, 'tool_result': result(output[:5])}
poll = {'tool': 'write_stdin', 'arguments': {'session_id': 999, 'chars': '', 'yield_time_ms': 1000,
        'max_output_tokens': 16000}, 'tool_result': result(output[5:], True), 'recorded_utc': '2030-01-01T00:00:02Z'}
collection = {'schema': 'hol_remaining100_completed_audit_actual_tool_terminal_collection_v1',
    'recorded_utc': '2030-01-01T00:00:03Z', 'session_id': 999, 'tool': poll['tool'],
    'arguments': poll['arguments'], 'tool_result': poll['tool_result'], 'start': start, 'collections': [poll],
    'direct_tool_terminal_collected': True, 'proof_acceptance': False, 'full_port_complete': False}
check('complete session concatenation', True, lambda: ns['validate_collection'](collection, argv, outcome))
direct = copy.deepcopy(collection)
direct['start']['tool_result'] = result(output, True)
direct.update(session_id=None, collections=[], tool='exec_command', arguments=direct['start']['arguments'],
              tool_result=direct['start']['tool_result'])
check('direct exec terminal lane', True, lambda: ns['validate_collection'](direct, argv, outcome))
mutations = {
 'invented terminal': lambda x: x.update(direct_tool_terminal_collected=False),
 'old session substitution': lambda x: x.update(session_id=42729),
 'unlisted field': lambda x: x.update(extra=True),
 'omitted poll': lambda x: x.update(collections=[]),
 'duplicate poll': lambda x: x['collections'].append(copy.deepcopy(x['collections'][0])),
 'wrong cwd': lambda x: x['start']['arguments'].update(workdir='/fictional'),
 'shell wrapper': lambda x: x['start']['arguments'].update(cmd='bash -c ' + x['start']['arguments']['cmd']),
 'tty': lambda x: x['start']['arguments'].update(tty=True),
 'new argv': lambda x: x['start']['arguments'].update(cmd='echo zero'),
 'negative token limit': lambda x: x['start']['arguments'].update(max_output_tokens=-1),
 'false zero': lambda x: x['tool_result'].update(exit_code=False),
 'nonzero terminal': lambda x: x['tool_result'].update(exit_code=1),
 'missing terminal': lambda x: x['tool_result'].pop('exit_code'),
 'retained running session': lambda x: x['tool_result'].update(session_id=999),
 'unknown tool field': lambda x: x['tool_result'].update(error='no'),
 'infinite seconds': lambda x: x['tool_result'].update(wall_time_seconds=float('inf')),
 'missing chunk': lambda x: x['tool_result'].update(chunk_id=''),
 'missing original count': lambda x: x['tool_result'].pop('original_token_count'),
 'truncated output': lambda x: x['tool_result'].update(output='[truncated]'),
 'extra stdout': lambda x: x['tool_result'].update(output=x['tool_result']['output'] + 'extra'),
 'changed stdout': lambda x: x['tool_result'].update(output='{}\n'),
 'poll session differs': lambda x: x['arguments'].update(session_id=998),
 'poll input characters': lambda x: x['arguments'].update(chars='exit'),
 'collection before poll': lambda x: x.update(recorded_utc='2030-01-01T00:00:01Z'),
 'proof flag': lambda x: x.update(proof_acceptance=True),
 'port flag': lambda x: x.update(full_port_complete=True),
}
for name, action in mutations.items():
    value = mutate(collection, action)
    check(name, False, lambda value=value: ns['validate_collection'](value, argv, outcome))

pure = ns['guard_functions'](GUARD.read_bytes())
check('checked pure guard extraction', True, lambda: pure['missing_collection_timestamp']('2026-12-10 13:53:49 UTC'))
check('changed guard extraction', False, lambda: ns['guard_functions'](GUARD.read_bytes() + b'\n'))
check('pure guard excludes runtime names', True, lambda: ns['require'](not ({'main','scan_groups','regular_bytes','os','sys','subprocess'} & set(pure)), 'runtime import'))

h = 'a' * 64
frame = {'selected_toolchain_frame_sha256': 'b' * 64, 'selected_toolchain_installation_inventory_sha256': 'c' * 64}
ledger = {'terms': {'AXIOM': [None] * 3, 'DEFINITION': [None] * 1557, 'REWRITE': [None] * 34},
    'state': {'fictional_registry': ['a', 'b']}, 'new_definitions_observed': 2,
    'prior_audit_lines_sha256': 'd' * 64, 'prior_audit_line_count': 243}
refs = {'producer_result': {'path': '/fictional/result', 'sha256': h},
        'producer_ledger': {'path': '/fictional/ledger', 'sha256': 'e' * 64}}
receipts = [{'path': '/fictional/receipt' + str(i), 'sha256': hashlib.sha256(str(i).encode()).hexdigest()} for i in range(106)]
report = {'status': 'actual_remaining100_exact516_exports_and_strict_chain_verified', 'scope': ns['SCOPE'],
    'new_source_count':100,'prospective_math_prefix_replayed':342,'new_command_count':106,'exact_closed_exports':516,
    'result_sha256':h,'ledger_sha256':'e'*64,'producer_sha256':ns['PRODUCER_SHA'], 'reviewer_sha256':ns['AUDITOR_SHA'],
    'plan_sha256':ns['PLAN_SHA'],'state_counts':{k:len(v) for k,v in ledger['terms'].items()},
    'registry_counts':{'fictional_registry':2},'new_definitions_observed':2,'prior242_audit_lines_sha256':'d'*64,
    'prior242_audit_line_count':243,'all_new_receipt_hashes':[r['sha256'] for r in receipts],**frame,
    'runtime_scope':'Pinned exact env -i/OCaml/preprocessor command chain and recorded process-group samples; not independent tracing of every exec, unsampled peak, or resource reservation.',
    'source_scope':'100 unchanged selected sources; first96 filtered historical opens, last4 historical implicit/literal opens. No old CMI/CMO reuse for the100 new sources.',
    'full_port_complete':False,'port_proof_acceptance':False,'historical_registry446_or_stage2_acceptance':False,
    'terminal_observations':{'files_sha256':h,'paths_sha256':h,'trees_sha256':h,'file_count':1,'path_count':1,'tree_count':1,'scope':ns['SNAPSHOT_SCOPE']},
    'prior_chain':{'accepted_command_count':242,'resource_samples':300,**frame},
    'new_resource_samples':106,'minimum_effective_headroom_bytes':9*2**30,'maximum_sampled_group_rss_bytes':100,'runtime_seconds':1.5}
def finite(value):
    ns['require'](type(value) in (int,float) and ns['math'].isfinite(value) and value >= 0, 'finite seconds')
def vr(value):
    ns['validate_report'](value, ledger, {'toolchain_frame':frame}, refs, receipts, finite,
        {k:report[k] for k in ('new_resource_samples','maximum_sampled_group_rss_bytes','minimum_effective_headroom_bytes','runtime_seconds')})
check('all30 full report fields', True, lambda: vr(report))
for key in ns['REPORT_KEYS']:
    check('missing report field ' + key, False, lambda key=key: vr(mutate(report, lambda x: x.pop(key))))
for key in ('status','scope','new_source_count','prospective_math_prefix_replayed','new_command_count','exact_closed_exports',
            'result_sha256','ledger_sha256','producer_sha256','reviewer_sha256','plan_sha256','state_counts','registry_counts',
            'new_definitions_observed','prior242_audit_lines_sha256','prior242_audit_line_count','all_new_receipt_hashes',
            'runtime_scope','source_scope','selected_toolchain_frame_sha256','selected_toolchain_installation_inventory_sha256'):
    check('changed report binding ' + key, False, lambda key=key: vr(mutate(report, lambda x: x.update({key:None}))))
for key in ('full_port_complete','port_proof_acceptance','historical_registry446_or_stage2_acceptance'):
    check('report acceptance '+key, False, lambda key=key: vr(mutate(report, lambda x:x.update({key:True}))))
for name,action in {
 'receipt order':lambda x:x['all_new_receipt_hashes'].reverse(),
 'receipt truncation':lambda x:x['all_new_receipt_hashes'].pop(),
 'summary only':lambda x:[x.pop(k) for k in list(x) if k not in ('status','new_command_count','exact_closed_exports','state_counts','runtime_seconds')],
 'snapshot scope':lambda x:x['terminal_observations'].update(scope='atomic'),
 'snapshot digest':lambda x:x['terminal_observations'].update(files_sha256='bad'),
 'snapshot count boolean':lambda x:x['terminal_observations'].update(file_count=True),
 'prior frame':lambda x:x['prior_chain'].update(selected_toolchain_frame_sha256='0'*64),
 'prior command count':lambda x:x['prior_chain'].update(accepted_command_count=0),
 'negative samples':lambda x:x.update(new_resource_samples=-1),
 'changed positive samples':lambda x:x.update(new_resource_samples=107),
 'changed positive RSS':lambda x:x.update(maximum_sampled_group_rss_bytes=101),
 'changed positive headroom':lambda x:x.update(minimum_effective_headroom_bytes=10*2**30),
 'changed positive runtime':lambda x:x.update(runtime_seconds=1.6),
 'nonfinite runtime':lambda x:x.update(runtime_seconds=float('inf')),
 'report extra key':lambda x:x.update(extra=True),
}.items():
    check(name,False,lambda action=action:vr(mutate(report,action)))

# Structural guards: no imported source main/OS and no I/O call in validator source.
tree=ast.parse(source)
imports={n.names[0].name for n in tree.body if isinstance(n,ast.Import)}
check('bounded safe imports',True,lambda:ns['require'](imports <= {'ast','base64','datetime','hashlib','json','math','re','shlex'},'unsafe import'))
for forbidden in ('open','read_bytes','read_text','write_text','write_bytes','Popen','run','system','lstat','resolve','iterdir'):
    check('no runtime call '+forbidden, True, lambda forbidden=forbidden:ns['require'](not any(isinstance(n,ast.Call) and
        ((isinstance(n.func,ast.Name) and n.func.id==forbidden) or (isinstance(n.func,ast.Attribute) and n.func.attr==forbidden))
        for n in ast.walk(tree)), 'runtime call'))
check('no actual main dispatch',True,lambda:ns['require'](not any(isinstance(n,ast.If) for n in tree.body),'main dispatch'))
# V2 exact admission map and legitimate zero-tree guard snapshot fixtures.
inputs = {'/fictional/activation.json':'a'*64, '/fictional/guard.py':'b'*64}
guard_summary = {'files_sha256':hashlib.sha256(ns['canon'](inputs).encode()).hexdigest(),
 'paths_sha256':'c'*64,'trees_sha256':hashlib.sha256(b'{}').hexdigest(),
 'file_count':2,'path_count':4,'tree_count':0,'scope':ns['SNAPSHOT_SCOPE']}
admitted = {'input_pins':copy.deepcopy(inputs),'terminal_input_observations':guard_summary}
concrete_inputs={**inputs,'/fictional/extra-runner-only':'d'*64}
check('V2 exact guard map with runner superset',True,lambda:ns['validate_guard_inputs'](admitted,inputs,concrete_inputs))
for name,action in {
 'empty admission map':lambda x:x.update(input_pins={}),
 'truncated admission map':lambda x:x['input_pins'].pop('/fictional/activation.json'),
 'extra admission map':lambda x:x['input_pins'].update({'/fictional/extra':'d'*64}),
 'changed admission digest':lambda x:x['input_pins'].update({'/fictional/guard.py':'e'*64}),
 'wrong guard file count':lambda x:x['terminal_input_observations'].update(file_count=1),
 'boolean guard file count':lambda x:x['terminal_input_observations'].update(file_count=True),
 'wrong guard file digest':lambda x:x['terminal_input_observations'].update(files_sha256='f'*64),
 'positive guard tree count':lambda x:x['terminal_input_observations'].update(tree_count=1),
 'boolean guard tree count':lambda x:x['terminal_input_observations'].update(tree_count=False),
 'wrong empty tree digest':lambda x:x['terminal_input_observations'].update(trees_sha256='f'*64),
}.items():
 check(name,False,lambda action=action:ns['validate_guard_inputs'](mutate(admitted,action),inputs,concrete_inputs))
check('guard map omitted from runner',False,lambda:ns['validate_guard_inputs'](admitted,inputs,{}))
check('auditor report cannot have zero trees',False,lambda:vr(mutate(report,lambda x:x['terminal_observations'].update(tree_count=0))))
class FictionalRetained:
 def file(self,path,expected=None):
  path=str(path); value=inputs[path]
  if expected is not None:ns['require'](expected==value,'wrong fixture pin')
  return value
 def json(self,path,expected=None):
  self.file(path,expected); return {'fictional':True}
tracked=ns['TrackedSnapshot'](FictionalRetained())
check('fresh independent tracked map',True,lambda:ns['require'](tracked.files=={},'not fresh'))
check('track explicit file',True,lambda:tracked.file('/fictional/guard.py',inputs['/fictional/guard.py']))
check('track JSON file',True,lambda:tracked.json('/fictional/activation.json',inputs['/fictional/activation.json']))
check('exact tracked fixture map',True,lambda:ns['require'](tracked.files==inputs,'missing tracked file'))
check('repeat file does not grow map',True,lambda:(tracked.file('/fictional/guard.py'),ns['require'](len(tracked.files)==2,'duplicate map')))
check('wrong requested tracked digest',False,lambda:tracked.file('/fictional/guard.py','f'*64))
# The changed source must call the exact map checker and capture the returned guard map.
check('V2 map validation wired',True,lambda:ns['require'](any(isinstance(n,ast.Call) and isinstance(n.func,ast.Name)
 and n.func.id=='validate_guard_inputs' for n in ast.walk(next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='validate'))),'unwired map checker'))
result={'schema':'hol_completed_audit_post_pure_tests_v2','status':'passed','case_count':len(checks),'checks':checks,
        'actual_validator_executed':False,'actual_metadata_read':False,'full_validate_called':False,
        'scope':'fictional pure component and AST checks only; not whole actual retained closure validation',
        'proof_acceptance':False,'full_port_complete':False}
print(json.dumps(result,indent=2,sort_keys=True))
