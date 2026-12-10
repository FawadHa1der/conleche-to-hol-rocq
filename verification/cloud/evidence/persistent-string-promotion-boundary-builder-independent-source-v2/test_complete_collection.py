"""Independent fictional complete-tool-history checks; no actual metadata reads."""
import ast
import builtins
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import shlex
import socket
import subprocess

ROOT = Path('/workspace/conleche-to-hol-rocq')
SOURCE = ROOT/'verification/cloud/evidence/persistent-string-promotion-boundary-builder-source-v2/materialize_boundary.py'
raw = SOURCE.read_bytes()
assert hashlib.sha256(raw).hexdigest() == 'c0a124febe5343c087ab963fe3804a7c720226b9bbc939aad1f52aa576892d9b'
M = {'__name__': '_independent_boundary_source'}
exec(compile(raw, str(SOURCE), 'exec', dont_inherit=True, optimize=0), M)
sources = {p: Path(p).read_bytes() for p,h in M['SOURCES'].values()}
assert all(hashlib.sha256(sources[p]).hexdigest() == h for p,h in M['SOURCES'].values())
memory = M['Memory']({p: hashlib.sha256(b).hexdigest() for p,b in sources.items()}, sources)
modules = M['modules'](memory)
post = modules['post']
template = json.loads(sources[M['ref']('portable_outer_template')['path']])
CASES = []

def instant(n): return '2035-01-01T00:00:%02d+00:00' % n

def fixture(fragmented=True, change=None):
    argv = list(template['argv'])
    argv[-1] = 'c'*64
    outcome = {'root_disposition': {'path': template['root_disposition_path'], 'sha256': 'c'*64},
               'runner_exit_code': 0, 'outer_exit_code': 0, 'fictional_only': True}
    stdout = post['canon'](outcome)+'\n'
    def result(name, output, terminal=False):
        return {'chunk_id': name, 'wall_time_seconds': 0.125, 'original_token_count': 25,
                'output': output, **({'exit_code': 0} if terminal else {'session_id': 991})}
    start = {'tool': 'exec_command',
             'arguments': {'cmd': shlex.join(argv), 'workdir': M['ROOT'], 'max_output_tokens': 1000, 'yield_time_ms': 1000},
             'tool_result': result('fictional-start', stdout[:17] if fragmented else stdout, not fragmented)}
    calls = []
    if fragmented:
        for index, output in enumerate([stdout[17:63], stdout[63:]]):
            calls.append({'tool': 'write_stdin', 'recorded_utc': instant(20+index),
                          'arguments': {'session_id': 991, 'chars': '', 'max_output_tokens': 1000, 'yield_time_ms': 1000},
                          'tool_result': result('fictional-poll-'+str(index), output, index == 1)})
    final = calls[-1] if calls else start
    collection = {'schema': 'hol_remaining100_success_portable_actual_tool_terminal_collection_v1',
                  'recorded_utc': instant(22), 'session_id': 991 if fragmented else None,
                  'start': start, 'collections': calls, 'direct_tool_terminal_collected': True,
                  'proof_acceptance': False, 'full_port_complete': False,
                  **{k: copy.deepcopy(final[k]) for k in ('tool','arguments','tool_result')}}
    launch = {'command_argv': ['fictional-runner'], 'cwd': M['ROOT']}
    recipe = {'runner_command_argv': ['fictional-runner']}
    job = {'collection_schema': collection['schema'], 'outcome_schema': 'hol_remaining100_success_portable_outer_outcome_v1'}
    if change: change(collection, launch, recipe, job)
    data = M['encode'](collection)
    path = M['E']+'/hol-remaining100-success-portable-root-launch-v2/tool-terminal-collection.json'
    supplied = dict(sources); supplied[path] = data
    job['collection'] = {'path': path, 'sha256': hashlib.sha256(data).hexdigest()}
    bound = M['Memory']({p: hashlib.sha256(b).hexdigest() for p,b in supplied.items()}, supplied)
    M['portable_collection'](bound, job, launch, outcome, recipe, post)

def succeeds(name, fn):
    fn(); CASES.append({'name': name, 'kind': 'positive', 'passed': True})

def refuses(name, fn):
    try: fn()
    except (ValueError, TypeError, KeyError):
        CASES.append({'name': name, 'kind': 'refusal', 'passed': True}); return
    raise AssertionError('unexpected complete-history acceptance: '+name)

def main():
    succeeds('complete fragmented start and two polls', fixture)
    succeeds('complete synchronous actual-return shape', lambda: fixture(False))
    changes = {
        'missing intermediate stdout even after true collection rehash': lambda c,s,r,j: c['collections'].pop(0),
        'reordered intermediate and terminal return': lambda c,s,r,j: c['collections'].reverse(),
        'early exit in start': lambda c,s,r,j: c['start']['tool_result'].update(exit_code=0),
        'early exit in intermediate poll': lambda c,s,r,j: c['collections'][0]['tool_result'].update(exit_code=0),
        'missing actual terminal despite persisted zero': lambda c,s,r,j: c['collections'][-1]['tool_result'].pop('exit_code'),
        'boolean zero actual terminal': lambda c,s,r,j: c['collections'][-1]['tool_result'].update(exit_code=False),
        'nonzero actual terminal': lambda c,s,r,j: c['collections'][-1]['tool_result'].update(exit_code=1),
        'terminal still has live session': lambda c,s,r,j: c['collections'][-1]['tool_result'].update(session_id=991),
        'start session changed': lambda c,s,r,j: c['start']['tool_result'].update(session_id=992),
        'poll session changed': lambda c,s,r,j: c['collections'][0]['arguments'].update(session_id=992),
        'root session boolean': lambda c,s,r,j: c.update(session_id=True),
        'data written to process': lambda c,s,r,j: c['collections'][0]['arguments'].update(chars='x'),
        'poll chronology reversed': lambda c,s,r,j: c['collections'][0].update(recorded_utc=instant(23)),
        'collection precedes terminal': lambda c,s,r,j: c.update(recorded_utc=instant(19)),
        'noncanonical terminal JSON envelope': lambda c,s,r,j: c['collections'][-1]['tool_result'].update(output=c['collections'][-1]['tool_result']['output']+' '),
        'one stdout byte lost': lambda c,s,r,j: c['start']['tool_result'].update(output=c['start']['tool_result']['output'][1:]),
        'unknown truncation annotation': lambda c,s,r,j: c['collections'][0]['tool_result'].update(truncated=True),
        'top terminal not same as complete last result': lambda c,s,r,j: c['tool_result'].update(chunk_id='different'),
        'changed exact outer dispatch': lambda c,s,r,j: c['start']['arguments'].update(cmd='python3 different.py'),
        'changed exact outer workdir': lambda c,s,r,j: c['start']['arguments'].update(workdir='/tmp'),
        'tty changes dispatch semantics': lambda c,s,r,j: c['start']['arguments'].update(tty=True),
        'boolean timing metadata': lambda c,s,r,j: c['collections'][0]['tool_result'].update(wall_time_seconds=True),
        'extra start field': lambda c,s,r,j: c['start'].update(recorded_utc=instant(18)),
        'incomplete direct collection declaration': lambda c,s,r,j: c.update(direct_tool_terminal_collected=False),
        'collection acceptance flag': lambda c,s,r,j: c.update(proof_acceptance=True),
        'V2 collection label cannot silently replace frozen V1': lambda c,s,r,j: c.update(schema='hol_remaining100_success_portable_actual_tool_terminal_collection_v2'),
    }
    for name, change in changes.items():
        refuses(name, lambda change=change: fixture(True, change))
    tree = ast.parse(raw)
    funcs = {n.name:n for n in tree.body if isinstance(n, ast.FunctionDef)}
    select = funcs['portable_decoder_job']
    calls = ast.dump(select, include_attributes=False)
    for name in ['validate_disposition','validate_history','make_recipe','validate_terminal','validate_expected','validate_receipt']:
        assert "value='"+name+"'" in calls, name
        CASES.append({'name':'production decoder retains '+name, 'kind':'structural', 'passed':True})
    assert set(n.targets[0].id for n in ast.walk(select) if isinstance(n, ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name))
    assert not any(isinstance(n, ast.ExceptHandler) for n in ast.walk(select))
    CASES.append({'name':'decoder validation failures cannot be caught and converted to success', 'kind':'structural', 'passed':True})

saved = []
def denied(*args, **kwargs): raise AssertionError('independent pure fixture attempted forbidden external I/O')
for obj,names in [(builtins,['open']), (io,['open']),
    (os,['open','stat','lstat','scandir','listdir','readlink','getenv','system','fork']),
    (Path,['open','read_bytes','read_text','write_bytes','write_text','resolve','stat','lstat','iterdir','mkdir']),
    (subprocess,['Popen','run','call','check_output','check_call']), (socket,['socket','create_connection'])]:
    for name in names:
        if hasattr(obj,name): saved.append((obj,name,getattr(obj,name))); setattr(obj,name,denied)
try: main()
finally:
    for obj,name,value in reversed(saved): setattr(obj,name,value)
print(json.dumps({'schema':'persistent_string_promotion_boundary_independent_complete_collection_checks_v1',
                 'source_sha256':hashlib.sha256(raw).hexdigest(),'checks':CASES,'check_count':len(CASES),'all_passed':True,
                 'source_only':True,'fictional_metadata_only':True,'validator_spies_used':False,
                 'actual_boundary_validated':False,'proof_acceptance':False,'full_port_complete':False},indent=2,sort_keys=True))
