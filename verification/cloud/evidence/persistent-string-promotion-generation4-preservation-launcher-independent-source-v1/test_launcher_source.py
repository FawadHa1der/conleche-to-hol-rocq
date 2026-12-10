"""Independent static, fictional-scan and owned-temp launcher checks only.

Never calls launcher main, linux_job.run/main, a live proc scan, memory_sample,
disk_usage, a lock operation, worker, proof or compiler. Source recipe/history
and the explicitly authorized root clarification are parsed as metadata only.
"""
import ast
import copy
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import tempfile
import types

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
HERE = C / 'evidence/persistent-string-promotion-generation4-preservation-launcher-independent-source-v1'
H = C / 'evidence/persistent-string-promotion-generation4-preservation-source-v1'
paths = {'launcher': HERE / 'launch-reviewed-attempt01.py',
         'scanner': C / 'evidence/launch-persistent-string-promotion-actual-v9.py',
         'runner': C / 'linux_job.py', 'recipe': H / 'launch-recipe.json', 'history': H / 'history.json',
         'clarification': C / 'persistent-string-promotion-v4-failure-root-metadata-clarification-v1.json'}
expected = {'launcher': '26e41026d4f4fc71433f06cb11ab4399e7de32e6cbe25d13bcfff88ffa62bf64',
            'scanner': 'c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f',
            'runner': 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
            'recipe': 'e35bdef201dfc2511f25719981f174b23f1017847ffc10c18e62fe166f7eb0d9',
            'history': 'da6e07d00c6f1b8f022d90d716c8e216bfa374f8fe73e1db2ea53608a3ce9e9f',
            'clarification': 'fd6562a9e19394f5da1eafb2ca149e58bf8899bd3a64d484db1a556aeb7f1362'}
raw = {key: path.read_bytes() for key, path in paths.items()}
for key, digest in expected.items():
    assert hashlib.sha256(raw[key]).hexdigest() == digest, key
tree = ast.parse(raw['launcher']); runner_tree = ast.parse(raw['runner'])
main = next(node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name == 'main')
names = {'require', 'integer', 'utc', 'parse_proc_stat', 'validate_leader', 'scan_groups'}
nodes = [node for node in ast.parse(raw['scanner']).body if isinstance(node, ast.FunctionDef) and node.name in names]
assert len(nodes) == 6 and {node.name for node in nodes} == names
class FixedDateTime:
    @staticmethod
    def now(tz): return datetime.datetime(2035, 1, 1, tzinfo=tz)
scan = {'Path': Path, 'datetime': types.SimpleNamespace(datetime=FixedDateTime, timezone=datetime.timezone), 're': re}
exec(compile(ast.Module(body=nodes, type_ignores=[]), '<exact pinned scanner functions>', 'exec'), scan)
helpers = [node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name in {'need','ident','bound','fresh'}]
pure = {'Path': Path, 'stat': stat, 'hashlib': hashlib, 'os': os, 'checked': {}}
exec(compile(ast.Module(body=helpers, type_ignores=[]), '<launcher owned-temp helpers only>', 'exec'), pure)
recipe = json.loads(raw['recipe']); history = json.loads(raw['history']); clarification = json.loads(raw['clarification'])
cases = []
def check(value):
    if not value: raise AssertionError('independent fixture assertion')
def yes(name, fn): fn(); cases.append({'name': name, 'expected': 'pass', 'passed': True})
def no(name, fn):
    try: fn()
    except (ValueError, RuntimeError, FileNotFoundError):
        cases.append({'name': name, 'expected': 'refuse', 'passed': True}); return
    raise AssertionError('unexpected acceptance: ' + name)
def leader(pid=1000): return {'pid': pid, 'pgrp': pid, 'ppid': 10, 'rss_bytes': 0, 'start_ticks': 1, 'state': 'S'}
def proc_raw(pid=2000, pgrp=2000, ppid=10):
    fields=['S']+['0']*49; fields[1]=str(ppid); fields[2]=str(pgrp); fields[19]='2'
    return str(pid)+' (fictional process) '+' '.join(fields)+'\n'
class FakeRow:
    def __init__(self, name, raw=None, error=None): self.name=str(name); self.raw=raw; self.error=error
    def __truediv__(self, name): check(name=='stat'); return self
    def read_text(self):
        if self.error: raise self.error
        return self.raw
class FakeProc:
    def __init__(self, rows): self.rows=rows
    def iterdir(self): return iter(self.rows)
def scanning(rows, leaders=None): return scan['scan_groups']([leader()] if leaders is None else leaders, proc=FakeProc(rows))
def gate(message, **values):
    call = next(node for node in ast.walk(main) if isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                and node.func.id=='need' and len(node.args)==2 and isinstance(node.args[1], ast.Constant)
                and node.args[1].value==message)
    exec(compile(ast.fix_missing_locations(ast.Module(body=[ast.Expr(value=call)], type_ignores=[])), '<exact launcher predicate>', 'exec'),
         {'need': pure['need'], **values})

yes('six exact pinned scanner function names', lambda: check({n.name for n in nodes}==names))
yes('349 historical leaders validate without process access', lambda: [scan['validate_leader'](x) for x in history['leaders']])
yes('349 unique historical group identities', lambda: check(len(history['leaders'])==len({x['pgrp'] for x in history['leaders']})==349))
yes('25 exact clarified controls', lambda: check(history['required_absent_pids']==recipe['future_root_admission']['all_required_control_pids']==clarification['required_control_pids'] and len(set(history['required_absent_pids']))==25))
yes('explicit five new controls and daemon exclusion', lambda: check(set(clarification['additional_controls'])=={81687,81689,81690,81691,81694} and 599 not in history['required_absent_pids']))
yes('fresh complete fictional process scan passes', lambda: check(len(scanning([FakeRow(2000,proc_raw())])['observations'])==1))
yes('nonnumeric process directory ignored', lambda: check(len(scanning([FakeRow('self'),FakeRow(2000,proc_raw())])['observations'])==1))
no('live historical group refused', lambda: scanning([FakeRow(2000,proc_raw(pgrp=1000))]))
no('empty scan refused', lambda: scanning([]))
no('disappeared process refused', lambda: scanning([FakeRow(2000,error=FileNotFoundError('fictional'))]))
no('invalid raw stat refused', lambda: scanning([FakeRow(2000,'malformed')]))
no('noncanonical numeric directory refused', lambda: scanning([FakeRow('02000',proc_raw())]))
no('duplicate process observation refused', lambda: scanning([FakeRow(2000,proc_raw()),FakeRow(2000,proc_raw())]))
bad=leader();bad['pid']=True
no('boolean leader identity refused', lambda: scanning([FakeRow(2000,proc_raw())],[bad]))
yes('exact control absence predicate passes', lambda: gate('prior control present',history={'required_absent_pids':[1000]},scan={'observations':[{'pid':2000}]}))
no('present historical control refused independently of pgrp', lambda: gate('prior control present',history={'required_absent_pids':[2000]},scan={'observations':[{'pid':2000}]}))
yes('exact resource boundary passes', lambda: gate('fresh resource admission',memory={'effective_headroom_bytes':9*2**30},disk=2*2**30))
no('one byte below headroom refused', lambda: gate('fresh resource admission',memory={'effective_headroom_bytes':9*2**30-1},disk=2*2**30))
no('one byte below disk refused', lambda: gate('fresh resource admission',memory={'effective_headroom_bytes':9*2**30},disk=2*2**30-1))
yes('unchanged exact runner policy passes', lambda: gate('unchanged archive policy',policy=recipe['policy']))
bad=copy.deepcopy(recipe['policy']);bad['timeout_seconds']=601
no('changed runner timeout refused', lambda: gate('unchanged archive policy',policy=bad))
yes('recipe stays inert', lambda: check(recipe['actual_job_started'] is False and recipe['execution_authorization'] is False and recipe['proof_acceptance'] is False and recipe['full_port_complete'] is False and all(recipe[x] is None for x in ('actual_fresh_absence','actual_resources','actual_root_activation','actual_terminal_collection'))))
yes('exact runner source pin', lambda: check(recipe['runner']=={'path':str(paths['runner']),'sha256':expected['runner']}))
yes('finite279 input pins', lambda: check(type(recipe['exact_input_sha256']) is dict and len(recipe['exact_input_sha256'])==279))
yes('four exact output names', lambda: check([Path(p).name for p in recipe['expected_output_paths']]==['inventory-before.json','inventory-after.json','whole-failed-generation.tar.gz','archive-manifest.json']))
with tempfile.TemporaryDirectory(prefix='generation4-launcher-source-test-',dir='/tmp') as tmp:
    folder=Path(tmp); p=folder/'owned.txt'; p.write_bytes(b'fictional owned bytes'); digest=hashlib.sha256(p.read_bytes()).hexdigest()
    yes('owned regular bytes bind', lambda: check(pure['bound'](p,digest)==b'fictional owned bytes'))
    no('wrong owned hash refused', lambda: pure['bound'](p,'0'*64))
    symlink=folder/'symlink';symlink.symlink_to(p)
    no('owned leaf symlink refused', lambda: pure['bound'](symlink,digest))
    link=folder/'hardlink';link.hardlink_to(p)
    no('owned multiple-link file refused', lambda: pure['bound'](p,digest))
    no('directory refused as bound bytes', lambda: pure['bound'](folder))
    yes('absent owned destination passes', lambda: pure['fresh'](folder/'fresh'))
    no('occupied owned destination refused', lambda: pure['fresh'](p))
    alias=folder/'directory-alias';alias.symlink_to(folder,target_is_directory=True)
    no('symlink parent destination refused', lambda: pure['fresh'](alias/'fresh'))

runner_main=next(n for n in runner_tree.body if isinstance(n,ast.FunctionDef) and n.name=='main')
handler_calls=[n for n in ast.walk(runner_main) if isinstance(n,ast.Call) and ast.unparse(n.func)=='signal.signal']
launcher_handler_calls=[n for n in ast.walk(tree) if isinstance(n,ast.Call) and ast.unparse(n.func)=='signal.signal']
direct_run=[n for n in ast.walk(main) if isinstance(n,ast.Call) and ast.unparse(n.func)=="rn['run']"]
yes('reviewed runner handler exists only inside bypassed CLI main', lambda: check(len(handler_calls)==1 and ast.unparse(handler_calls[0])=='signal.signal(signal.SIGTERM, interrupted)'))
yes('launcher directly calls run without signal handler: blocking counterexample', lambda: check(len(direct_run)==1 and not launcher_handler_calls))
print(json.dumps({'schema':'generation4_preservation_launcher_independent_source_checks_v1',
 'read_source_sha256':{str(paths[k]):expected[k] for k in paths}, 'check_count':len(cases), 'checks':cases, 'all_passed':True,
 'blocking_findings':[{'id':'SIGTERM-direct-run-cleanup','source_lines':[49,63],
   'detail':'Direct linux_job.run bypasses linux_job.main SIGTERM handler; launcher has no replacement. Default SIGTERM can release lock without finally cleanup while the new-session worker survives.'}],
 'source_review_passed':False,'real_main_invoked':False,'live_process_or_resource_probe':False,
 'actual_lock_or_job_invoked':False,'actual_payload_map_followed':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
