"""Independent source conservation and fictional control-boundary checks only."""
import ast, copy, datetime, hashlib, json, re
from pathlib import Path

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
E = CLOUD / 'evidence'
P = E / 'persistent-string-promotion-recovery-gate-source-v7'
checks = []

def run(name, accepted, call):
    try:
        call()
    except (ValueError, RuntimeError, KeyError, TypeError):
        if accepted: raise
        checks.append({'name': name, 'expected': 'refusal', 'passed': True})
    else:
        if not accepted: raise AssertionError(name + ' unexpectedly passed')
        checks.append({'name': name, 'expected': 'pass', 'passed': True})

def need(value):
    if not value: raise ValueError('independent check failed')

for stem in ['run-persistent-string-promotion-guard','launch-persistent-string-promotion-actual']:
    old=(E/(stem+'-v6.py')).read_bytes(); new=(E/(stem+'-v7.py')).read_bytes()
    prefix=old.rsplit(b"if __name__=='__main__':main()",1)[0]
    run(stem+' exact complete ordinary module prefix',True,lambda:need(new.startswith(prefix)))
    before=ast.parse(old).body[:-1];after=ast.parse(new).body
    run(stem+' ordinary top-level AST prefix',True,lambda:need([ast.dump(n) for n in before]==[ast.dump(n) for n in after[:len(before)]]))
    def names(nodes):
        result=set()
        for node in nodes:
            if isinstance(node,(ast.FunctionDef,ast.ClassDef)): result.add(node.name)
            elif isinstance(node,(ast.Assign,ast.AnnAssign)):
                for target in node.targets if isinstance(node,ast.Assign) else [node.target]:
                    result.update(n.id for n in ast.walk(target) if isinstance(n,ast.Name))
            elif isinstance(node,(ast.Import,ast.ImportFrom)):
                result.update(n.asname or n.name.split('.')[0] for n in node.names)
        return result
    run(stem+' no additive global shadowing',True,lambda:need(not(names(before)&names(after[len(before):]))))
    run(stem+' only final entry calls main_v7',True,lambda:need(isinstance(after[-1],ast.If) and ast.dump(after[-1].body[0].value)==ast.dump(ast.Call(func=ast.Name(id='main_v7',ctx=ast.Load()),args=[],keywords=[]))))

helper=(P/'recovery_operational_v7.py').read_bytes()
assert hashlib.sha256(helper).hexdigest()=='bafae6c6456f6100b9d35bac880a16b54c6de62c1bb0e2f19c5c068d2e65f5ea'
H={'__name__':'_independent_pure_helper'}
exec(compile(helper,'<pure-helper>','exec'),H)
legacy_source=(E/'launch-persistent-string-promotion-actual-v6.py').read_bytes()
L={'re':re,'datetime':datetime}
selected={'require','integer','parse_proc_stat'}
exec(compile(ast.Module(body=[n for n in ast.parse(legacy_source).body if isinstance(n,ast.FunctionDef) and n.name in selected],type_ignores=[]),'<pure-legacy>','exec'),L)
clock=lambda n:datetime.datetime(2040,1,1,0,0,n,tzinfo=datetime.timezone.utc)
def raw(pid,tick=17):
    tail=['S']+['0']*49
    tail[1]='1';tail[2]=str(pid);tail[3]=str(pid);tail[19]=str(tick)
    return str(pid)+' (fictional tricky ) name) '+' '.join(tail)
def fixture():
    return ({'launcher_pid':101,'runner_pid':102,'producer_pid':103,
        'runner_identity':{'pid':102,'starttime':17,'raw_stat':raw(102)},
        'all_known_control_pids':[101,102,103],'recorded_utc':clock(2).isoformat()},
        {'launcher_pid':101,'runner_pid':102,'producer_pid':103,'started_utc':clock(1).isoformat(),'finished_utc':clock(4).isoformat()},
        [101,102,103])
def test_control(change=None):
    a,b,p=fixture()
    if change:change(a,b,p)
    return H['later_control_pids'](a,b,p,clock(0),clock(4),L)
run('full fictional control vector and raw starttime alias',True,test_control)
run('matching start_ticks and starttime',True,lambda:test_control(lambda a,b,p:a['runner_identity'].update(start_ticks=17)))
run('additional declared conservative known PID',True,lambda:test_control(lambda a,b,p:p.append(104)))
cases={
 'omitted runner':lambda a,b,p:p.remove(102),
 'omitted producer':lambda a,b,p:p.remove(103),
 'unrecognized producer PID vector':lambda a,b,p:a.update(producer_pids=[104]),
 'unrecognized runner PID vector':lambda a,b,p:b.update(runner_pids=[104]),
 'plain pid':lambda a,b,p:a.update(pid=104),
 'plain pids':lambda a,b,p:b.update(pids=[104]),
 'unknown scalar':lambda a,b,p:a.update(other_pid=104),
 'unknown process identity name':lambda a,b,p:a.update(runner_process_identity={'pid':102,'starttime':17}),
 'hidden named process identity':lambda a,b,p:b.update(other={'pid':104}),
 'starttime differs from raw stat':lambda a,b,p:a['runner_identity'].update(starttime=18),
 'start_ticks differs from alias':lambda a,b,p:a['runner_identity'].update(start_ticks=18),
 'raw PID header differs':lambda a,b,p:a['runner_identity'].update(raw_stat=raw(103)),
 'bool start identity':lambda a,b,p:a['runner_identity'].update(starttime=True),
 'bool control PID':lambda a,b,p:a.update(runner_pid=True),
 'duplicate declared control':lambda a,b,p:p.append(102),
 'known vector omission':lambda a,b,p:a['all_known_control_pids'].append(104),
 'start/outcome launcher mismatch':lambda a,b,p:b.update(launcher_pid=102),
 'start/outcome tick mismatch':lambda a,b,p:b.update(runner_identity={'pid':102,'starttime':18,'raw_stat':raw(102,18)}),
 'start recorded before boundary':lambda a,b,p:a.update(recorded_utc='2039-12-31T23:59:59+00:00'),
 'start recorded after terminal':lambda a,b,p:a.update(recorded_utc=clock(5).isoformat()),
 'start/outcome interval mismatch':lambda a,b,p:a.update(started_utc=clock(2).isoformat()),
}
for name,change in cases.items():run(name,False,lambda change=change:test_control(change))
run('closed26 gate key count matching emitted schema',True,lambda:need(len(H['GATE_KEYS'])==26))
run('closed29 root disposition count',True,lambda:need(len(H['DISPOSITION_KEYS'])==29))
run('closed19 independent final-boundary count',True,lambda:need(len(H['BOUNDARY_KEYS'])==19))
run('closed10 auditor-bundle count',True,lambda:need(len(H['BUNDLE_KEYS'])==10))
print(json.dumps({'schema':'persistent_string_promotion_v7_independent_pure_source_checks_v1','passed':True,
 'positive':sum(x['expected']=='pass' for x in checks),'refusal':sum(x['expected']=='refusal' for x in checks),
 'checks':checks,'actual_guard_main_or_outer_executed':False,'actual_metadata_or_process_read':False,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True,indent=2))
