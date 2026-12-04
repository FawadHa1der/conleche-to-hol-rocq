"""Independent pure source review: no actual proc/build/prefix/process/lock."""
import ast
import contextlib
import copy
import datetime
import fcntl
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
from types import SimpleNamespace
from unittest.mock import patch

C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
E=C/'evidence/hol-remaining100-outer-peer-source-v5'
P=C/'evidence/launch-hol-remaining100-actual-v5.py'
OLD=C/'evidence/launch-hol-remaining100-actual-v4.py'
F=C/'evidence/hol-remaining100-outer-source-v5/source-freeze.json'
PLAN=C/'remaining100-outer-launch-candidate-v5.json'
H=C/'evidence/hol-remaining100-outer-source-v5/test-failure-gates-v1.py'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(P)=='0a4aa21c75c20a38c235bb9a3f2c2a5040aa862b3bc5899db0352e049a8eaef7'
assert sha(PLAN)=='f681b6e15732ba249db20151737933b61c48c250add38f7b9c48155d04968d1e'
assert sha(F)=='b72c507dba726fa884ab68baf21dd2cfe1b9c369174633abe67c703d8effa79b'
freeze=json.loads(F.read_text())
before={}
for path,digest in freeze['checked_inputs'].items():
    p=Path(path);assert str(p).startswith(str(C));assert sha(p)==digest
    before[path]=digest
assert len(before)==108
source=P.read_text();oldsource=OLD.read_text()
tree=ast.parse(source);oldtree=ast.parse(oldsource)
functions={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
oldfunctions={n.name:n for n in oldtree.body if isinstance(n,ast.FunctionDef)}
unchanged=[]
for name,node in oldfunctions.items():
    if name in ('scan_groups','main','preflight'):continue
    assert ast.dump(node,include_attributes=False)==ast.dump(functions[name],include_attributes=False),name
    unchanged.append(name)
preflight=ast.get_source_segment(source,functions['preflight']).replace('_v5','_v4')
assert ast.dump(ast.parse(preflight),include_attributes=False)==ast.dump(ast.parse(ast.get_source_segment(oldsource,oldfunctions['preflight'])),include_attributes=False)
plan=json.loads(PLAN.read_text());oldplan=json.loads((C/'remaining100-outer-launch-candidate-v4.json').read_text())
changed={k for k in set(plan)|set(oldplan) if plan.get(k)!=oldplan.get(k)}
assert changed=={'schema','status','launcher','launcher_argv','outer_evidence_dir','source_pins','correction_scope','scan_contract'}
assert all(plan['source_pins'][p]==d for p,d in oldplan['source_pins'].items())
assert set(plan['source_pins'])-set(oldplan['source_pins'])=={str(OLD),str(C/'evidence/hol-remaining100-outer-source-v4/source-freeze.json'),str(C/'hol-remaining100-outer-independent-review-v4.json'),str(C/'hol-remaining100-root-outer-source-disposition-v4.json'),str(C/'remaining100-outer-launch-candidate-v4.json')}
nodes=[n for n in tree.body if (isinstance(n,ast.FunctionDef) and n.name in ('require','integer','utc','parse_proc_stat','scan_groups','main')) or isinstance(n,ast.ClassDef)]
ns={'datetime':datetime,'re':re,'Path':Path}
exec(compile(ast.Module(body=nodes,type_ignores=[]),str(P),'exec'),ns)

def stat(pid='100',group='100',state='S',start='1000',comm='independent ) fixture',count=50):
    fields=['0']*count;fields[0]=state;fields[1]='1';fields[2]=group;fields[3]='1';fields[19]=start
    return f'{pid} ({comm}) '+ ' '.join(fields)+'\n'
class Entry:
    def __init__(self,name='100',raw=None,error=None):self.name=name;self.raw=stat() if raw is None else raw;self.error=error
    def __truediv__(self,other):assert other=='stat';return self
    def read_text(self):
        if self.error:raise self.error
        return self.raw
class Proc:
    def __init__(self,entries):self.entries=entries
    def iterdir(self):return iter(self.entries)
class BrokenEnumeration:
    def iterdir(self):
        yield Entry()
        raise PermissionError('synthetic partial enumeration')
leaders=[{'pgrp':901},{'pgrp':902},{'pgrp':903}]
cases=[];reports=[]
def rejection(label,proc):
    try:ns['scan_groups'](leaders,proc)
    except ns['GroupScanRefusal']as error:
        report=error.report
        assert report['finished_utc'] and report['groups']==[901,902,903]
        assert report['members'] or report['errors'] or report['disappeared'] or not report['observations']
        json.dumps(report,allow_nan=False)
        cases.append({'case':label,'rejected':True});reports.append((label,report));return
    raise RuntimeError('counterexample accepted: '+label)

negative=[
 ('original-FileNotFound',[Entry(error=FileNotFoundError('gone'))]),
 ('original-ProcessLookup',[Entry(error=ProcessLookupError('gone'))]),
 ('original-header-mismatch',[Entry(raw=stat(pid='999'))]),
 ('original-nonnumeric-header',[Entry(raw=stat(pid='abc'))]),
 ('original-UNKNOWN-state',[Entry(raw=stat(state='UNKNOWN'))]),
 ('original-negative-pgrp',[Entry(raw=stat(group='-1'))]),
 ('original-negative-start',[Entry(raw=stat(start='-1'))]),
 ('leading-zero-directory',[Entry(name='0100',raw=stat(pid='0100'))]),
 ('unicode-directory',[Entry(name='١٠٠',raw=stat(pid='١٠٠'))]),
 ('zero-directory',[Entry(name='0',raw=stat(pid='0'))]),
 ('repeated-directory',[Entry(),Entry()]),
 ('empty',[]),
 ('malformed-after-valid',[Entry(),Entry(name='200',raw='bad')]),
 ('negative-ppid',[Entry(raw=stat().replace(') S 1 100',') S -1 100'))]),
 ('negative-session',[Entry(raw=stat().replace(') S 1 100 1',') S 1 100 -1'))]),
 ('short-tail',[Entry(raw=stat(count=49))]),
 ('nonnumeric-unrelated',[Entry(raw=stat().replace(' 0 ',' nope ',1))]),
 ('nontext-raw',[Entry(raw=b'bytes')]),
 ('tab-tail',[Entry(raw=stat().replace(' S 1 ',' S\t1 ',1))]),
 ('member-earliest',[Entry(raw=stat(group='901',state='Z'))]),
 ('member-last',[Entry(raw=stat(group='903'))]),
 ('permission-error',[Entry(error=PermissionError('denied'))]),
]
for label,entries in negative:rejection(label,Proc(entries))
rejection('partial-directory-enumeration',BrokenEnumeration())
valid=[]
for label,raw in [('ordinary',stat()),('nested-parentheses',stat(comm='(a) )) ((name)')),('comm-newline',stat(comm='a\nb')),('no-final-newline',stat().rstrip('\n')),('zero-kernel-identity',stat(group='0',start='0')),('signed-unrelated',stat().replace(' 0 ',' -1 ',1))]:
    report=ns['scan_groups'](leaders,Proc([Entry(raw=raw)]));assert report['observations'][0]['raw_stat']==raw
    valid.append(label)
for state in 'RSDZTtXxKWPI':assert ns['parse_proc_stat']('100',stat(state=state))['state']==state

# Rejected raw text is retained, including header mismatch and bad state.
for index in (2,3,4,5,6):assert reports[index][1]['errors'][0]['raw_stat']==negative[index][1][0].raw
# Run extracted main for each exact old blocker plus partial enumeration. All
# effects and inputs are fictional; no actual launcher module is imported.
main_outputs=[]
for label,report in reports[:7]+reports[-1:]:
    outputs={};refusal=ns['GroupScanRefusal'](report)
    def preflight(_):raise refusal
    def save(name,value):assert name not in outputs;outputs[name]=copy.deepcopy(value)
    env={'optimization_guard':lambda:None,'fresh':lambda paths:None,'OUT':SimpleNamespace(mkdir=lambda:None),
         'BUILD':None,'EVIDENCE':None,'LOG':None,'save':save,'utc':lambda:'2000-01-01T00:00:00+00:00',
         'os':SimpleNamespace(getpid=lambda:100),'preflight':preflight,'Snapshot':lambda:None,
         'traceback':SimpleNamespace(format_exc=lambda:'synthetic'), 'GroupScanRefusal':ns['GroupScanRefusal'],'json':json,'print':lambda *a,**k:None}
    exec(compile(ast.Module(body=[functions['main']],type_ignores=[]),'<fake-main>','exec'),env)
    try:env['main']()
    except SystemExit as error:assert error.code==1
    else:raise RuntimeError('main did not refuse')
    assert outputs['launch-failure.json']['prior_group_scan']==report
    assert outputs['outer-outcome.json']['producer_exit_code'] is None
    assert outputs['outer-outcome.json']['proof_acceptance'] is False and outputs['outer-outcome.json']['full_port_complete'] is False
    main_outputs.append({'case':label,'preserved':True,'output':outputs})

# Rerun author's complete fake suite with only its output-directory literal
# redirected. Keep original __file__ for exact author harness provenance.
text=H.read_text();old="OUT = C / 'evidence/hol-remaining100-outer-source-v5'"
assert text.count(old)==1
text=text.replace(old,"OUT = C / 'evidence/hol-remaining100-outer-peer-source-v5'")
real_open=Path.open
def guarded_open(path,*args,**kwargs):
    spelling=str(path)
    if spelling.startswith(('/proc/','/sys/','/opt/','/workspace/.proof-native/','/workspace/.proof-linux/')):
        raise RuntimeError('forbidden actual runtime/artifact access: '+spelling)
    return real_open(path,*args,**kwargs)
def forbidden(*a,**k):raise RuntimeError('forbidden actual process/lock')
buffer=io.StringIO()
with patch.object(Path,'open',guarded_open),patch.object(subprocess,'Popen',forbidden),patch.object(subprocess,'run',forbidden),patch.object(subprocess,'call',forbidden),patch.object(os,'system',forbidden),patch.object(fcntl,'flock',forbidden),contextlib.redirect_stdout(buffer):
    exec(compile(text,str(H),'exec'),{'__file__':str(H),'__name__':'__main__'})
with (E/'author-suite-rerun.log').open('x')as f:f.write(buffer.getvalue())
for path,digest in before.items():assert sha(Path(path))==digest
record={'schema':'hol100_outer_v5_independent_pure_review_v1','source_sha256':sha(P),'plan_sha256':sha(PLAN),'author_freeze_sha256':sha(F),
        'checked_input_count':len(before),'checked_inputs':before,'source_functions_unchanged':unchanged,'preflight_unchanged_after_schema_normalization':True,
        'unchanged_HOL242_source_export_recipe_resource_contract':True,'newer_root_jobs_not_covered':True,
        'seven_original_counterexamples_rejected':True,'independent_negative_cases':cases,'independent_valid_cases':valid,'all12_known_states':True,
        'mock_main_retention_cases':main_outputs,'author_pure_suite_rerun':json.loads((E/'pure-gate-tests-v1.json').read_text()),
        'blocking_findings':[],'source_review_passed':True,'actual_launcher_import_or_execution':False,'actual_preflight':False,
        'actual_proc_build_prefix_objects_read':False,'proof_tools_or_lock':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(E/'review-results.json').open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'source_review':'passed','independent_negatives':len(cases),'independent_valid':len(valid),'main_retention':len(main_outputs),'checked_pins':len(before),'results_sha256':sha(E/'review-results.json')}))
