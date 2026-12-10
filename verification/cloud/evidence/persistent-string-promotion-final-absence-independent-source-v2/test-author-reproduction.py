"""Fictional validators and mocked collector lifecycle; never scan actual processes."""
import ast,contextlib,copy,datetime,hashlib,io,json,types
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-absence-source-v2')
ns={'__name__':'_collector_source_test','__file__':str(H/'collector.py')}
source=(H/'collector.py').read_bytes();exec(compile(source,str(H/'collector.py'),'exec'),ns)
outer,h,r,legacy=ns['load_sources']()
now=datetime.datetime(2030,1,1,1,0,2,tzinfo=datetime.timezone.utc)
leaders=[{'pid':10000+i,'pgrp':10000+i,'ppid':20000+i%20,'rss_bytes':0,'start_ticks':100+i,'state':'S'}for i in range(236)]
pids=list(range(20000,20020))
history={'schema':'fictional history for validator fixtures only','proof_acceptance':False,'full_port_complete':False}
history_raw=(json.dumps(history,indent=2,sort_keys=True,allow_nan=False)+'\n').encode();history_sha=hashlib.sha256(history_raw).hexdigest()
prepared={'schema':'persistent_string_promotion_v8_boundary_preparation_v1','history':history,
 'history_ref':{'path':str(ns['HISTORY']),'sha256':history_sha},'complete_input_refs':{str(ns['HISTORY']):history_sha},
 'leaders':leaders,'required_absent_pids':pids,'latest_history_utc':'2030-01-01T00:59:00+00:00',
 'post_disposition_sessions':[72360,87689],'archive_representation':{'fictional':True},
 'physical_identity_or_current_absence_observed':False,'gate_issued':False,'compiler_launch_authorized':False,
 'proof_acceptance':False,'full_port_complete':False}
def row(pid=1,pgrp=1):
    fields=['0']*50;fields[0]='S';fields[1]='0';fields[2]=str(pgrp);fields[3]='1';fields[19]='1'
    raw=str(pid)+' (fixture) '+' '.join(fields)+'\n'
    return {'pid':pid,'pgrp':pgrp,'start_ticks':1,'state':'S','raw_stat':raw}
raw={'started_utc':'2030-01-01T01:00:00+00:00','finished_utc':'2030-01-01T01:00:01+00:00',
 'groups':[v['pgrp']for v in leaders],'observations':[row()],'members':[],'errors':[],'disappeared':[]}
cases=[]
def check(name,accepted,operation):
    try:operation()
    except (ValueError,AssertionError,TypeError,KeyError)as error:
        if accepted:raise
        cases.append({'name':name,'accepted':False,'error':str(error)})
    else:
        assert accepted,name+' unexpectedly accepted'
        cases.append({'name':name,'accepted':True})
def run_scan(p=prepared,scan=raw):
    retained=[];mock=dict(h);mock['scan_groups']=lambda _:copy.deepcopy(scan)
    result=ns['scan_and_validate'](p,mock,r,legacy,retained.append,lambda:now)
    assert retained==[scan]and len(result)==13 and result['leaders']==p['leaders']and result['required_absent_pids']==p['required_absent_pids']
    return result
check('complete fictional236/20 projection accepted',True,run_scan)
for name,mutate in [
 ('leader omitted',lambda p:p['leaders'].pop()),('control omitted',lambda p:p['required_absent_pids'].pop()),
 ('duplicate leader',lambda p:p['leaders'].__setitem__(0,p['leaders'][1])),('duplicate control',lambda p:p['required_absent_pids'].__setitem__(0,p['required_absent_pids'][1])),
 ('bool control',lambda p:p['required_absent_pids'].__setitem__(0,True)),('wrong sessions',lambda p:p.__setitem__('post_disposition_sessions',[87689,72360])),
 ('bool session',lambda p:p['post_disposition_sessions'].__setitem__(0,True)),('extra preparation field',lambda p:p.__setitem__('extra',None)),
 ('preparation claims gate',lambda p:p.__setitem__('gate_issued',True)),('preparation claims physical identity',lambda p:p.__setitem__('physical_identity_or_current_absence_observed',True)),
 ('history hash differs',lambda p:p['history'].__setitem__('changed',True)),('history pin missing',lambda p:p['complete_input_refs'].clear()),
 ('history after scan',lambda p:p.__setitem__('latest_history_utc','2030-01-01T01:00:03+00:00'))]:
    p=copy.deepcopy(prepared);mutate(p);check(name,False,lambda p=p:run_scan(p))
for name,mutate in [
 ('control PID outside watched groups',lambda s:s.__setitem__('observations',[row(20000,1)])),
 ('watched process group present',lambda s:s.__setitem__('observations',[row(2,10000)])),
 ('duplicate raw observation',lambda s:s['observations'].append(copy.deepcopy(s['observations'][0]))),
 ('invalid state Q rejected by strict parser',lambda s:s['observations'][0].update(state='Q',raw_stat=s['observations'][0]['raw_stat'].replace(') S ',') Q '))),
 ('invalid numeric tail',lambda s:s['observations'][0].__setitem__('raw_stat',s['observations'][0]['raw_stat'][:-2]+'x\n')),
 ('bool structured group',lambda s:s['observations'][0].__setitem__('pgrp',True)),
 ('extra raw row alias',lambda s:s['observations'][0].__setitem__('ppid',0)),
 ('empty observations',lambda s:s.__setitem__('observations',[])),('wrong raw groups',lambda s:s['groups'].pop()),
 ('scan errors',lambda s:s['errors'].append({'pid':2,'error':'fictional'})),('scan disappearance',lambda s:s['disappeared'].append(2)),
 ('scan members',lambda s:s['members'].append(row(2,10000))),('extra raw field',lambda s:s.__setitem__('extra',0)),
 ('scan after current bound',lambda s:s.__setitem__('finished_utc','2030-01-01T01:00:03+00:00'))]:
    scan=copy.deepcopy(raw);mutate(scan)
    retained=[];mock=dict(h);mock['scan_groups']=lambda _,scan=scan:copy.deepcopy(scan)
    def refuse(scan=scan,mock=mock,retained=retained):
        try:ns['scan_and_validate'](prepared,mock,r,legacy,retained.append,lambda:now)
        finally:assert retained==[scan],'raw report must precede all projection failures'
    check(name,False,refuse)
rejected=copy.deepcopy(raw);rejected['errors']=[{'pid':None,'error':'fictional traversal refusal'}]
def scan_refusal(_):raise h['GroupScanRefusal'](copy.deepcopy(rejected))
retained=[];mock=dict(h);mock['scan_groups']=scan_refusal
def group_refusal():
    try:ns['scan_and_validate'](prepared,mock,r,legacy,retained.append,lambda:now)
    finally:assert retained==[rejected]
check('GroupScanRefusal entire raw report retained',False,group_refusal)

source_sha=hashlib.sha256(source).hexdigest();prepared_raw=json.dumps(prepared).encode();prepared_sha=hashlib.sha256(prepared_raw).hexdigest()
review={'source_review_passed':True,'blocking_findings':[],'checked_files':{str(ns['SELF']):source_sha,**ns['SOURCE_PINS']},'proof_acceptance':False,'full_port_complete':False}
review_raw=json.dumps(review).encode();review_sha=hashlib.sha256(review_raw).hexdigest()
activation={'schema':'persistent_string_promotion_final_absence_root_disposition_v1','issuer':'root','issued_utc':now.isoformat(),
 'source':ns['reference'](ns['SELF'],source_sha),'root_source_review':ns['reference'](ns['ROOT_REVIEW'],review_sha),
 'prepared_result':ns['reference'](ns['PREPARED'],prepared_sha),'actual_preparation_accepted':True,
 'no_intervening_command_jobs':True,'proof_acceptance':False,'full_port_complete':False}
def reader(p,d):
    buffers={str(ns['ROOT_REVIEW']):review_raw,str(ns['PREPARED']):prepared_raw,str(ns['SELF']):source}
    b=buffers[str(p)];assert hashlib.sha256(b).hexdigest()==d;return b
check('closed10-field root activation accepted',True,lambda:ns['validate_activation'](activation,source_sha,reader,json.loads,r,now))
for name,mutate in [
 ('root prepare assertion false',lambda a:a.__setitem__('actual_preparation_accepted',False)),
 ('intervening command assertion false',lambda a:a.__setitem__('no_intervening_command_jobs',False)),
 ('stale activation',lambda a:a.__setitem__('issued_utc','2030-01-01T00:58:01+00:00')),
 ('future activation',lambda a:a.__setitem__('issued_utc','2030-01-01T01:00:03+00:00')),
 ('extra activation field',lambda a:a.__setitem__('extra',False)),('activation claims proof',lambda a:a.__setitem__('proof_acceptance',True)),
 ('wrong prepared path',lambda a:a['prepared_result'].__setitem__('path','/fictional/other.json')),
 ('wrong source',lambda a:a['source'].__setitem__('sha256','f'*64))]:
    a=copy.deepcopy(activation);mutate(a);check(name,False,lambda a=a:ns['validate_activation'](a,source_sha,reader,json.loads,r,now))

class FakeOut:
    def __init__(self):self.created=False
    def mkdir(self,exist_ok):assert exist_ok is False and not self.created;self.created=True
def lifecycle(name,scan=raw,activation_change=None,save_failure=None):
    saved={};fake=FakeOut();a=copy.deepcopy(activation)
    if activation_change:activation_change(a)
    a_raw=json.dumps(a).encode();a_sha=hashlib.sha256(a_raw).hexdigest()
    mock=dict(h);mock['scan_groups']=scan if callable(scan)else lambda _:copy.deepcopy(scan)
    def read(p,d):
        if str(p)==str(ns['ACTIVATION']):assert d==a_sha;return a_raw
        return reader(p,d)
    def save(k,v):
        if k==save_failure:raise OSError('fictional '+k+' write failure')
        assert k not in saved;saved[k]=copy.deepcopy(v);return {'path':'/fictional/'+k,'sha256':hashlib.sha256(ns['encode'](v)).hexdigest()}
    old={k:ns[k]for k in ('load_sources','timestamp','save','OUT','sys')}
    ns.update(load_sources=lambda:({'checked':read},mock,r,legacy),timestamp=lambda:now,save=save,OUT=fake,sys=types.SimpleNamespace(argv=['collector',source_sha,a_sha]))
    output=io.StringIO()
    try:
        with contextlib.redirect_stdout(output):code=ns['main']()
    finally:ns.update(old)
    result=json.loads(output.getvalue());assert result['proof_acceptance']is False and result['full_port_complete']is False and result['command_child_spawned']is False
    return code,result,saved,fake
def success_main():
    code,v,saved,fake=lifecycle('success');assert code==0 and fake.created and v['absence_validated']is True and v['raw_scan']==raw and set(saved)=={'raw-scan.json','root-one-shot-absence.json','outcome.json'}and saved['outcome.json']==v
check('mocked full success writes exact raw projection outcome',True,success_main)
def before_main():
    code,v,saved,fake=lifecycle('before',activation_change=lambda a:a.__setitem__('actual_preparation_accepted',False));assert code==1 and not fake.created and saved=={}and v['raw_scan_available']is False
check('pre-output failure reports no fabricated scan',True,before_main)
def refused_main():
    code,v,saved,fake=lifecycle('refusal',scan=scan_refusal);assert code==1 and fake.created and v['raw_scan']==rejected and v['raw_scan_available']is True and set(saved)=={'raw-scan.json','outcome.json'}and saved['outcome.json']==v
check('GroupScanRefusal main retains full raw report',True,refused_main)
def control_main():
    scan=copy.deepcopy(raw);scan['observations']=[row(20000,1)]
    code,v,saved,fake=lifecycle('control',scan=scan);assert code==1 and v['raw_scan']==scan and set(saved)=={'raw-scan.json','outcome.json'}and not v['absence_validated']
check('control PID refusal retains raw without projection',True,control_main)
def raw_write_failure():
    code,v,saved,fake=lifecycle('write',save_failure='raw-scan.json');assert code==1 and v['raw_scan']==raw and v['raw_scan_available']is True and set(saved)=={'outcome.json'}
check('raw file write failure preserves report in outcome',True,raw_write_failure)
def outcome_write_failure():
    code,v,saved,fake=lifecycle('write',save_failure='outcome.json');assert code==1 and v['raw_scan']==raw and v['absence_validated']is False and v['status']=='failed'and set(saved)=={'raw-scan.json','root-one-shot-absence.json'}
check('outcome write failure prints complete raw failed result',True,outcome_write_failure)
def append_order():
    p=copy.deepcopy(prepared)
    high=[dict(v,pid=200000+i,pgrp=200000+i)for i,v in enumerate(p['leaders'][:234])]
    lower=[dict(p['leaders'][234],pid=46300,pgrp=46300),dict(p['leaders'][235],pid=55349,pgrp=55349)]
    p['leaders']=high+lower
    assert p['leaders']!=sorted(p['leaders'],key=lambda v:v['pid'])
    scan=copy.deepcopy(raw);scan['groups']=sorted(v['pgrp']for v in p['leaders'])
    direct={**scan,'schema':ns['ABSENCE_SCHEMA'],'issuer':'root','leaders':p['leaders'],'required_absent_pids':p['required_absent_pids'],'proof_acceptance':False,'full_port_complete':False}
    r['validate_absence'](direct,p['leaders'],p['required_absent_pids'],r['utc'](p['latest_history_utc']),now,legacy,ns['ABSENCE_SCHEMA'])
    got=run_scan(p,scan)
    assert got['leaders']==p['leaders'] and got['leaders'] is p['leaders'],'V2 must retain append order without rewriting prepared result'
check('actual-like234 baseline high PIDs then two lower append receipts; exact V8 accepts unchanged order',True,append_order)
result={'schema':'persistent_string_promotion_final_absence_fictional_checks_v2','total':len(cases),'positive':sum(x['accepted']for x in cases),'refusal':sum(not x['accepted']for x in cases),'cases':cases,'actual_process_scan':False,'actual_activation_or_prepared_reads':False,'actual_resource_or_toolchain_calls':False,'proof_acceptance':False,'full_port_complete':False}
with(Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-absence-independent-source-v2/author-reproduction-results.json')).open('xb')as f:f.write((json.dumps(result,sort_keys=True,indent=2)+'\n').encode())
print(json.dumps({k:v for k,v in result.items()if k!='cases'}))
