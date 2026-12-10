"""Real pinned scanner/validators over fictional proc entries and mocked collector I/O.

Only explicitly supplied candidate and fixed source dependencies are read before
the tests. No actual preparation, activation, process scan or resource call occurs.
"""
import contextlib
import copy
import datetime
import hashlib
import io
import json
from pathlib import Path
import sys
import types

SOURCE=Path(sys.argv[1]);EXPECTED=sys.argv[2]
source=SOURCE.read_bytes();assert hashlib.sha256(source).hexdigest()==EXPECTED
C={'__name__':'_independent_absence_collector','__file__':str(SOURCE)}
exec(compile(source,str(SOURCE),'exec',dont_inherit=True,optimize=0),C)
outer,h,recovery,legacy=C['load_sources']()
real_scan=h['scan_groups']
stamp='2035-01-01T00:00:03+00:00'
now=datetime.datetime.fromisoformat('2035-01-01T00:00:04+00:00')
h['utc']=lambda:stamp
def leader(pid):return dict(pid=pid,pgrp=pid,ppid=999,rss_bytes=0,start_ticks=pid,state='S')
leaders=[leader(200000+i)for i in range(234)]+[leader(46300),leader(55349)]
pids=list(range(90000,90020))
history={'fictional_append_order_fixture':True,'proof_acceptance':False,'full_port_complete':False}
hr=(json.dumps(history,indent=2,sort_keys=True)+'\n').encode();hs=hashlib.sha256(hr).hexdigest()
prepared={'schema':'persistent_string_promotion_v8_boundary_preparation_v1','history':history,
 'history_ref':{'path':str(C['HISTORY']),'sha256':hs},'complete_input_refs':{str(C['HISTORY']):hs},
 'leaders':leaders,'required_absent_pids':pids,'latest_history_utc':'2035-01-01T00:00:00+00:00',
 'post_disposition_sessions':[72360,87689],'archive_representation':{'fictional':True},
 'physical_identity_or_current_absence_observed':False,'gate_issued':False,'compiler_launch_authorized':False,
 'proof_acceptance':False,'full_port_complete':False}
def proc_stat(pid=1,pgrp=1,comm='fictional',state='S',field_change=None):
 fields=['0']*50;fields[0]=state;fields[1]='0';fields[2]=str(pgrp);fields[3]='1';fields[19]='1'
 if field_change:field_change(fields)
 return str(pid)+' ('+comm+') '+' '.join(fields)+'\n'
class Entry:
 def __init__(self,name,raw=None,error=None):self.name=name;self.raw=raw;self.error=error
 def __truediv__(self,name):assert name=='stat';return self
 def read_text(self):
  if self.error:raise self.error
  return self.raw
class Proc:
 def __init__(self,entries,error=None):self.entries=entries;self.error=error
 def iterdir(self):
  if self.error:raise self.error
  return iter(self.entries)
def scan(proc,prep=prepared):
 retained=[];helpers=dict(h);helpers['scan_groups']=lambda ls:real_scan(ls,proc)
 try:
  result=C['scan_and_validate'](prep,helpers,recovery,legacy,lambda x:retained.append(copy.deepcopy(x)),lambda:now)
 except BaseException as error:
  assert len(retained)==1,'complete raw report must precede any scan-derived refusal'
  return None,retained[0],error
 return result,retained[0],None
CASES=[]
def yes(name,fn):fn();CASES.append({'name':name,'kind':'positive','passed':True})
def no(name,proc,expected):
 result,raw,error=scan(proc)
 assert result is None and error is not None,name
 expected(raw,error);CASES.append({'name':name,'kind':'refusal','passed':True})
def check(value):
 if not value:raise AssertionError('independent collector assertion')
def success():
 result,raw,error=scan(Proc([Entry('1',proc_stat()),Entry('self',error=AssertionError('nonnumeric entry opened'))]))
 assert error is None and len(result)==13 and len(raw)==7
 assert result['leaders']==leaders and result['leaders']!=sorted(leaders,key=h['identity_key'])
 assert result['groups']==sorted(v['pgrp']for v in leaders) and result['required_absent_pids']==pids
 assert result['observations']==raw['observations'] and len(raw['observations'])==1
def odd_comm():
 result,raw,error=scan(Proc([Entry('1',proc_stat(comm='spaces ) embedded\nline'))]))
 assert error is None and raw['observations'][0]['raw_stat']==proc_stat(comm='spaces ) embedded\nline')

def lifecycle(*,read_fail=None,save_fails=(),exists=False,stale_second=False,proc=None):
 saved={};reads={};events=[]
 prep_raw=json.dumps(prepared).encode();prep_sha=hashlib.sha256(prep_raw).hexdigest()
 review={'source_review_passed':True,'blocking_findings':[],'checked_files':{str(C['SELF']):EXPECTED,**C['SOURCE_PINS']},'proof_acceptance':False,'full_port_complete':False}
 review_raw=json.dumps(review).encode();review_sha=hashlib.sha256(review_raw).hexdigest()
 activation={'schema':'persistent_string_promotion_final_absence_root_disposition_v1','issuer':'root',
  'issued_utc':'2035-01-01T00:00:04+00:00','source':C['reference'](C['SELF'],EXPECTED),
  'root_source_review':C['reference'](C['ROOT_REVIEW'],review_sha),'prepared_result':C['reference'](C['PREPARED'],prep_sha),
  'actual_preparation_accepted':True,'no_intervening_command_jobs':True,'proof_acceptance':False,'full_port_complete':False}
 activation_raw=json.dumps(activation).encode();activation_sha=hashlib.sha256(activation_raw).hexdigest()
 buffers={str(C['SELF']):source,str(C['ROOT_REVIEW']):review_raw,str(C['PREPARED']):prep_raw,str(C['ACTIVATION']):activation_raw}
 def read(path,digest):
  path=str(path);reads[path]=reads.get(path,0)+1;events.append(('read',path,reads[path]))
  if read_fail==(path,reads[path]):raise OSError('fictional read refusal')
  raw=buffers[path];assert hashlib.sha256(raw).hexdigest()==digest;return raw
 class Out:
  created=False
  def mkdir(self,exist_ok):
   assert exist_ok is False;events.append(('mkdir',))
   if exists:raise FileExistsError('fictional existing destination')
   self.created=True
 out=Out();helpers=dict(h)
 def collect(ls):events.append(('scan',));return real_scan(ls,proc or Proc([Entry('1',proc_stat())]))
 helpers['scan_groups']=collect
 def save(name,value):
  events.append(('save',name))
  if name in save_fails:raise OSError('fictional save refusal '+name)
  assert name not in saved;saved[name]=copy.deepcopy(value)
  return {'path':'/fictional/'+name,'sha256':hashlib.sha256(C['encode'](value)).hexdigest()}
 clock_calls=[0]
 def clock():
  clock_calls[0]+=1
  return now+datetime.timedelta(seconds=121)if stale_second and clock_calls[0]>=3 else now
 old={k:C[k]for k in ['load_sources','save','timestamp','sys','OUT']}
 C.update(load_sources=lambda:({'checked':read},helpers,recovery,legacy),save=save,timestamp=clock,
          sys=types.SimpleNamespace(argv=['collector',EXPECTED,activation_sha]),OUT=out)
 stream=io.StringIO()
 try:
  with contextlib.redirect_stdout(stream):code=C['main']()
 finally:C.update(old)
 outcome=json.loads(stream.getvalue())
 assert outcome['actual_preparation_revalidated']is False and outcome['command_child_spawned']is False
 assert outcome['compiler_launch_authorized']is False and outcome['proof_acceptance']is False and outcome['full_port_complete']is False
 return code,outcome,saved,out,events
def no_scan_failure(**kw):
 code,outcome,saved,out,events=lifecycle(**kw)
 assert code==1 and outcome['raw_scan_available']is False and outcome['raw_scan']is None
 assert not any(e[0]=='scan'for e in events)
 assert outcome['absence_validated']is False
def raw_preserved_failure(**kw):
 code,outcome,saved,out,events=lifecycle(**kw)
 assert code==1 and outcome['raw_scan_available']is True and outcome['raw_scan']is not None
 assert set(outcome['raw_scan'])==set('started_utc finished_utc groups observations members errors disappeared'.split())
 assert outcome['absence_validated']is False

yes('complete authentic append-order vector retained',success)
yes('strict real scanner accepts complex Linux comm framing',odd_comm)
no('directory traversal refusal retains report',Proc([],OSError('fictional traversal')),lambda raw,error:check(bool(raw['errors'])and raw['observations']==[]))
no('disappeared process retains complete report',Proc([Entry('1',error=FileNotFoundError('fictional missing'))]),lambda raw,error:check(raw['disappeared']==[1]))
no('process lookup disappearance retained',Proc([Entry('1',error=ProcessLookupError('fictional missing'))]),lambda raw,error:check(raw['disappeared']==[1]))
no('bad noncanonical numeric process entry',Proc([Entry('01',proc_stat())]),lambda raw,error:check(raw['errors'][0]['entry_name']=='01'))
no('nonASCII numeric process entry',Proc([Entry('١',proc_stat())]),lambda raw,error:check(raw['errors'][0]['entry_name']=='١'))
no('duplicate process entry retains earlier observation',Proc([Entry('1',proc_stat()),Entry('1',proc_stat())]),lambda raw,error:check(len(raw['observations'])==1 and bool(raw['errors'])))
no('PID/header disagreement retained',Proc([Entry('2',proc_stat())]),lambda raw,error:check(raw['errors'][0]['raw_stat']==proc_stat()))
no('invalid numeric raw tail retained',Proc([Entry('1',proc_stat(field_change=lambda f:f.__setitem__(49,'bad')))]),lambda raw,error:check('bad'in raw['errors'][0]['raw_stat']))
no('known group refused by actual scanner',Proc([Entry('1',proc_stat(pgrp=46300))]),lambda raw,error:check(len(raw['members'])==1))
no('known control outside groups refused by collector',Proc([Entry(str(pids[0]),proc_stat(pid=pids[0]))]),lambda raw,error:check(raw['members']==[]and str(error)=='known control PID remains'))
no('NUL in comm refused by unchanged full V6 validator',Proc([Entry('1',proc_stat(comm='bad\x00name'))]),lambda raw,error:check(raw['errors']==[]and str(error)=='invalid stat bytes'))
no('empty process observations refused',Proc([Entry('self',error=AssertionError('must not open'))]),lambda raw,error:check(raw['observations']==[]))
yes('protected source read failure creates no scan',lambda:no_scan_failure(read_fail=(str(C['SELF']),1)))
yes('protected initial activation read failure creates no scan',lambda:no_scan_failure(read_fail=(str(C['ACTIVATION']),1)))
yes('protected initial prepared read failure creates no scan',lambda:no_scan_failure(read_fail=(str(C['PREPARED']),1)))
yes('exclusive destination failure prevents scan',lambda:no_scan_failure(exists=True))
yes('activation reread failure prevents scan',lambda:no_scan_failure(read_fail=(str(C['ACTIVATION']),2)))
yes('prepared reread failure prevents scan',lambda:no_scan_failure(read_fail=(str(C['PREPARED']),2)))
yes('second freshness check prevents stale scan',lambda:no_scan_failure(stale_second=True))
yes('projection file failure retains raw failed outcome',lambda:raw_preserved_failure(save_fails=('root-one-shot-absence.json',)))
yes('raw and outcome write failures still print full report',lambda:raw_preserved_failure(save_fails=('raw-scan.json','outcome.json')))
yes('group refusal plus raw file failure prints full report',lambda:raw_preserved_failure(save_fails=('raw-scan.json',),proc=Proc([Entry('1',proc_stat(pgrp=46300))])))
yes('late outcome save failure cannot claim valid absence',lambda:raw_preserved_failure(save_fails=('outcome.json',)))
print(json.dumps({'schema':'persistent_string_promotion_final_absence_independent_fictional_checks_v2',
 'source':{'path':str(SOURCE),'sha256':EXPECTED},'checks':CASES,'check_count':len(CASES),'all_passed':True,
 'pinned_guard_scanner_used_with_fictional_proc_only':True,'actual_process_or_prepared_records_read':False,
 'source_only':True,'proof_acceptance':False,'full_port_complete':False},indent=2,sort_keys=True))
