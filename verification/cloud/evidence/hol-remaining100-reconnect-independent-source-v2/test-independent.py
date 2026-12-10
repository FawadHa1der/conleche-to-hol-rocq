"""Fictional assembly fixtures. No original certificate or runtime record read.

The old-byte hash predicate is explicitly stubbed to reach pure field logic;
these fixtures do not authenticate an actual SHA256 preimage or issue a record.
"""
from pathlib import Path
import ast,copy,datetime,hashlib,json,re,sys,types
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
A=C/'evidence/hol-remaining100-reconnect-source-v2'
O=C/'evidence/hol-remaining100-reconnect-independent-source-v2'
source=(A/'assemble-certificate.py').read_bytes();template=json.loads((A/'certificate-template.json').read_bytes())
tree=ast.parse(source);nodes=[n for n in tree.body if isinstance(n,(ast.Assign,ast.FunctionDef))]
config={}
class FakeHash:
    @staticmethod
    def sha256(data):
        return types.SimpleNamespace(hexdigest=lambda:ns['OLD_CERT_SHA'] if data==config.get('allowed') and not config.get('reject_hash') else '0'*64)
ns={'copy':copy,'datetime':datetime,'hashlib':FakeHash,'json':json,'re':re}
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure-assembler-with-fictional-hash>','exec'),ns)
results=[];blocked=[];BLOCK=True
def audit(event,args):
    if BLOCK and (event in ('open','os.listdir','os.scandir','subprocess.Popen','os.system') or event.startswith('socket.')):
        blocked.append(event);raise AssertionError('prohibited real operation '+event)
sys.addaudithook(audit)
def ref(path,h='a'):return {'path':path,'sha256':h*64}
def fixture():
    old=copy.deepcopy(template)
    for key in ['original_session_start','missing_session_collection','persisted_outer_outcome','source_launcher','producer_plan','producer_result','producer_ledger','known_lower_bound','root_metadata_observation','independent_recovery_review','fresh_absence']:
        old[key]=ref('/fictional/original/'+key)
    old.update(recorded_utc='2026-12-10T14:00:00+00:00',receipt_refs=[ref('/fictional/original/receipt-'+str(i)) for i in range(106)],all_recorded_commands_terminal=True,receipt_exit_codes_all_zero=True,all_later_jobs_listed=True,later_jobs=[],all_known_launcher_pids=[100,200])
    jobs=[]
    for session in [82422,52489,11972]:
        job={'session_id':session,'collection':ref('/fictional/job-'+str(session)+'/collection'),'outcome':ref('/fictional/job-'+str(session)+'/outcome'),'launch_start':ref('/fictional/job-'+str(session)+'/start'),'receipt_refs':[ref('/fictional/job-'+str(session)+'/receipt')],'all_command_receipts_listed':True,'unrecorded_child_group_identity':False}
        job.update(copy.deepcopy(ns['KNOWN'][session]));jobs.append(job)
    return {'old':old,'jobs':jobs,'pids':sorted(set(old['all_known_launcher_pids'])|ns['KNOWN_CONTROLS']),'peer':ref('/fictional/new/peer','b'),'absence':ref('/fictional/new/absence','c'),'time':'2026-12-10T16:00:00+00:00','split':11972}
def case(name,change=lambda f:None,accepted=False):
    config.clear();f=fixture();change(f);raw=json.dumps(f['old'],sort_keys=True).encode();config['allowed']=raw
    before=copy.deepcopy(f)
    try:
        result=ns['assemble'](raw,f['jobs'],f['pids'],f['peer'],f['absence'],f['time'],f['split'])
        assert len(result)==26 and set(result)==ns['FIELDS']
        changed={'recorded_utc','independent_recovery_review','fresh_absence','later_jobs','all_known_launcher_pids'}
        assert all(result[k]==f['old'][k] for k in result if k not in changed)
        assert all(result[k] is False for k in ['direct_tool_terminal_collected','parent_exit_reobserved','proof_acceptance','full_port_complete'])
        assert f==before
        result['later_jobs'][0]['session_id']=999;result['independent_recovery_review']['sha256']='modified'
        assert f==before
        actual=True;error=None
    except (ValueError,TypeError,KeyError,AssertionError) as e:actual=False;error=type(e).__name__+': '+str(e)
    results.append({'name':name,'expected_accept':accepted,'actual_accept':actual,'passed':accepted==actual,'error':error})
case('three required fictional later jobs preserve original21 fields',accepted=True)
def more(f):
    job=copy.deepcopy(f['jobs'][-1]);job['session_id']=90001;job['receipt_refs']=[ref('/fictional/fourth/receipt')];f['jobs'].append(job)
case('complete finite fourth job accepted',more,True)
case('wrong old certificate hash',lambda f:config.__setitem__('reject_hash',True))
case('missing later history',lambda f:f['jobs'].clear())
for i in range(3):case('known later job missing '+str(i),lambda f,i=i:f['jobs'].pop(i))
case('known order changed',lambda f:f['jobs'].reverse())
case('repeated later session',lambda f:f['jobs'].append(copy.deepcopy(f['jobs'][0])))
def original_session(f):more(f);f['jobs'][-1]['session_id']=42729
case('original session cannot become later job',original_session)
for i in range(3):
    for key in ns['KNOWN'][[82422,52489,11972][i]]:
        def changed(f,i=i,k=key):
            value=f['jobs'][i][k]
            (value[0] if isinstance(value,list) else value)['sha256']='f'*64
        case('known anchor changed '+str(i)+' '+key,changed)
for key in ns['JOB_FIELDS']:case('closed later job missing '+key,lambda f,k=key:f['jobs'][2].pop(k))
case('closed later job extra authority',lambda f:f['jobs'][2].__setitem__('accepted',True))
for key,value in [('session_id',True),('session_id',0),('session_id',-1),('all_command_receipts_listed',False),('unrecorded_child_group_identity',True),('receipt_refs',[]),('receipt_refs',None)]:
    case('later job refuses '+key+' '+repr(value),lambda f,k=key,v=value:f['jobs'][2].__setitem__(k,v))
for value in [None,True,52489,11973]:case('split session refuses '+repr(value),lambda f,v=value:f.__setitem__('split',v))
case('old peer cannot be reused',lambda f:f.__setitem__('peer',copy.deepcopy(f['old']['independent_recovery_review'])))
case('old absence cannot be reused',lambda f:f.__setitem__('absence',copy.deepcopy(f['old']['fresh_absence'])))
for path in ['relative','/fictional//peer','/fictional/./peer','/fictional/../peer','/fictional/peer/']:
    case('peer path canonical refusal '+path,lambda f,p=path:f['peer'].__setitem__('path',p))
case('peer digest uppercase',lambda f:f['peer'].__setitem__('sha256','A'*64))
case('peer descriptor extra key',lambda f:f['peer'].__setitem__('authority',True))
case('old PID omitted',lambda f:f['pids'].remove(100))
for pid in sorted(ns['KNOWN_CONTROLS']):case('known control omitted '+str(pid),lambda f,pid=pid:f['pids'].remove(pid))
case('PID vector unsorted',lambda f:f['pids'].reverse())
case('PID vector duplicate',lambda f:f['pids'].append(f['pids'][-1]))
case('PID boolean forbidden',lambda f:f['pids'].insert(0,True))
for value in ['2026-12-10 16:00:00 UTC','2026-12-10T16:00:00','2026-12-10T16:00:00+01:00',None]:
    case('issue UTC constraint '+repr(value),lambda f,v=value:f.__setitem__('time',v))
for key in ['direct_tool_terminal_collected','parent_exit_reobserved','proof_acceptance','full_port_complete']:
    case('old protected flag cannot broaden '+key,lambda f,k=key:f['old'].__setitem__(k,True))
case('old schema wrong',lambda f:f['old'].__setitem__('schema','other'))
case('old issuer wrong',lambda f:f['old'].__setitem__('issuer','peer'))
case('old session wrong',lambda f:f['old'].__setitem__('session_id',99))
case('old closed fields extra',lambda f:f['old'].__setitem__('extra',None))
case('old scope cannot broaden',lambda f:f['old'].__setitem__('admission_scope','compiler'))

def records():
    return [{'launch_start':{'launcher_pid':a},'outcome':{'runner_pid':b},'receipts':[{'leader':{'ppid':b}}]} for a,b in [(12574,12577),(19626,19629),(21612,21615)]]
def control_case(name,change=lambda p,r:None,accept=False):
    p=[100,200];r=records();change(p,r)
    try:out=ns['control_pids'](p,r);actual=True;error=None;assert out==sorted(set(out)) and set(p)<=set(out)
    except (ValueError,TypeError,KeyError,AssertionError) as e:actual=False;error=type(e).__name__+': '+str(e)
    results.append({'name':name,'expected_accept':accept,'actual_accept':actual,'passed':accept==actual,'error':error})
control_case('pure control union includes all six known controls',accept=True)
control_case('all further explicit controls retained',lambda p,r:r[0]['outcome'].__setitem__('producer_pid',98765),True)
control_case('missing third control records',lambda p,r:r.pop())
for value in [0,-1,True,None]:
    control_case('receipt parent PID invalid '+repr(value),lambda p,r,v=value:r[0]['receipts'][0]['leader'].__setitem__('ppid',v))
control_case('old PID bool invalid',lambda p,r:p.append(True))
BLOCK=False
report={'schema':'hol_remaining100_reconnect_v2_independent_fictional_assembly_checks','cases':len(results),'passed':sum(x['passed'] for x in results),'results':results,'forbidden_operation_attempts':blocked,'original_certificate_bytes_not_read':True,'old_SHA_predicate_stubbed_not_real_preimage_validation':True,'actual_certificate_issued':False,'guard_or_runtime_provider_executed':False,'proof_acceptance':False,'full_port_complete':False}
(O/'independent-result.json').open('x').write(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:report[k] for k in ['cases','passed','forbidden_operation_attempts']}))
if report['cases']!=report['passed'] or blocked:raise SystemExit(1)
