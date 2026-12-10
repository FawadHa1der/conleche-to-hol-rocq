"""Fictional metadata/loader APIs only; no preparer main or real provider calls."""
from pathlib import Path,PurePosixPath
import ast,copy,datetime,hashlib,json,re,sys,types,symtable,builtins
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
O=C/'evidence/hol-completed-audit-root-preparer-independent-v3'
source=(C/'evidence/prepare-hol-completed-audit-root-v3.py').read_bytes()
loader=(C/'evidence/prepare-hol-completed-audit-root-v3-loader.py').read_bytes()
guard=(C/'evidence/guard-hol-remaining100-completed-audit-v3.py').read_bytes()
recipe=json.loads((C/'hol-remaining100-completed-audit-launch-recipe-v3.json').read_bytes())
tree=ast.parse(source);ltree=ast.parse(loader)
selected={'require','same','strict_json','ref','nested_refs','nested_control_maps','collect_later_inputs','validate_reviews'}
nodes=[n for n in tree.body if isinstance(n,ast.Assign) or isinstance(n,ast.FunctionDef) and n.name in selected]
ns={'Path':PurePosixPath,'json':json,'re':re};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure-selected-preparer>','exec'),ns)
loadercode=compile(ast.Module(body=[n for n in ltree.body if not isinstance(n,(ast.Import,ast.ImportFrom,ast.FunctionDef))],type_ignores=[]),'<mocked-preparer-loader>','exec')
results=[];blocked=[];BLOCK=True
def audit(event,args):
    if BLOCK and (event in ('open','os.listdir','os.scandir','subprocess.Popen','os.system') or event.startswith('socket.')):
        blocked.append(event);raise AssertionError('prohibited real operation '+event)
sys.addaudithook(audit)
def record(name,good,error=None):results.append({'name':name,'passed':bool(good),'error':error})
class Snapshot:
    def __init__(self):self.files={};self.docs={};self.reads=[]
    def add(self,p,h):
        r=ns['ref'](p,h);p=r['path'];assert p not in self.files or self.files[p]==h,'fictional conflicting pin';self.files[p]=h
    def merge(self,m):
        if type(m) is not dict:raise ValueError('fictional pin map required')
        for p,h in m.items():self.add(p,h)
    def document(self,r):
        self.add(r['path'],r['sha256']);self.reads.append(r['path']);return self.docs[r['path']]
    def json(self,p,h):return self.document({'path':str(p),'sha256':h})
def descriptor(p,h='a'):return {'path':str(p),'sha256':h*64}
def fixture():
    s=Snapshot();keys='original_session_start missing_session_collection persisted_outer_outcome source_launcher producer_plan producer_result producer_ledger known_lower_bound root_metadata_observation independent_recovery_review'.split()
    cert={k:descriptor('/fictional/original/'+k) for k in keys}
    cert['receipt_refs']=[descriptor('/fictional/original/receipt-'+str(i)) for i in range(106)]
    cert['all_known_launcher_pids']=[12574,12577,4321]
    failed={'session_id':82422,'collection':copy.deepcopy(ns['FAILED_COLLECTION']),'outcome':descriptor('/fictional/failed/outcome.json'),'launch_start':descriptor('/fictional/failed/start.json'),'receipt_refs':[copy.deepcopy(ns['FAILED_RECEIPT'])]}
    cert['later_jobs']=[failed]
    s.docs[failed['collection']['path']]={'launcher_pid':12574,'runner_pid':12577,'control':descriptor(ns['CLOUD']/'evidence/fictional-a.json')}
    s.docs[failed['outcome']['path']]={'launcher_pid':12574,'runner_pid':12577}
    s.docs[failed['launch_start']['path']]={'launcher_pid':12574}
    attempt=PurePosixPath(ns['FAILED_RECEIPT']['path']).parent
    receipt={'inputs':{'/fictional/input.bin':'b'*64},'outputs':{'/fictional/output.bin':'c'*64},'evidence_files':{'request.json':'d'*64,'command.log':'e'*64}}
    s.docs[ns['FAILED_RECEIPT']['path']]=receipt
    s.docs[str(attempt/'request.json')]={'inputs':copy.deepcopy(receipt['inputs'])}
    a=str(ns['CLOUD']/'evidence/fictional-a.json');b=str(ns['CLOUD']/'evidence/fictional-b.json')
    s.docs[a]={'next':descriptor(b),'checked_files':{'/fictional/mapped.json':'f'*64},'external':descriptor('/external/explicit-control.json')}
    s.docs[b]={'back':descriptor(a)}
    return s,cert
def later_case(name,change=lambda s,c:None,accept=False):
    s,c=fixture();change(s,c)
    try:
        summary=ns['collect_later_inputs'](s,c,PurePosixPath('/fictional/baseline.json'));accepted=True;error=None
        assert summary['later_job_count']==len(c['later_jobs'])
        assert summary['later_receipt_count']==sum(len(j['receipt_refs']) for j in c['later_jobs'])
        assert '/fictional/input.bin' in s.files and '/fictional/output.bin' in s.files
        assert '/fictional/mapped.json' in s.files and '/external/explicit-control.json' in s.files
        assert '/fictional/mapped.json' not in s.reads and '/external/explicit-control.json' not in s.reads
        assert not any(p.startswith('/fictional/original/') for p in s.reads)
        assert s.reads.count(str(ns['CLOUD']/'evidence/fictional-a.json'))==1
    except (ValueError,TypeError,KeyError,AssertionError) as e:accepted=False;error=type(e).__name__+': '+str(e)
    record(name,accepted==accept,error)
later_case('finite declared union and repository cycle terminate',accept=True)
def add_later(s,c):
    job={'session_id':98765,'collection':descriptor('/fictional/next/collection.json'),'outcome':descriptor('/fictional/next/outcome.json'),'launch_start':descriptor('/fictional/next/start.json'),'receipt_refs':[descriptor('/fictional/next/receipt.json')]}
    c['later_jobs'].append(job)
    for k in ['collection','outcome','launch_start']:s.docs[job[k]['path']]={'launcher_pid':4321}
    s.docs[job['receipt_refs'][0]['path']]={'inputs':{},'outputs':{},'evidence_files':{}}
later_case('dynamic second later job and receipt',add_later,True)
later_case('missing known failed session',lambda s,c:c['later_jobs'].clear())
later_case('duplicate known failed session',lambda s,c:c['later_jobs'].append(copy.deepcopy(c['later_jobs'][0])))
later_case('failed collection substitution',lambda s,c:c['later_jobs'][0]['collection'].__setitem__('sha256','f'*64))
later_case('failed receipt omission',lambda s,c:c['later_jobs'][0].__setitem__('receipt_refs',[]))
later_case('failed receipt substitution',lambda s,c:c['later_jobs'][0]['receipt_refs'][0].__setitem__('sha256','f'*64))
for pid in [12574,12577]:later_case('known failed PID missing '+str(pid),lambda s,c,pid=pid:c['all_known_launcher_pids'].remove(pid))
later_case('later control PID missing',lambda s,c:s.docs[c['later_jobs'][0]['launch_start']['path']].__setitem__('producer_pid',9999))
later_case('later control PID bool',lambda s,c:s.docs[c['later_jobs'][0]['launch_start']['path']].__setitem__('producer_pid',True))
later_case('request input mismatch',lambda s,c:s.docs[str(PurePosixPath(ns['FAILED_RECEIPT']['path']).parent/'request.json')].__setitem__('inputs',{}))
for filename in ['../escape','nested/file','/absolute','..']:
    later_case('nonlocal evidence filename '+filename,lambda s,c,x=filename:s.docs[ns['FAILED_RECEIPT']['path']]['evidence_files'].__setitem__(x,'f'*64))
later_case('conflicting explicit maps',lambda s,c:s.docs[ns['FAILED_RECEIPT']['path']]['outputs'].__setitem__('/fictional/input.bin','f'*64))
later_case('nested descriptor malformed hash',lambda s,c:s.docs[str(ns['CLOUD']/'evidence/fictional-a.json')]['external'].__setitem__('sha256','bad'))

def reviews():
    sr=descriptor(ns['SOURCE_REVIEW'],'1');orr=descriptor(ns['OUTER_REVIEW'],'2');peer=descriptor('/fictional/peer.json','3')
    source_review={'schema':'hol_remaining100_completed_audit_root_source_review_v3','source_review_passed':True,'blocking_findings':[],'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,'checked_files':{**recipe['pure_helper_pins'],str(ns['RECIPE']):ns['RECIPE_SHA'],str(ns['GUARD']):ns['GUARD_SHA']}}
    outer={'schema':'hol_remaining100_completed_audit_outer_root_source_review_v2','issuer':'root','recorded_utc':'fictional','source_review_passed':True,'blocking_findings':[],'checked_files':{str(ns['RECIPE']):ns['RECIPE_SHA'],str(ns['GUARD']):ns['GUARD_SHA'],sr['path']:sr['sha256'],str(ns['OUTER_LOADER']):ns['OUTER_LOADER_SHA'],peer['path']:peer['sha256'],recipe['template_binder']['path']:recipe['template_binder']['sha256'],recipe['runner']['path']:recipe['runner']['sha256']},'independent_source_review':peer,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    return sr,source_review,orr,outer
def review_case(name,mutate=lambda a,b,c,d:None,accept=False):
    args=reviews();mutate(*args)
    try:ns['validate_reviews'](recipe,*args);accepted=True;error=None
    except (ValueError,TypeError,KeyError) as e:accepted=False;error=type(e).__name__+': '+str(e)
    record(name,accepted==accept,error)
review_case('exact fictional review closure',accept=True)
for k in ['execution_authorization','proof_acceptance','full_port_complete']:
    review_case('guard review refuses '+k,lambda a,b,c,d,k=k:b.__setitem__(k,True))
    review_case('outer review refuses '+k,lambda a,b,c,d,k=k:d.__setitem__(k,True))
review_case('source path substitution',lambda a,b,c,d:a.__setitem__('path','/fictional/other'))
review_case('outer path substitution',lambda a,b,c,d:c.__setitem__('path','/fictional/other'))
review_case('outer extra authority key',lambda a,b,c,d:d.__setitem__('actual_launch',True))
review_case('outer missing peer pin',lambda a,b,c,d:d['checked_files'].pop(d['independent_source_review']['path']))
review_case('outer substituted guard review',lambda a,b,c,d:d['checked_files'].__setitem__(a['path'],'f'*64))
review_case('outer missing loader pin',lambda a,b,c,d:d['checked_files'].pop(str(ns['OUTER_LOADER'])))
review_case('guard missing helper pin',lambda a,b,c,d:b['checked_files'].pop(next(iter(recipe['pure_helper_pins']))))

for mode in ['pass','interpreter','isolated','ignore_environment','no_user_site','optimize','bytecode','orig-flags','orig-text','loader-bytes','target-hash','PYTHONPATH','LD_PRELOAD','DYLD_FOO']:
    events=[];flags=types.SimpleNamespace(isolated=1,ignore_environment=1,no_user_site=1,optimize=0)
    if mode in ['isolated','ignore_environment','no_user_site']:setattr(flags,mode,0)
    if mode=='optimize':flags.optimize=1
    supplied=loader.decode() if mode!='orig-text' else 'different retained text'
    argv=[recipe['python']['path'],'-I','-B','-c',supplied]
    if mode=='orig-flags':argv[1]='-B'
    fs=types.SimpleNamespace(flags=flags,dont_write_bytecode=mode!='bytecode',executable=recipe['python']['path'] if mode!='interpreter' else '/fictional/python',orig_argv=argv)
    class P(PurePosixPath):
        def resolve(self,strict=True):return self
    def read(p,h):
        events.append(('read',str(p)))
        if str(p)==str(ns['SELF_LOADER']):
            if mode=='loader-bytes' or h!=hashlib.sha256(loader).hexdigest():raise ValueError('fictional loader hash mismatch')
            return loader
        if str(p)==str(ns['SELF']):
            if mode=='target-hash':raise ValueError('fictional helper hash mismatch')
            assert h==hashlib.sha256(source).hexdigest();return source
        return b'fictional interpreter'
    def compiler(content,path,kind,**kw):assert content is source and kw=={'dont_inherit':True,'optimize':0};return content
    def dispatcher(content,g):
        assert content is source and g['_READ_CHECKED'] is read and g['_PREPARER_LOADER_REF']['sha256']==hashlib.sha256(loader).hexdigest();events.append(('dispatch',))
    environment={mode:'fictional'} if mode in ['PYTHONPATH','LD_PRELOAD','DYLD_FOO'] else {}
    env={'Path':P,'sys':fs,'os':types.SimpleNamespace(environ=environment),'hashlib':hashlib,'require':ns['require'],'regular_bytes':read,'compile':compiler,'exec':dispatcher}
    error=None
    try:exec(loadercode,env)
    except (ValueError,AssertionError) as e:error=type(e).__name__+': '+str(e)
    record('mocked exact preparer loader '+mode,error is None and ('dispatch',) in events if mode=='pass' else error is not None and ('dispatch',) not in events,error)

# Verify selected guard functions have no undeclared module globals, without executing them.
load=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='load_functions')
selected_guard=ast.literal_eval(next(n.value for n in ast.walk(load) if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='names' for t in n.targets)))
gt=ast.parse(guard);defined=set(selected_guard)|{'Path','datetime','hashlib','os','re','stat','__name__','__file__'}|set(vars(builtins))
for n in gt.body:
    if isinstance(n,ast.Assign):
        defined.update(t.id for t in n.targets if isinstance(t,ast.Name))
missing=set()
def globals_in(table):
    out={s.get_name() for s in table.get_symbols() if s.is_global() and s.is_referenced()}
    for child in table.get_children():out|=globals_in(child)
    return out
for table in symtable.symtable(guard.decode(),'<guard-source>','exec').get_children():
    if table.get_name() in selected_guard:missing|=globals_in(table)-defined
record('selected guard source global closure complete',not missing,str(sorted(missing)))
BLOCK=False
report={'schema':'hol_completed_audit_preparer_v3_independent_pure_checks','cases':len(results),'passed':sum(x['passed'] for x in results),'results':results,'forbidden_operation_attempts':blocked,'all_metadata_documents_and_IO_fictional':True,'fake_digest_labels_not_actual_hash_preimages':True,'actual_preparer_main_guard_resource_process_lock_or_artifact_call':False,'proof_acceptance':False,'full_port_complete':False}
(O/'independent-result.json').open('x').write(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:report[k] for k in ['cases','passed','forbidden_operation_attempts']}))
if report['cases']!=report['passed'] or blocked:raise SystemExit(1)
