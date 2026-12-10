"""Independent source/fictional interface tests; no operational path is opened.

The exact migration source is the sole production file read. Fictional SHA
constants apply only to this private executed namespace. The old recipe
predicate is explicitly a routing spy, not an assertion of old authority.
"""
import ast, copy, hashlib, json, re
from pathlib import Path, PurePosixPath

HERE=Path(__file__).parent
SOURCE=HERE.parent/'persistent-string-promotion-recovery-gate-source-v10/source_migration.py'
EXPECTED='54e6e9cfcd1ad403185e9bf238d5f5e919f1e5712b513945e311672dce9aecd5'
raw=SOURCE.read_bytes(); assert hashlib.sha256(raw).hexdigest()==EXPECTED
tree=ast.parse(raw)
def sha(b): return hashlib.sha256(b).hexdigest()
def enc(v): return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def need(v,m):
    if not v: raise ValueError(m)
def same(a,b):
    if type(a) is not type(b): return False
    if type(a) is dict: return a.keys()==b.keys() and all(same(a[k],b[k]) for k in a)
    if type(a) is list: return len(a)==len(b) and all(same(x,y) for x,y in zip(a,b))
    return a==b
ROOT=PurePosixPath('/workspace/conleche-to-hol-rocq'); CLOUD=ROOT/'verification/cloud'
ns={'Path':PurePosixPath,'ROOT':ROOT,'CLOUD':CLOUD,'require':need,'same_json':same,'re':re,'json':json,'hashlib':hashlib}
exec(compile(raw,str(SOURCE),'exec'),ns)
assert ns['V10_OLD_SHA']=='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'
assert ns['V10_NEW_SHA']=='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
OLD=ns['V10_OLD_SOURCE']; BEFORE=ns['V10_BEFORE_SOURCE']; MANIFEST=ns['V10_MANIFEST']
ARCHIVE=str(PurePosixPath(MANIFEST).parent/'whole-failed-generation.tar.gz')
ns['V10_OLD_SHA']=sha(b'{"old":true}')
ns['V10_NEW_SHA']=sha(b'new fictional proof')
OLD_SHA=ns['V10_OLD_SHA']; NEW_SHA=ns['V10_NEW_SHA']; View=ns['V10HistoricalSourceView']
cases=[]
def good(name,call): call(); cases.append({'name':name,'expected':'pass','passed':True})
def bad(name,call):
    try: call()
    except (ValueError,KeyError,TypeError): cases.append({'name':name,'expected':'refusal','passed':True}); return
    raise AssertionError('unexpected acceptance: '+name)
class Reader:
    def __init__(self):
        self.buffers={BEFORE:b'{"old":true}',OLD:b'new fictional proof',ARCHIVE:b'fictional archive','/fictional/unrelated':b'other'}
        self.files={};self.inputs={};self.events=[]
    def get(self,p,h):
        p=str(p);need(p in self.buffers and sha(self.buffers[p])==h,'fictional bytes mismatch')
        self.files[p]=h; self.inputs[p]=(h,None);self.events.append((p,h));return self.buffers[p]
    def file(self,p,h=None): self.get(p,h);return h
    def bind(self,p,h,retain=True,gate=False):
        need(gate is False,'ordinary bind'); b=self.get(p,h);return b if retain else None
    def json(self,p,h=None): return json.loads(self.get(p,h))
    def put(self,p,value):
        self.buffers[p]=enc(value);return {'path':p,'sha256':sha(self.buffers[p])}
def provenance():
    return {'schema':'persistent_string_promotion_v10_historical_source_provenance_v1',
            'manifest':{'path':MANIFEST,'sha256':'a'*64},
            'archive':{'path':ARCHIVE,'sha256':sha(b'fictional archive')},
            'before_source':{'path':BEFORE,'sha256':OLD_SHA}}
def make(mode):
    r=Reader();v=View(r,mode,provenance());return r,v
def observed(mode):
    r,v=make(mode); files=r.files;inputs=r.inputs
    v.file(OLD,OLD_SHA);v.map({OLD:OLD_SHA,'/fictional/unrelated':sha(b'other')})
    need(r.files is files and r.inputs is inputs,'backend maps replaced')
    need(OLD not in r.files and r.files[BEFORE]==OLD_SHA,'invented canonical old observation')
    need(v.json(OLD,OLD_SHA)=={'old':True},'json does not authenticate selected bytes')
    need(v.descriptor({'path':OLD,'sha256':OLD_SHA})=={'old':True},'descriptor route')
    r.file(OLD,NEW_SHA)
    need(r.files[OLD]==NEW_SHA and r.files[BEFORE]==OLD_SHA,'historical/current observations not separate')
    if mode=='bound':need(v.bind(OLD,OLD_SHA)==b'{"old":true}','bind did not retain selected bytes')
for mode in ('bound','snapshot'):
    good(mode+' exact real-label observation and independent current hash',lambda m=mode:observed(m))
    for label,call in [
      ('wrong old digest',lambda r,v:v.file(OLD,NEW_SHA)),
      ('old digest omitted',lambda r,v:v.file(OLD)),
      ('before digest wrong',lambda r,v:v.file(BEFORE,NEW_SHA)),
      ('second alias unsupported',lambda r,v:v.file('/fictional/alias',OLD_SHA)),
      ('lexical parent alias unsupported',lambda r,v:v.file(OLD.replace('/rocq/','/rocq/../rocq/'),OLD_SHA)),
      ('retained bytes mutated',lambda r,v:(r.buffers.__setitem__(BEFORE,b'mutated'),v.file(OLD,OLD_SHA))),
      ('unrelated bytes mutated',lambda r,v:(r.buffers.__setitem__('/fictional/unrelated',b'mutated'),v.file('/fictional/unrelated',sha(b'other')))),
      ('map other pin mismatch',lambda r,v:v.map({OLD:OLD_SHA,'/fictional/unrelated':OLD_SHA}))]:
        r,v=make(mode);bad(mode+' '+label,lambda r=r,v=v,c=call:c(r,v))
for mode in ('bound','snapshot'):
    r,v=make(mode)
    bad(mode+' gate bind refused',lambda:v.bind(OLD,OLD_SHA,gate=True))
r,v=make('snapshot');bad('snapshot bind interface refused',lambda:v.bind(OLD,OLD_SHA))
for label,mut in [
 ('missing archive',lambda p:p.pop('archive')),('extra mapping',lambda p:p.__setitem__('second',{})),
 ('wrong before path',lambda p:p['before_source'].__setitem__('path','/fictional/before')),
 ('wrong manifest path',lambda p:p['manifest'].__setitem__('path','/fictional/manifest')),
 ('wrong archive path',lambda p:p['archive'].__setitem__('path','/fictional/archive')),
 ('wrong before hash',lambda p:p['before_source'].__setitem__('sha256',NEW_SHA)),
 ('archive bytes pin wrong',lambda p:p['archive'].__setitem__('sha256','f'*64))]:
    p=provenance();mut(p);bad('provenance '+label,lambda p=p:View(Reader(),'bound',p))

# Entire current-recipe function, with fictional byte-authenticated documents.
# The full old recipe predicate is replaced by a labeled routing spy only.
def current_fixture():
    r=Reader();other=sha(b'other');mods={}
    names=['AguaLArenaPoolCopy0Loop']+['Fictional%03d'%i for i in range(693)]
    for i,n in enumerate(names):
        path='rocq/AguaLArenaPoolCopy0Loop.v' if i==0 else 'fictional/'+n+'.v'
        r.buffers[str(ROOT/path)]=b'new fictional proof' if i==0 else b'other'
        mods[n]={'path':path,'sha256':OLD_SHA if i==0 else other,'imports':['Fictional000']*(10 if i<429 else 9)}
    oldplan={'modules':mods,'order':names};oldpins={n:v['sha256']for n,v in mods.items()}
    newplan=copy.deepcopy(oldplan);newplan['modules']['AguaLArenaPoolCopy0Loop']['sha256']=NEW_SHA
    newpins={**oldpins,'AguaLArenaPoolCopy0Loop':NEW_SHA}
    refs={n:r.put('/fictional/'+n+'.json',v)for n,v in [('oldplan',oldplan),('oldpins',oldpins),('newplan',newplan),('newpins',newpins)]}
    producer={'path':'/fictional/producer.py','sha256':other};basecert={'path':'/fictional/certificate.json','sha256':other}
    r.buffers[producer['path']]=b'other';r.buffers[basecert['path']]=b'other'
    resource={'reserve_gib':7.0};oldreq={'build':'/fictional/oldbuild','plan':refs['oldplan']['path'],'source_pins':refs['oldpins']['path'],'compile_seconds':300.0}
    argv=['python3',producer['path'],'--build',oldreq['build'],'--plan',oldreq['plan'],'--source-pins',oldreq['source_pins']]
    historical={'recipe':{'path':'/fictional/oldrecipe','sha256':'a'*64},'predecessors':{'preserved':'identity'},'resource_contract':resource,'driver_sha256':other,'partial_certificate_sha256':other,'expected_reuse':577,'expected_fresh':117}
    old={'python':{'which_path':'/fictional/python'},'outer_request_expected':oldreq,'command_argv':argv,'plan_sha256':refs['oldplan']['sha256'],'source_pins_sha256':refs['oldpins']['sha256']}
    dest={'build':'/workspace/.proof-native/linux-persistent-string-promotion-v5','log':'/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v5.log','outer_evidence':str(CLOUD/'evidence/persistent-string-promotion-actual-launch-v5'),'boundary_outputs':str(CLOUD/'evidence/persistent-string-promotion-boundary-bindings-v5')}
    request={**oldreq,'build':dest['build'],'plan':refs['newplan']['path'],'source_pins':refs['newpins']['path']}
    requestref=r.put('/fictional/request.json',request)
    newargv=list(argv)
    for flag,key in [('--build','build'),('--plan','plan'),('--source-pins','source_pins')]:newargv[newargv.index(flag)+1]=request[key]
    delta={'only_changed_module':names[0],'old_source_sha256':OLD_SHA,'new_source_sha256':NEW_SHA,'all_other_source_hashes_and_imports_unchanged':True,'old_plan':refs['oldplan'],'old_pins':refs['oldpins'],'new_plan':refs['newplan'],'new_pins':refs['newpins']}
    reuse={'reuse_count':577,'fresh_count':117,'reuse_in_new_topological_order':names[:577],'fresh_compile_in_order':names[577:]}
    for k in ('actual_origin_receipt_chain_replayed','current_original_artifact_bytes_rehashed','failed_extension_reuse_authorized','proof_acceptance','full_port_complete'):reuse[k]=False
    recipe={'schema':'persistent_string_promotion_v5_recovery_source_plan_v1','producer':producer,'baseline_partial_result':basecert,'resource_contract':resource,'expected_reuse':577,'expected_fresh':117,'destinations':dest,'command_argv':newargv,'expected_request':requestref,'plan':refs['newplan'],'pins':refs['newpins'],'source_delta':r.put('/fictional/delta.json',delta),'reuse_derivation':r.put('/fictional/reuse.json',reuse),'actual_anchors':{str(i):None for i in range(10)},'source_modules':694,'expected_recursive_kernel_modules':694,'import_edges':6675}
    for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete','ready','actual_job_started','proof_tools_executed','proof_lock_acquired','failed_v4_generation_reusable_or_accepted'):recipe[k]=False
    concrete={'schema':'persistent_string_promotion_v5_inert_recipe_v1','cwd':str(ROOT),'producer_argv':newargv,'resource_contract':resource,'environment':{'PYTHONDONTWRITEBYTECODE':'1'},'python_historical_identity':old['python'],'fresh_build':dest['build'],'proposed_outer_log':dest['log'],'proposed_outer_evidence':dest['outer_evidence'],'proposed_boundary_outputs':dest['boundary_outputs']}
    for k in ('producer','plan','pins','expected_request'):concrete[k]=recipe[k]
    for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete','ready','serial_slot_assigned','outer_launcher_created','fresh_paths_inspected_or_created','python_identity_rechecked_now'):concrete[k]=False
    recipe['concrete_recipe']=r.put('/fictional/concrete.json',concrete)
    reciperef=r.put('/fictional/recipe.json',recipe)
    recovery={'recipe':reciperef,'current_recipe':reciperef,'command_argv':newargv}
    return r,historical,old,recovery,recipe
def current_run(mutate=None):
    r,h,old,recovery,recipe=current_fixture();calls=[]
    def old_spy(view,plan):
        need(isinstance(view,View)and plan is h,'exact historical routing');view.file(OLD,OLD_SHA);calls.append('old full predicate mocked');return old
    ns['verify_recipe']=old_spy
    if mutate:mutate(r,h,old,recovery,recipe)
    result=ns['v10_verify_current_recipe'](r,recovery,h,provenance())
    need(calls==['old full predicate mocked'],'historical call omitted')
    need(result[0]['predecessors']is h['predecessors'],'historical predecessor identity replaced')
    need(r.files[OLD]==NEW_SHA and r.files[BEFORE]==OLD_SHA,'current/hash retained paths conflated')
    need(sum(p.startswith(str(ROOT)+'/fictional/')for p in r.files)==693,'current all693 other sources omitted')
    return result
good('current all694 true fictional hashes with explicit old-authority spy',current_run)
bad('current canonical bytes wrong despite retained old success',lambda:current_run(lambda r,*_:r.buffers.__setitem__(OLD,b'wrong current')))
bad('unrelated current source wrong',lambda:current_run(lambda r,*_:r.buffers.__setitem__(str(ROOT/'fictional/Fictional000.v'),b'wrong other')))
bad('retained old bytes wrong before current checks',lambda:current_run(lambda r,*_:r.buffers.__setitem__(BEFORE,b'wrong old')))
bad('archive bytes wrong before current checks',lambda:current_run(lambda r,*_:r.buffers.__setitem__(ARCHIVE,b'wrong archive')))
bad('runtime recovery argv differs',lambda:current_run(lambda r,h,o,c,q:c['command_argv'].__setitem__(0,'different-python')))

# Static boundaries supplement fictional digest substitution and routing spy.
funcs={n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
good('production current verification references raw snapshot for module loop',lambda:need("snapshot.file(ROOT/row['path'],row['sha256'])"in ast.get_source_segment(raw.decode(),funcs['v10_verify_current_recipe']),'current read missing'))
good('production exact old/current constants remain preserved',lambda:need("V10_OLD_SHA='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'"in raw.decode()and"V10_NEW_SHA='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'"in raw.decode(),'production constants altered'))
result={'schema':'persistent_string_promotion_v10_migration_interface_peer_tests_v1','source_sha256':EXPECTED,'cases':cases,'passed':len(cases),'positive':sum(c['expected']=='pass'for c in cases),'refusal':sum(c['expected']=='refusal'for c in cases),'fictional_digest_substitution_only_in_private_test_namespace':True,'old_recipe_predicate_mocked_only_for_routing':True,'actual_metadata_payload_archive_or_process_reads':False,'actual_prepare_or_materialize_called':False,'proof_acceptance':False,'full_port_complete':False}
with (HERE/'results.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({k:v for k,v in result.items()if k!='cases'},sort_keys=True))
