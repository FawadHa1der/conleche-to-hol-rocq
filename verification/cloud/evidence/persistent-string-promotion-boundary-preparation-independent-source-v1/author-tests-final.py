"""Small disposable fictional files and pure rejection checks; no bound payload reads."""
import ast,copy,hashlib,json,os,tempfile,types
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-source-v1')
source=(H/'prepare.py').read_bytes();ns={'__name__':'_capture_source_tests','__file__':str(H/'prepare.py')};exec(compile(source,str(H/'prepare.py'),'exec'),ns)
cases=[]
def check(name,accepted,call):
    try:call()
    except (ValueError,AssertionError,TypeError,KeyError,FileExistsError)as error:
        if accepted:raise
        cases.append({'name':name,'accepted':False,'error':str(error)})
    else:
        assert accepted,name+' unexpectedly accepted';cases.append({'name':name,'accepted':True})
def sha(b):return hashlib.sha256(b).hexdigest()
assert(ns['MAX_FILES'],ns['MAX_LEAF'],ns['MAX_TOTAL'],ns['EXPECTED_FILES'],ns['EXPECTED_BYTES'])==(8192,256*2**20,2*2**30,2808,1321351301)
with tempfile.TemporaryDirectory(prefix='boundary-source-fixtures-',dir='/tmp')as tmp:
    T=Path(tmp)
    def leaf(name,raw=b'fictional opaque bytes\x00\xff\n'):
        p=T/name;p.write_bytes(raw);return p,raw,sha(raw)
    p,raw,d=leaf('good')
    def both_passes():
        b,first,snapshot=ns['read_leaf'](p,d,True);none,second,snapshot2=ns['read_leaf'](p,d,False,snapshot)
        assert b==raw and none is None and first==second and snapshot==snapshot2 and first['completed']is True
        ns['check_identity'](p,snapshot)
    check('opaque binary full retained and separate streamed reread',True,both_passes)
    empty,raw_empty,d_empty=leaf('empty',b'')
    check('zero-byte leaf hash and stable identity',True,lambda:ns['read_leaf'](empty,d_empty,True))
    def bad_hash():
        try:ns['read_leaf'](p,'f'*64,True)
        except ns['CaptureFailure']as error:
            assert error.observation['observed_sha256']==d and error.observation['bytes_observed']==len(raw)and not error.observation['completed'];raise
    check('wrong expected hash preserves complete observed digest',False,bad_hash)
    link=T/'symlink';link.symlink_to(p)
    check('leaf symlink refused',False,lambda:ns['read_leaf'](link,d,True))
    original,hardraw,hardsha=leaf('hard-original');hard=T/'hard-second';os.link(original,hard)
    check('multiply linked regular leaf refused',False,lambda:ns['read_leaf'](hard,hardsha,True))
    real=T/'real-dir';real.mkdir();inside=real/'file';inside.write_bytes(raw);alias=T/'alias-dir';alias.symlink_to(real,target_is_directory=True)
    check('symlinked ancestor refused',False,lambda:ns['read_leaf'](alias/'file',d,True))
    check('directory leaf refused',False,lambda:ns['read_leaf'](real,d,True))
    for name,label in [('double slash','/tmp//file'),('dotdot','/tmp/a/../file'),('env leaf','/tmp/private.env')]:
        check('lexical '+name+' refused before filesystem access',False,lambda label=label:ns['descriptor']({'path':label,'sha256':d}))
    capped,cr,cd=leaf('over-cap',b'x'*17)
    def cap():
        old=ns['MAX_LEAF'];ns['MAX_LEAF']=16
        try:
            try:ns['read_leaf'](capped,cd,True)
            except ns['CaptureFailure']as error:assert error.observation['bytes_observed']==0 and error.observation['identity']is None;raise
        finally:ns['MAX_LEAF']=old
    check('leaf size rejected before open/read at scaled fictional cap',False,cap)
    changed,original_raw,original_sha=leaf('changed')
    _,_,snapshot=ns['read_leaf'](changed,original_sha,True);changed.write_bytes(b'altered')
    check('content metadata change between full passes refused',False,lambda:ns['read_leaf'](changed,original_sha,False,snapshot))
    replaced,rr,rd=leaf('replace');_,_,snapshot2=ns['read_leaf'](replaced,rd,True);replacement=T/'replacement';replacement.write_bytes(rr);os.replace(replacement,replaced)
    check('same bytes different inode refused',False,lambda:ns['read_leaf'](replaced,rd,False,snapshot2))
    mode,mr,md=leaf('mode');_,_,snapshot3=ns['read_leaf'](mode,md,True);mode.chmod(0o600 if mode.stat().st_mode&0o777!=0o600 else 0o644)
    check('permission identity change refused',False,lambda:ns['check_identity'](mode,snapshot3))
    ancestor,ar,ad=leaf('ancestor');_,_,snapshot4=ns['read_leaf'](ancestor,ad,True);(T/'new-directory').mkdir()
    check('ancestor link identity change refused',False,lambda:ns['check_identity'](ancestor,snapshot4))
    during,dr,dd=leaf('during');original_os=ns['os'];changed_once=[]
    def mutate_read(fd,count):
        block=os.read(fd,count)
        if not changed_once:changed_once.append(True);during.write_bytes(dr+b'!')
        return block
    def during_read():
        ns['os']=types.SimpleNamespace(open=os.open,read=mutate_read,close=os.close,fstat=os.fstat,O_RDONLY=os.O_RDONLY,O_NONBLOCK=os.O_NONBLOCK,O_NOFOLLOW=os.O_NOFOLLOW)
        try:
            try:ns['read_leaf'](during,dd,True)
            except ns['CaptureFailure']as error:assert error.observation['bytes_observed']==len(dr)and error.observation['observed_sha256']==dd and not error.observation['completed'];raise
        finally:ns['os']=original_os
    check('in-flight mutation retains digest but refuses changed open identity',False,during_read)
    missing=T/'missing'
    check('missing leaf preserves failed capture observation',False,lambda:ns['read_leaf'](missing,d,True))
    output=T/'exclusive.json';check('exclusive writer creates exact canonical bytes',True,lambda:ns['write_bytes'](output,b'{"fixture":true}\n'))
    check('exclusive writer refuses overwrite',False,lambda:ns['write_bytes'](output,b'changed'))
    check('occupied fixed generation refused',False,lambda:ns['absent'](output))
    check('unoccupied fixed generation allowed',True,lambda:ns['absent'](T/'unused'))

def metadata_case(pins,sizes,expected_count,expected_bytes,total_cap=None):
    keys=('inspect_leaf','EXPECTED_FILES','EXPECTED_BYTES','MAX_TOTAL');old={k:ns[k]for k in keys}
    ns.update(EXPECTED_FILES=expected_count,EXPECTED_BYTES=expected_bytes)
    if total_cap is not None:ns['MAX_TOTAL']=total_cap
    def inspect(p,d):return {'path':str(p),'expected_sha256':d,'identity':{'size':sizes[str(p)]},'ancestors':{}}
    ns['inspect_leaf']=inspect
    try:return ns['preflight'](pins)
    finally:ns.update(old)
a=str(ns['ROOT']/'fictional-a');b=str(ns['ROOT']/'fictional-b');pins={a:'a'*64,b:'b'*64};sizes={a:6,b:7}
check('fictional preflight exact finite byte census',True,lambda:metadata_case(pins,sizes,2,13))
check('total cap refused during metadata preflight before any content read',False,lambda:metadata_case(pins,sizes,2,13,12))
check('exact selected byte census mismatch refused',False,lambda:metadata_case(pins,sizes,2,12))
check('exact selected file census mismatch refused',False,lambda:metadata_case(pins,sizes,3,13))
alias=ns['PYTHON'].removesuffix('3.12')+'3'
check('lexical Python alias forbidden in actual input map',False,lambda:metadata_case({alias:ns['PYTHON_SHA']},{alias:1},1,1))
check('canonical selected Python label accepted without reading binary fixture',True,lambda:metadata_case({ns['PYTHON']:ns['PYTHON_SHA']},{ns['PYTHON']:1},1,1))
check('canonical selected Python wrong hash refused',False,lambda:metadata_case({ns['PYTHON']:'f'*64},{ns['PYTHON']:1},1,1))
too_many={str(ns['ROOT']/('fictional-'+str(i))):'a'*64 for i in range(8193)}
check('8192 file bound checked before leaf metadata access',False,lambda:metadata_case(too_many,{},8193,0))
check('duplicate JSON keys refused',False,lambda:ns['strict_json'](b'{"x":1,"x":2}'))
check('nonfinite JSON refused',False,lambda:ns['strict_json'](b'{"x":NaN}'))
review={'issuer':'root','source_review_passed':True,'blocking_findings':[],'checked_files':{a:'a'*64},'proof_acceptance':False,'full_port_complete':False}
check('source review is pinned and clear',True,lambda:ns['source_review'](review,{a:'a'*64},'fictional'))
check('source review missing required pin refused',False,lambda:ns['source_review'](review,{b:'b'*64},'fictional'))
bad_review=copy.deepcopy(review);bad_review['proof_acceptance']=True
check('source review proof authority refused',False,lambda:ns['source_review'](bad_review,{a:'a'*64},'fictional'))
request={'issued_utc':'2030-01-01T00:00:10+00:00'};bound=[{'recorded_utc':'2030-01-01T00:00:00+00:00'}for _ in range(3)]
check('request follows both clearances and binding before actual start',True,lambda:ns['request_chronology'](request,*bound,'2030-01-01T00:00:10+00:00'))
check('request has no TTL for immutable read-only capture',True,lambda:ns['request_chronology'](request,*bound,'2031-01-01T00:00:00+00:00'))
check('future request refused',False,lambda:ns['request_chronology'](request,*bound,'2030-01-01T00:00:09+00:00'))
for index,label in enumerate(('binding','runner source review','materializer source review')):
    later=copy.deepcopy(bound);later[index]['recorded_utc']='2030-01-01T00:00:11+00:00'
    check('request predates '+label,False,lambda later=later:ns['request_chronology'](request,*later,'2030-01-01T00:00:12+00:00'))
check('non-UTC request refused',False,lambda:ns['request_chronology']({'issued_utc':'2030-01-01T00:00:10'},*bound,'2030-01-01T00:00:12+00:00'))
v3=ns['MATERIALIZER'].read_bytes();assert sha(v3)==ns['MATERIALIZER_SHA']
check('exact frozen full production prepare rejects empty fictional binding without replacement',False,lambda:ns['full_prepare'](v3,{},{}))
check('altered materializer buffer refused before compile',False,lambda:ns['full_prepare'](v3+b'\n',{},{}))
def preserve_vectors():
    sample={'leaders':[{'pid':200000},{'pid':46300},{'pid':55349}],'required_absent_pids':[20,10],'complete_input_refs':{b:'b'*64,a:'a'*64}}
    assert json.loads(ns['encode'](sample))==sample
check('canonical dictionary encoding preserves supplied vector order',True,preserve_vectors)
tree=ast.parse(source);full=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='full_prepare')
prepare_calls=[n for n in ast.walk(full)if isinstance(n,ast.Call)and isinstance(n.func,ast.Subscript)and isinstance(n.func.value,ast.Name)and n.func.value.id=='module'and isinstance(n.func.slice,ast.Constant)and n.func.slice.value=='prepare']
assert len(prepare_calls)==1 and [n.id for n in prepare_calls[0].args]==['binding','buffers']and not prepare_calls[0].keywords
assert not any(isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id in ('sorted','materialize')for n in ast.walk(full))
cases.append({'name':'exact production prepare called once with untouched binding and buffers; no materialize/vector sort','accepted':True})
result={'schema':'persistent_string_promotion_boundary_preparation_fictional_checks_v1','total':len(cases),'positive':sum(x['accepted']for x in cases),'refusal':sum(not x['accepted']for x in cases),'cases':cases,'actual_bound_input_bytes_read':False,'actual_binding_read':False,'actual_full_preparation_accepted':False,'actual_process_resource_toolchain_calls':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'fictional-results-final.json').open('xb')as f:f.write((json.dumps(result,sort_keys=True,indent=2)+'\n').encode())
print(json.dumps({k:v for k,v in result.items()if k!='cases'}))
