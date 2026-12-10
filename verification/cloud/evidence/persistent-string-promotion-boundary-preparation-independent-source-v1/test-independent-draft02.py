"""Independent source-only fictional filesystem checks; no actual binding or payload access."""
import ast, copy, contextlib, hashlib, io, json, os, stat, tempfile, types
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-independent-source-v1')
SOURCE=H/'draft-source-02.py';SOURCE_SHA='ddab4a2c9f436c42a704da65bd483e8f9dcb78e47b2b8f7fc840779bbf41f8f7'
raw=SOURCE.read_bytes();assert hashlib.sha256(raw).hexdigest()==SOURCE_SHA

def fresh():
    ns={'__name__':'_independent_source_only','__file__':str(SOURCE)}
    exec(compile(raw,str(SOURCE),'exec',dont_inherit=True,optimize=0),ns)
    return ns
ns=fresh();cases=[]
def sha(raw):return hashlib.sha256(raw).hexdigest()
def test(name,run,expected_error=None):
    try:result=run()
    except Exception as error:
        if expected_error is None:raise
        assert expected_error in str(error),(name,type(error).__name__,str(error))
        cases.append({'name':name,'expected':'refusal','error_type':type(error).__name__,'error':str(error),'passed':True})
    else:
        assert expected_error is None,(name,'unexpected acceptance')
        cases.append({'name':name,'expected':'acceptance_or_static_assertion','passed':True})

def assert_(v):assert v

test('unmodified production limits and exact physical census',lambda:assert_((ns['MAX_FILES'],ns['MAX_LEAF'],ns['MAX_TOTAL'],ns['EXPECTED_FILES'],ns['EXPECTED_BYTES'])==(8192,268435456,2147483648,2808,1321351301)))
for label,p in [('relative','tmp/a'),('repeat slash','/tmp//a'),('dot','/tmp/./a'),('dotdot','/tmp/x/../a'),('trailing slash','/tmp/a/'),('backslash','/tmp/a\\b'),('NUL','/tmp/a\x00b'),('environment directory','/tmp/.env/a'),('environment suffix directory','/tmp/hidden.env/a')]:
    test('descriptor rejects '+label,lambda p=p:ns['descriptor']({'path':p,'sha256':'1'*64}),'canonical explicit path')
for d in ('F'*64,'1'*63,'1'*65,'g'*64,None,True):
    test('descriptor rejects digest '+repr(d),lambda d=d:ns['descriptor']({'path':'/tmp/fictional','sha256':d}),'full SHA256')
for value in ({'path':'/tmp/a','sha256':'1'*64,'extra':False},{'path':'/tmp/a'},[]):
    test('descriptor closed shape '+repr(value),lambda value=value:ns['descriptor'](value),'descriptor fields')
for rawjson in (b'{"x":Infinity}',b'{"x":-Infinity}',b'{"x":1e999}',b'{"a":{"b":1,"b":2}}'):
    expected='duplicate JSON key' if b'"b":2' in rawjson else 'nonfinite JSON'
    test('strict JSON refusal '+rawjson.decode(),lambda rawjson=rawjson:ns['strict_json'](rawjson),expected)

with tempfile.TemporaryDirectory(prefix='capture-independent-',dir='/tmp') as tmp:
    t=Path(tmp); p=t/'binary';content=bytes(range(256))*8193+b'end';p.write_bytes(content);d=sha(content)
    def good():
        kept,obs,snap=ns['read_leaf'](p,d,True)
        discarded,obs2,snap2=ns['read_leaf'](p,d,False,snap)
        assert kept==content and discarded is None and obs==obs2 and snap==snap2 and obs['bytes_observed']==len(content)
    test('real fictional binary spanning three chunks retained and streamed identically',good)
    sparse=t/'oversize-sparse';sparse.touch();sparse.open('r+b').truncate(ns['MAX_LEAF']+1)
    realos=ns['os'];calls=[]
    def neveropen(*a,**k):calls.append(a);raise AssertionError('content open attempted')
    ns['os']=types.SimpleNamespace(**{k:getattr(os,k) for k in ('read','close','fstat','O_RDONLY','O_NONBLOCK','O_NOFOLLOW')},open=neveropen)
    def oversize():
        try:ns['read_leaf'](sparse,'1'*64,True)
        except ns['CaptureFailure'] as error:
            assert not calls and error.observation['bytes_observed']==0 and error.observation['identity'] is None;raise
    test('real sparse 256MiB plus one refused without content open',oversize,'256MiB per-leaf cap')
    ns['os']=realos
    edge=t/'exact-leaf-boundary';edge.touch();edge.open('r+b').truncate(ns['MAX_LEAF'])
    test('256MiB boundary metadata accepted without content access',lambda:assert_(ns['inspect_leaf'](edge,'1'*64)['identity']['size']==ns['MAX_LEAF']))
    fifo=t/'fifo';os.mkfifo(fifo)
    test('FIFO refused without opening or blocking',lambda:ns['read_leaf'](fifo,'1'*64,False),'canonical single-link regular leaf')
    broken=t/'broken';broken.symlink_to(t/'absent')
    test('dangling symlink refused',lambda:ns['read_leaf'](broken,'1'*64,False),'canonical single-link regular leaf')
    (t/'parent').mkdir();small=t/'parent'/'small';small.write_bytes(b'abc');sd=sha(b'abc')
    _,_,snapshot=ns['read_leaf'](small,sd,True)
    small.chmod(0o600)
    test('pre-open identity changed refuses before retained pass',lambda:ns['read_leaf'](small,sd,True,snapshot),'pre-open identity differs')
    # Controlled OS shim affects only disposable fictional files.
    def os_fixture(read=None,fstat=None):
        return types.SimpleNamespace(open=os.open,read=read or os.read,close=os.close,fstat=fstat or os.fstat,O_RDONLY=os.O_RDONLY,O_NONBLOCK=os.O_NONBLOCK,O_NOFOLLOW=os.O_NOFOLLOW)
    short=t/'short';short.write_bytes(b'abcd');shortd=sha(b'abcd')
    def premature():
        ns['os']=os_fixture(read=lambda fd,n:b'')
        try:ns['read_leaf'](short,shortd,True)
        except ns['CaptureFailure'] as error:
            assert error.observation['bytes_observed']==0 and error.observation['observed_sha256']==sha(b'') and not error.observation['completed'];raise
        finally:ns['os']=realos
    test('early EOF preserves incomplete byte observation',premature,'short complete leaf read')
    fstat_calls=[]
    def altered(fd):
        s=os.fstat(fd);r=types.SimpleNamespace(**{k:getattr(s,k)for k in dir(s)if k.startswith('st_')});r.st_ino+=1;return r
    def bad_open_identity():
        ns['os']=os_fixture(fstat=altered)
        try:ns['read_leaf'](short,shortd,True)
        except ns['CaptureFailure'] as error:
            assert error.observation['bytes_observed']==0;raise
        finally:ns['os']=realos
    test('opened fd differing inode refused before byte read',bad_open_identity,'opened identity differs')
    partial=t/'partial';partial.write_bytes(b'x'*1048580);pd=sha(b'x'*1048580);calls=[]
    def interrupted(fd,count):
        calls.append(count)
        if len(calls)==2:raise OSError('fictional interrupted read')
        return os.read(fd,count)
    def partial_failure():
        ns['os']=os_fixture(read=interrupted)
        try:ns['read_leaf'](partial,pd,True)
        except ns['CaptureFailure'] as error:
            assert error.observation['bytes_observed']==1048576 and error.observation['observed_sha256']==sha(b'x'*1048576) and not error.observation['completed'];raise
        finally:ns['os']=realos
    test('mid-leaf exception retains exact prefix digest without acceptance',partial_failure,'fictional interrupted read')
    dst=t/'output';test('exclusive raw output writes requested bytes',lambda:assert_(ns['write_bytes'](dst,b'opaque')=={'path':str(dst),'sha256':sha(b'opaque')}))
    test('exclusive output refuses occupied file without mutation',lambda:ns['write_bytes'](dst,b'replacement'),'File exists')
    test('original exclusive output bytes preserved',lambda:assert_(dst.read_bytes()==b'opaque'))
    test('absence rejects dangling output symlink',lambda:ns['absent'](broken),'occupied fixed output generation')

# Full physical preflight with fake metadata: no actual source/binary/payload path opens.
def mock_preflight(pins,sizes,expected=2808,total_expected=1321351301):
    n=fresh();n.update(EXPECTED_FILES=expected,EXPECTED_BYTES=total_expected)
    visited=[]
    def inspect(p,d):
        visited.append(str(p));return {'path':str(p),'expected_sha256':d,'identity':{'size':sizes[str(p)]},'ancestors':{}}
    n['inspect_leaf']=inspect
    return n['preflight'](pins),visited
fp=str(ns['ROOT']/'fictional-input')
mp={str(ns['ROOT']/('fictional-%04d'%i)):'1'*64 for i in range(2808)};ms={p:0 for p in mp};ms[next(iter(mp))]=1321351301
# Fake metadata single-leaf exceeds cap here, so use physically feasible mocked rows.
ms={p:400000 for p in mp};ms[next(iter(mp))]+=1321351301-sum(ms.values())
test('all2808 labels visited including fictional opaque leaves',lambda:assert_(len(mock_preflight(mp,ms)[1])==2808))
test('2807 leaf omission refused before metadata',lambda:mock_preflight(dict(list(mp.items())[:-1]),{}),'exact finite2808 input map')
test('2809 extraneous leaf refused before metadata',lambda:mock_preflight({**mp,fp:'1'*64},{}),'exact finite2808 input map')
test('8193 file bound refused before metadata',lambda:mock_preflight({str(ns['ROOT']/str(i)):'1'*64 for i in range(8193)},{},8193,0),'exact finite2808 input map')
for path in ('/tmp/fictional',ns['PYTHON'].replace('python3.12','python3'),str(ns['ROOT'])+'-other/file'):
    test('actual domain rejects '+path,lambda path=path:mock_preflight({path:'1'*64},{path:1},1,1),'canonical actual input domain')
test('2GiB plus one total refused using bounded fictional leaf metadata',lambda:mock_preflight({str(ns['ROOT']/str(i)):'1'*64 for i in range(9)},{str(ns['ROOT']/str(i)):268435456 if i<8 else 1 for i in range(9)},9,2147483649),'2GiB total cap')
test('exact2GiB total metadata permitted',lambda:assert_(mock_preflight({str(ns['ROOT']/str(i)):'1'*64 for i in range(8)},{str(ns['ROOT']/str(i)):268435456 for i in range(8)},8,2147483648)[0][1]==2147483648))

# Inspect production AST for exact call and ordering; do not substitute prepare/materialize.
tree=ast.parse(raw);func={n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
full=func['full_prepare'];main=func['main']
prep=[n for n in ast.walk(full)if isinstance(n,ast.Call)and ast.unparse(n.func)=="module['prepare']"]
test('production calls exact full prepare once with original binding and buffers',lambda:assert_(len(prep)==1 and ast.unparse(prep[0])=="module['prepare'](binding, buffers)"))
test('production compiles authenticated source without AST rewriting',lambda:assert_("digest(source)==MATERIALIZER_SHA" in ast.unparse(full).replace(' ','') and "compile(source, str(MATERIALIZER), 'exec', dont_inherit=True, optimize=0)" in ast.unparse(full)))
allcalls=[ast.unparse(n.func)for n in ast.walk(tree)if isinstance(n,ast.Call)]
test('production has no materialize/gate/process/resource/lock dispatch calls',lambda:assert_(not any(any(x in c for x in ('materialize','Popen','subprocess','system','fork','flock','execve'))for c in allcalls)))
fulltext=ast.unparse(full)
test('full prepare output vectors neither sorted nor reconstructed',lambda:assert_('sorted('not in fulltext and "result['leaders']"not in fulltext and "result['required_absent_pids']"not in fulltext))
maintext=ast.unparse(main)
test('physical stages precede output generation in exact source order',lambda:assert_(maintext.index('inventory, total = preflight(')<maintext.index("buffers = {}")<maintext.index('full_prepare(')<maintext.index("'second-pass.jsonl'")<maintext.index('for p, snapshot in inventory.items()')<maintext.index('DEST.mkdir(')<maintext.index("'post-disposition-history.json'")))
test('both byte passes iterate complete original selected map',lambda:assert_(maintext.count("for p, d in sorted(binding['input_refs'].items()):")==2))
test('required caps not mutable from root request or binding',lambda:assert_(not any(isinstance(n,ast.Global)for n in ast.walk(tree))))
test('exclusive output helper uses xb and fsync',lambda:assert_("p.open('xb')"in ast.unparse(func['write_bytes'])and'os.fsync('in ast.unparse(func['write_bytes'])))

# Only exact frozen V3 SOURCE is loaded; the empty fictional binding must be refused.
v3path=ns['MATERIALIZER'];v3=v3path.read_bytes();assert sha(v3)==ns['MATERIALIZER_SHA']
test('unchanged real V3 prepare rejects empty fictional binding',lambda:ns['full_prepare'](v3,{},{}),'finite root boundary bindings: exact fields')
test('V3 source byte mutation rejected before compilation',lambda:ns['full_prepare'](v3+b'\n',{},{}),'exact reviewed V3 source buffer')

result={'schema':'persistent_string_promotion_boundary_preparation_independent_fictional_checks_v1','source':{'path':str(SOURCE),'sha256':SOURCE_SHA},'count':len(cases),'cases':cases,'all_passed':True,'actual_binding_read':False,'actual_selected_input_bytes_read':False,'actual_prepare_accepted':False,'full_prepare_routing_substituted':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'independent-draft02-results.json';p.open('x').write(json.dumps(result,sort_keys=True,indent=2)+'\n')
print(json.dumps({'count':len(cases),'all_passed':True,'report_sha256':sha(p.read_bytes())}))
