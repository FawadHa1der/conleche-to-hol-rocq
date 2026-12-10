"""Synthetic in-memory tar/gzip and source conservation checks; no actual archive."""
import ast,contextlib,decimal,gzip,hashlib,io,json,stat,tarfile,zlib
from pathlib import Path
ROOT=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence')
P=ROOT/'hol-remaining100-success-portable-source-v1'
worker=(P/'worker.py').read_bytes()
old=(ROOT/'hol-completed-audit-portable-source-v1/worker.py').read_bytes()
deps=json.loads((P/'source-dependencies.json').read_bytes())
names=deps['unchanged_helper_functions'];assert len(names)==15
oldtree=ast.parse(old);tree=ast.parse(worker)
oldnodes={n.name:n for n in oldtree.body if isinstance(n,ast.FunctionDef)}
newnodes={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
assert all(ast.dump(oldnodes[n])==ast.dump(newnodes[n]) for n in names)
ns={'__name__':'_pure_components'}
exec(compile(worker,'<decoder source not main>','exec'),ns)
checks=[]
def test(name,good,call):
    try:call()
    except (RuntimeError,ValueError,zlib.error,tarfile.TarError,EOFError) as error:
        if good:raise AssertionError(name+': '+str(error)) from error
        checks.append({'name':name,'expected':'refusal','passed':True})
    else:
        if not good:raise AssertionError(name+': unexpectedly accepted')
        checks.append({'name':name,'expected':'acceptance','passed':True})
def need(v):
    if not v:raise ValueError('independent result mismatch')
payload=b'fictional byte preservation\x00\xff\n'
inventory={
    'selected':{'kind':'directory','mode':stat.S_IFDIR|0o755,'uid':0,'gid':0,'mtime_ns':1000000002,'size':0},
    'selected/one.bin':{'kind':'file','mode':stat.S_IFREG|0o640,'uid':0,'gid':0,'mtime_ns':1000000002,
                        'size':len(payload),'sha256':hashlib.sha256(payload).hexdigest()}}
def synthetic(mode='valid'):
    stream=io.BytesIO()
    with tarfile.open(fileobj=stream,mode='w',format=tarfile.PAX_FORMAT) as tar:
        listing=['selected','selected/one.bin']
        if mode=='missing':listing.pop()
        if mode=='duplicate':listing.append('selected/one.bin')
        if mode=='extra':listing.append('selected/other.bin')
        for name in listing:
            directory=name=='selected';info=tarfile.TarInfo(name+'/' if directory else name)
            info.type=tarfile.DIRTYPE if directory else tarfile.REGTYPE
            info.uid=0;info.gid=0;info.mode=0o755 if directory else 0o640
            info.mtime=1;info.pax_headers={'mtime':'1.000000002'}
            data=payload;info.size=0 if directory else len(data)
            if not directory:
                if mode=='payload':data=b'X'+payload[1:]
                if mode=='mode':info.mode=0o777
                if mode=='uid':info.uid=123
                if mode=='mtime':info.pax_headers['mtime']='1.000000003'
                if mode=='link':info.type=tarfile.SYMTYPE;info.linkname='elsewhere';info.size=0
                if mode=='pax':info.pax_headers['comment']='extra'
            tar.addfile(info,None if directory or mode=='link' else io.BytesIO(data))
    return gzip.compress(stream.getvalue(),mtime=0)
class MemoryPath:
    def __init__(self,data):self.data=data
    def open(self,mode):
        assert mode=='rb'
        return io.BytesIO(self.data)
valid=synthetic()
result=ns['verify_tar'](io.BytesIO(valid),inventory)
total,tail=ns['complete_gzip'](MemoryPath(valid))
padding=ns['check_padding'](total,tail,result['last_payload_end'])
test('two exact synthetic members and payload census',True,lambda:need(result['members']==2 and result['file_bytes']==len(payload)))
test('full synthetic gzip and actual padding',True,lambda:need(total==10240 and 1024<=padding<=11264))
for mode in ['missing','duplicate','extra','payload','mode','uid','mtime','link','pax']:
    test('synthetic tar refuses '+mode,False,lambda mode=mode:ns['verify_tar'](io.BytesIO(synthetic(mode)),inventory))
for name,data in [('truncated',valid[:-5]),('concatenated gzip',valid+valid),('trailing bytes',valid+b'bad'),
                  ('corrupt checksum',valid[:-8]+bytes([valid[-8]^1])+valid[-7:])]:
    test('synthetic gzip refuses '+name,False,lambda data=data:ns['complete_gzip'](MemoryPath(data)))
test('nonzero synthetic padding refused',False,lambda:ns['check_padding'](total,tail[:-1]+b'X',result['last_payload_end']))
test('boolean padding offset refused',False,lambda:ns['check_padding'](True,tail,result['last_payload_end']))
for size,expected in [(1,[1]),(48*2**20,[48*2**20]),(48*2**20+1,[48*2**20,1]),
                      (150222118,[50331648,50331648,49558822]),(2*2**30,[48*2**20]*42+[32*2**20])]:
    test('dynamic part sizes '+str(size),True,lambda size=size,expected=expected:need(ns['part_sizes'](size)==expected))
for size in [0,True,1.0,-1,2*2**30+1]:
    test('invalid part total '+repr(size),False,lambda size=size:ns['part_sizes'](size))
print(json.dumps({'schema':'hol_success_decoder_independent_synthetic_components_v1','worker_sha256':hashlib.sha256(worker).hexdigest(),
    'unchanged_helper_AST_count':15,'positive':sum(x['expected']=='acceptance' for x in checks),
    'refusal':sum(x['expected']=='refusal' for x in checks),'checks':checks,
    'scope':'Synthetic bytes built and decoded entirely in memory; source files only read; no actual archive, payload, originals, runner or process access.',
    'actual_archive_opened_or_decoded':False,'actual_filesystem_split':False,'execution_authorization':False,
    'proof_acceptance':False,'full_port_complete':False},sort_keys=True,indent=2))
