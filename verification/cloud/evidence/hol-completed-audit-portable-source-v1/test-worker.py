"""Pure retained-metadata and tiny in-memory tar/gzip/split tests; no actual payload."""
import ast,base64,contextlib,copy,datetime,decimal,gzip,hashlib,io,json,math,os,re,stat,sys,tarfile,zlib
from pathlib import Path,PurePosixPath
ROOT=Path('/workspace/conleche-to-hol-rocq');E=ROOT/'verification/cloud/evidence';HERE=E/'hol-completed-audit-portable-source-v1'
source=(HERE/'worker.py').read_bytes()
ns={'__name__':'pure_portable_fixture','__file__':str(HERE/'worker.py')}
exec(compile(source,str(HERE/'worker.py'),'exec',dont_inherit=True,optimize=0),ns)
metadata={p:json.loads(Path(p).read_bytes())for p in ns['PINS']}
expected=metadata[str(ns['PRESERVED']/'inventory-before.json')]
manifest=metadata[str(ns['PRESERVED']/'archive-manifest.json')]
receipt=metadata[str(ns['RECEIPT'])];observation=metadata[str(ns['ROOT_OBSERVATION'])]
destination=HERE/'pure-worker-results-v1.json';pure=True
def audit(event,args):
    if event=='open' and (pure or args[0]!=str(destination)):raise RuntimeError('pure fixture refused filesystem access')
    if event.startswith(('subprocess.','socket.'))or event in('os.system','os.fork','os.posix_spawn','os.exec'):raise RuntimeError('pure fixture refused process/network')
sys.addaudithook(audit)
cases=[]
def good(name,call):call();cases.append({'case':name,'expected':'pass','passed':True})
def bad(name,call):
    try:call()
    except(Exception,)as e:
        if isinstance(e,AssertionError):raise
        cases.append({'case':name,'expected':'refuse','passed':True});return
    raise AssertionError('did not refuse '+name)
def need(value):assert value
def change(value,key,new):other=copy.deepcopy(value);other[key]=new;return other
good('exact829 retained inventory metadata only',lambda:ns['validate_expected'](expected,manifest,receipt,observation))
for key,value in(('members',True),('original_members',819.0),('outer_session',1),('proof_acceptance',0),('usable_as_origin',True),('whole_generation_preserved',1)):
    bad('manifest strict refusal '+key,lambda k=key,v=value:ns['validate_expected'](expected,change(manifest,k,v),receipt,observation))
for key,value in(('exit_code',False),('status','ok'),('outputs',{}),('full_port_complete',0)):
    bad('receipt strict refusal '+key,lambda k=key,v=value:ns['validate_expected'](expected,manifest,change(receipt,k,v),observation))
bad('missing one original member label',lambda:ns['validate_expected'](dict(list(expected.items())[:-1]),manifest,receipt,observation))
for value in(True,1.0,-1):
    mutated=copy.deepcopy(expected);next(iter(mutated.values()))['size']=value
    bad('strict retained metadata size '+repr(value),lambda m=mutated:ns['validate_expected'](m,manifest,receipt,observation))
for invalid in('/absolute','../relative','a//b','.env'):
    mutated=copy.deepcopy(expected);name=next(iter(mutated));mutated[invalid]=mutated.pop(name)
    bad('member name refusal '+invalid,lambda m=mutated:ns['validate_expected'](m,manifest,receipt,observation))

def archive_fixture():
    data=io.BytesIO();inventory={}
    with tarfile.open(fileobj=data,mode='w',format=tarfile.PAX_FORMAT)as out:
        for name,body in(('evidence',None),('evidence/alpha.txt',b'proof evidence\x00bytes'),('evidence/'+('q'*120),b'long path')):
            item=tarfile.TarInfo(name);item.type=tarfile.DIRTYPE if body is None else tarfile.REGTYPE
            item.mode=0o700 if body is None else 0o600;item.uid=7;item.gid=9;item.size=0 if body is None else len(body)
            item.pax_headers={'mtime':'1710000000.000000123'}
            out.addfile(item,None if body is None else io.BytesIO(body))
            inventory[name]={'kind':'directory'if body is None else'file','mode':(stat.S_IFDIR if body is None else stat.S_IFREG)|item.mode,
                'uid':item.uid,'gid':item.gid,'size':item.size,'mtime_ns':1710000000000000123,
                **({}if body is None else{'sha256':hashlib.sha256(body).hexdigest()})}
    return data.getvalue(),inventory
plain,tiny=archive_fixture();compressed=gzip.compress(plain,mtime=0)
good('full tiny streaming tar incl long PAX path',lambda:need(ns['verify_tar'](io.BytesIO(compressed),tiny)['members']==3))
for key,value in(('sha256','0'*64),('mode',stat.S_IFREG|0o644),('uid',8),('gid',10),('size',99),('mtime_ns',1)):
    modified=copy.deepcopy(tiny);modified['evidence/alpha.txt'][key]=value
    bad('tar exact metadata/payload refusal '+key,lambda m=modified:ns['verify_tar'](io.BytesIO(compressed),m))
bad('tar member omitted from expected',lambda:ns['verify_tar'](io.BytesIO(compressed),{'evidence':tiny['evidence']}))
extra=copy.deepcopy(tiny);extra['unused']=extra['evidence']
bad('tar expected member missing from archive',lambda:ns['verify_tar'](io.BytesIO(compressed),extra))
class MemoryPath:
    def __init__(self,data):self.data=data
    def open(self,mode):need(mode=='rb');return io.BytesIO(self.data)
total,tail=ns['complete_gzip'](MemoryPath(compressed));end=ns['verify_tar'](io.BytesIO(compressed),tiny)['last_payload_end']
good('full gzip CRC/EOF and exact zero padding',lambda:need(ns['check_padding'](total,tail,end)>=1024))
for label,data in(('truncated',compressed[:-1]),('trailing',compressed+b'x'),('concatenated',compressed+compressed),
                   ('badCRC',compressed[:-8]+bytes([compressed[-8]^1])+compressed[-7:]),('empty',b'')):
    bad('gzip refuses '+label,lambda d=data:ns['complete_gzip'](MemoryPath(d)))
bad('nonzero tar terminal padding',lambda:ns['check_padding'](total,tail[:-1]+b'x',end))
bad('missing second tar terminator block',lambda:ns['check_padding'](10240,bytes(10240),9728))

good('actual fixed three sizes below64MiB',lambda:need(ns['PART_SIZES']==(50331648,50331648,32095768)and sum(ns['PART_SIZES'])==132759064 and max(ns['PART_SIZES'])<=64*2**20))
sink=io.BytesIO();digest=hashlib.sha256()
good('stream exact synthetic split count',lambda:ns['copy_exact'](io.BytesIO(b'abcdef'),sink,5,digest))
good('split copied exact prefix hash',lambda:need(sink.getvalue()==b'abcde'and digest.hexdigest()==hashlib.sha256(b'abcde').hexdigest()))
bad('split refuses truncated source',lambda:ns['copy_exact'](io.BytesIO(b'abc'),io.BytesIO(),4,hashlib.sha256()))
bad('split refuses bool count',lambda:ns['copy_exact'](io.BytesIO(b'abc'),io.BytesIO(),True,hashlib.sha256()))
class ShortWrite(io.BytesIO):
    def write(self,data):return len(data)-1
bad('split refuses short output write',lambda:ns['copy_exact'](io.BytesIO(b'abc'),ShortWrite(),3,hashlib.sha256()))
ns['PART_SIZES']=(3,3,1)
store={};parts=[]
for index,body in enumerate((b'abc',b'def',b'g')):
    name='whole-failed-audit-generation.tar.gz.part-'+str(index).zfill(3);store[str(ns['OUT']/name)]=body
    parts.append({'index':index,'name':name,'bytes':len(body),'sha256':hashlib.sha256(body).hexdigest()})
ns['row']=lambda path:{'kind':'file','size':len(store[path]),'sha256':hashlib.sha256(store[path]).hexdigest()}
ns['opened']=lambda path,item:io.BytesIO(store[str(path)])
good('ordered concatenation verifies original hash',lambda:ns['recombine'](parts,7,hashlib.sha256(b'abcdefg').hexdigest()))
bad('reordered parts refused',lambda:ns['recombine'](parts[::-1],7,hashlib.sha256(b'abcdefg').hexdigest()))
bad('missing part refused',lambda:ns['recombine'](parts[:-1],7,hashlib.sha256(b'abcdefg').hexdigest()))
bad('wrong concatenation hash refused',lambda:ns['recombine'](parts,7,'0'*64))
for key,value in(('index',False),('bytes',3.0),('name','../wrong'),('sha256','0'*64)):
    changed=copy.deepcopy(parts);changed[0][key]=value
    bad('part strict refusal '+key,lambda p=changed:ns['recombine'](p,7,hashlib.sha256(b'abcdefg').hexdigest()))
tree=ast.parse(source)
good('no filesystem tar extraction calls',lambda:need(not any(isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and n.func.attr in('extract','extractall')for n in ast.walk(tree))))
pure=False
with destination.open('x')as f:
    json.dump({'schema':'hol_completed_audit_portable_pure_worker_results_v1','worker_sha256':hashlib.sha256(source).hexdigest(),
        'cases':cases,'total':len(cases),'passed':len(cases),'positive':sum(c['expected']=='pass'for c in cases),
        'refusal':sum(c['expected']=='refuse'for c in cases),'actual_archive_payload_read':False,'original_inventory_paths_opened':False,
        'worker_main_invoked':False,'proof_acceptance':False,'full_port_complete':False},f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'total':len(cases),'passed':len(cases),'positive':sum(c['expected']=='pass'for c in cases),'refusal':sum(c['expected']=='refuse'for c in cases),'actual_archive_payload_read':False}))
