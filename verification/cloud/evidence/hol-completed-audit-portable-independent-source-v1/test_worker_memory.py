"""Independent selected-definition tests using only synthetic in-memory archives/parts."""
import ast, contextlib, copy, decimal, gzip, hashlib, io, json, pathlib, stat, tarfile, zlib
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud'
S=C/'evidence/hol-completed-audit-portable-source-v1/worker.py'
D=C/'evidence/hol-completed-audit-portable-independent-source-v1'
raw=S.read_bytes();tree=ast.parse(raw)
names={'need','same','check_member','complete_gzip','check_padding','verify_tar','copy_exact','recombine'}
nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in names]
assert {n.name for n in nodes}==names
ns={'decimal':decimal,'stat':stat,'hashlib':hashlib,'tarfile':tarfile,'zlib':zlib}
exec(compile(ast.Module(body=nodes,type_ignores=[]),'selected-portable-worker','exec'),ns)
constants={n.targets[0].id:ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign)
           and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in {'ARCHIVE_SHA','ARCHIVE_BYTES','PART_SIZES'}}
assert constants=={'ARCHIVE_SHA':'3e62f0f380a44b589d97eaeda668bc93a43680ea64d670eb77d7d5ddd169aa05','ARCHIVE_BYTES':132759064,'PART_SIZES':(50331648,50331648,32095768)}
assert sum(constants['PART_SIZES'])==constants['ARCHIVE_BYTES'] and max(constants['PART_SIZES'])<=64*2**20
class MemoryArchive:
    def __init__(self,data):self.data=data
    def open(self,mode):assert mode=='rb';return io.BytesIO(self.data)
items=[('sample',None),('sample/alpha',b'hello\x00world'),('sample/'+'long-name-'*20,b'bytes\xff\x80\x00')]
def expected():
    return {n:{'kind':'directory' if data is None else 'file','mode':(stat.S_IFDIR|0o750) if data is None else (stat.S_IFREG|0o640),
               'uid':17,'gid':18,'mtime_ns':1000000001,'size':0 if data is None else len(data),
               **({} if data is None else {'sha256':hashlib.sha256(data).hexdigest()})} for n,data in items}
def build(rows=None,change=lambda member:None):
    stream=io.BytesIO()
    with tarfile.open(fileobj=stream,mode='w',format=tarfile.PAX_FORMAT) as tar:
        for name,data in (items if rows is None else rows):
            member=tarfile.TarInfo(name);member.type=tarfile.DIRTYPE if data is None else tarfile.REGTYPE
            member.mode=0o750 if data is None else 0o640;member.uid=17;member.gid=18;member.size=0 if data is None else len(data)
            member.pax_headers={'mtime':'1.000000001'};change(member)
            tar.addfile(member,None if data is None else io.BytesIO(data))
    return stream.getvalue()
plain=build();compressed=gzip.compress(plain,mtime=0)
def verify(payload=compressed,inventory=None):return ns['verify_tar'](io.BytesIO(payload),expected() if inventory is None else inventory)
checks=[]
def good(name,call):call();checks.append({'name':name,'expected':'pass','passed':True})
def bad(name,call):
    try:call()
    except (RuntimeError,ValueError,TypeError,KeyError,tarfile.TarError,zlib.error,EOFError,AssertionError):
        checks.append({'name':name,'expected':'refusal','passed':True});return
    raise AssertionError('accepted '+name)
def require(v):assert v
good('consecutive_PAX_headers_all_payloads',lambda:require(verify()['members']==3))
def complete():
    total,tail=ns['complete_gzip'](MemoryArchive(compressed));r=verify()
    assert total==len(plain) and ns['check_padding'](total,tail,r['last_payload_end'])==len(plain)-r['last_payload_end']
good('single_gzip_and_complete_zero_end_padding',complete)
for name,rows in [('missing',items[:-1]),('duplicate',items+[items[-1]]),('extra',items+[('extra',b'bad')]),
                  ('payload_digest',items[:1]+[(items[1][0],b'BAD!!\x00world')]+items[2:])]:
    bad('tar_'+name,lambda r=rows:verify(gzip.compress(build(r),mtime=0)))
for key,value in [('mode',0o777),('uid',100),('gid',100),('linkname','arbitrary')]:
    bad('tar_wrong_'+key,lambda k=key,v=value:verify(gzip.compress(build(change=lambda m:setattr(m,k,v)),mtime=0)))
bad('unexpected_PAX_metadata',lambda:verify(gzip.compress(build(change=lambda m:m.pax_headers.update(comment='extra')),mtime=0)))
bad('wrong_PAX_nanosecond',lambda:verify(gzip.compress(build(change=lambda m:m.pax_headers.update(mtime='1.000000002')),mtime=0)))
bad('hardlink_type',lambda:verify(gzip.compress(build(change=lambda m:setattr(m,'type',tarfile.LNKTYPE)),mtime=0)))
bad('missing_initial_header',lambda:verify(gzip.compress(bytes(512)+plain,mtime=0)))
for name,data in [('truncated',compressed[:-1]),('second_member',compressed+gzip.compress(b'',mtime=0)),('trailing_byte',compressed+b'x')]:
    bad('gzip_'+name,lambda d=data:ns['complete_gzip'](MemoryArchive(d)))
corrupt=bytearray(compressed);corrupt[-8]^=1
bad('gzip_bad_CRC',lambda:ns['complete_gzip'](MemoryArchive(bytes(corrupt))))
total,tail=ns['complete_gzip'](MemoryArchive(compressed));end=verify()['last_payload_end']
bad('nonzero_tar_end_padding',lambda:ns['check_padding'](total,tail[:-1]+b'x',end))
bad('too_short_tar_end_padding',lambda:ns['check_padding'](total,tail,total-512))
bad('bool_tar_end_offset',lambda:ns['check_padding'](total,tail,True))
for count in (0,1,1048577):
    def split(n=count):
        data=b'x'*n;out=io.BytesIO();digest=hashlib.sha256();ns['copy_exact'](io.BytesIO(data),out,n,digest)
        assert out.getvalue()==data and digest.hexdigest()==hashlib.sha256(data).hexdigest()
    good('copy_exact_'+str(count),split)
bad('short_source_split',lambda:ns['copy_exact'](io.BytesIO(b'x'),io.BytesIO(),2,hashlib.sha256()))
bad('bool_split_count',lambda:ns['copy_exact'](io.BytesIO(b'x'),io.BytesIO(),True,hashlib.sha256()))
bad('negative_split_count',lambda:ns['copy_exact'](io.BytesIO(b'x'),io.BytesIO(),-1,hashlib.sha256()))
class ShortWriter:
    def write(self,data):return len(data)-1
bad('short_output_split',lambda:ns['copy_exact'](io.BytesIO(b'xx'),ShortWriter(),2,hashlib.sha256()))
chunks=[b'aaaa',b'bbbb',b'ccc'];whole=b''.join(chunks);whole_sha=hashlib.sha256(whole).hexdigest()
ns['PART_SIZES']=(4,4,3);ns['OUT']=pathlib.Path('/synthetic-only')
parts=[{'index':i,'name':'whole-failed-audit-generation.tar.gz.part-'+str(i).zfill(3),'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()}for i,data in enumerate(chunks)]
def index(path):return int(pathlib.Path(path).name[-3:])
def row(path):
    data=chunks[index(path)];return {'kind':'file','size':len(data),'sha256':hashlib.sha256(data).hexdigest()}
@contextlib.contextmanager
def opened(path,item):yield io.BytesIO(chunks[index(path)])
ns['row']=row;ns['opened']=opened
good('small_synthetic_recombination_same_order_and_bytes',lambda:require(ns['recombine'](parts,len(whole),whole_sha)['sha256']==whole_sha))
def changed(i,k,v):
    p=copy.deepcopy(parts);p[i][k]=v;return p
for name,p in [('missing',parts[:-1]),('wrong_index',changed(0,'index',1)),('bool_index',changed(0,'index',False)),
               ('wrong_size',changed(0,'bytes',3)),('wrong_name',changed(0,'name','../part')),
               ('wrong_hash',changed(0,'sha256','0'*64))]:
    bad('recombine_'+name,lambda q=p:ns['recombine'](q,len(whole),whole_sha))
bad('recombine_wrong_total',lambda:ns['recombine'](parts,len(whole)-1,whole_sha))
bad('recombine_wrong_whole_hash',lambda:ns['recombine'](parts,len(whole),'0'*64))
assert S.read_bytes()==raw
report={'schema':'hol_completed_audit_portable_independent_memory_tests_v1','source_sha256':hashlib.sha256(raw).hexdigest(),
        'selected_definitions':sorted(names),'checks':checks,'positive':sum(c['expected']=='pass'for c in checks),
        'refusal':sum(c['expected']=='refusal'for c in checks),'exact_production_sizes_checked':constants,
        'recombination_uses_explicit_small_synthetic_sizes':True,'actual_worker_main_invoked':False,
        'actual_archive_payload_or_original_member_path_access':False,'proof_acceptance':False,'full_port_complete':False}
with (D/'worker-memory-test-results-v1.json').open('x')as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({k:report[k]for k in ('source_sha256','positive','refusal','actual_worker_main_invoked')}))
