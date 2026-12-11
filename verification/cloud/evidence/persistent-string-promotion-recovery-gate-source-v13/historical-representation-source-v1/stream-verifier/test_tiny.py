"""Owned fictional archives only. Never opens a real archive/native payload."""
import ast,copy,hashlib,io,json,tarfile,zlib
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/stream-verifier')
checks=[]
def check(name,value):
    if not value:raise AssertionError(name)
    checks.append(name)
def reject(name,fn):
    try:fn()
    except (ValueError,KeyError,TypeError,OverflowError,zlib.error):checks.append(name);return
    raise AssertionError('accepted '+name)
def zip_bytes(raw):
    encoder=zlib.compressobj(level=1,wbits=31)
    return encoder.compress(raw)+encoder.flush()
def digest(raw):return hashlib.sha256(raw).hexdigest()
def fixture(entries=None,format=tarfile.PAX_FORMAT,global_pax=None):
    entries=entries or [('generation',None),('generation/tiny.txt',b'hello archive'),('generation/empty',b''),('generation/'+('long-name-'*16)+'\u03bb.txt',b'long path')]
    stream=io.BytesIO();inventory={}
    with tarfile.open(fileobj=stream,mode='w',format=format,pax_headers=global_pax)as tar:
        for name,data in entries:
            info=tarfile.TarInfo(name);info.uid=1000;info.gid=1001;info.mode=0o755 if data is None else 0o640
            info.mtime=1796971905
            if format==tarfile.PAX_FORMAT:info.pax_headers['mtime']='1796971905.340517371'
            if data is None:info.type=tarfile.DIRTYPE;info.size=0
            else:info.size=len(data)
            tar.addfile(info,None if data is None else io.BytesIO(data))
            row={'kind':'directory'if data is None else'file','mode':(0o040000 if data is None else 0o100000)|info.mode,'uid':info.uid,'gid':info.gid,'mtime_ns':1796971905340517371,'size':0 if data is None else len(data)}
            if data is not None:row['sha256']=digest(data)
            inventory[name]=row
    raw=stream.getvalue();last_end=0
    with tarfile.open(fileobj=io.BytesIO(raw),mode='r:')as tar:
        for member in tar:last_end=member.offset_data+((member.size+511)//512)*512
    archive=zip_bytes(raw)
    policy={'archive_sha256':digest(archive),'archive_bytes':len(archive),'expected_inventory_members':len(inventory),'regular_bytes':sum(v['size']for v in inventory.values()if v['kind']=='file'),'exact_end_padding':len(raw)-last_end,'max_uncompressed_bytes':min(256*2**20,max(10240,len(raw)+10240))}
    return raw,archive,inventory,policy,last_end
def repack(raw,policy):
    b=zip_bytes(raw);p=dict(policy,archive_sha256=digest(b),archive_bytes=len(b));return b,p
def checksum(header):
    h=bytearray(header);h[148:156]=b' '*8;h[148:156]=('%06o\0 '%sum(h)).encode();return bytes(h)
def replace_first_pax(raw,payload):
    h=bytearray(raw[:512]);old=int(h[124:136].rstrip(b'\0 '),8);oldextent=((old+511)//512)*512
    h[124:136]=('%011o\0'%len(payload)).encode();h=checksum(h)
    return h+payload+bytes((-len(payload))%512)+raw[512+oldextent:]
def pax_record(key,value):
    body=(key+'='+value+'\n').encode();size=len(body)+2
    while True:
        record=str(size).encode()+b' '+body
        if len(record)==size:return record
        size=len(record)
def main():
    source=(H/'stream_verifier.py').read_bytes();ns={'__name__':'_tiny_verifier'};exec(compile(source,'<tiny-owned-stream-verifier>','exec'),ns);verify=ns['verify_archive']
    raw,archive,inventory,policy,last=fixture();result=verify(archive,inventory,policy)
    check('complete tiny PAX archive',result['inventory_members_verified']==len(inventory)and result['regular_bytes_verified']==policy['regular_bytes'])
    check('single gzip full metadata and SHA256',result['single_gzip_envelope_crc_size_eof_verified']and result['complete_member_metadata_and_sha256_verified'])
    check('exact padding and decoded total',result['zero_end_padding_bytes']==policy['exact_end_padding']and result['observed_uncompressed_bytes']==len(raw))
    check('no member cache or byte result',result['member_payload_cache_bytes']==0 and result['archive_or_member_bytes_returned']is False)
    check('JSON metadata result',json.loads(json.dumps(result))==result)
    check('payload workspace cap',result['transient_payload_workspace_reserve_bytes']==4*2**20)
    r2,a2,i2,p2,_=fixture([('generation',None),('generation/chunked.bin',b'x'*(2**20+12345))]);v2=verify(a2,i2,p2)
    check('owned1MiB-plus member streams bounded',v2['regular_bytes_verified']==2**20+12345 and v2['maximum_decompressed_block_bytes']<=2**20)
    check('decoded chunks actually exercise maximum',v2['maximum_decompressed_block_bytes']==2**20)
    for name,b in [('truncated trailer',archive[:-1]),('concatenated member',archive+archive),('trailing compressed byte',archive+b'x'),('gzip CRC',archive[:-8]+bytes([archive[-8]^1])+archive[-7:]),('gzip ISIZE',archive[:-4]+bytes([archive[-4]^1])+archive[-3:])]:
        p=dict(policy,archive_sha256=digest(b),archive_bytes=len(b));reject(name,lambda b=b,p=p:verify(b,inventory,p))
    reject('archive digest before decode',lambda:verify(archive+b'x',inventory,policy))
    for name,field,value in [('boolean membercount','expected_inventory_members',True),('boolean archivebytes','archive_bytes',True),('invalid digest','archive_sha256','F'*64),('too many members','expected_inventory_members',16385),('decoded cap above policy','max_uncompressed_bytes',256*2**20+1),('misaligned padding','exact_end_padding',1025)]:
        p=dict(policy);p[field]=value;reject(name,lambda p=p:verify(archive,inventory,p))
    p=dict(policy);p['extra']=None;reject('extra policy field',lambda:verify(archive,inventory,p))
    p=dict(policy);p.pop('regular_bytes');reject('missing policy field',lambda:verify(archive,inventory,p))
    for name,field,value in [('mode mismatch','mode',0o100600),('uid mismatch','uid',12),('gid mismatch','gid',13),('mtime mismatch','mtime_ns',1),('digest mismatch','sha256','0'*64),('boolean UID','uid',True),('boolean mtime','mtime_ns',True),('invalid file kind','kind','symlink')]:
        inv=copy.deepcopy(inventory);inv['generation/tiny.txt'][field]=value;reject(name,lambda inv=inv:verify(archive,inv,policy))
    inv=copy.deepcopy(inventory);inv['generation/tiny.txt']['size']+=1;p=dict(policy,regular_bytes=policy['regular_bytes']+1);reject('size mismatch',lambda:verify(archive,inv,p))
    inv=copy.deepcopy(inventory);inv['generation/tiny.txt']['sha256']='g'*64;reject('invalid expected digest',lambda:verify(archive,inv,policy))
    inv=copy.deepcopy(inventory);inv['../escape']=inv.pop('generation/tiny.txt');reject('inventory traversal path',lambda:verify(archive,inv,policy))
    bad=bytearray(raw);bad[0]^=1;b,p=repack(bytes(bad),policy);reject('tar header checksum',lambda:verify(b,inventory,p))
    bad=bytearray(raw);bad[257:263]=b'wrong!';bad[:512]=checksum(bad[:512]);b,p=repack(bytes(bad),policy);reject('tar header magic',lambda:verify(b,inventory,p))
    bad=bytearray(raw);bad[124:136]=b'\x80'+bytes(11);bad[:512]=checksum(bad[:512]);b,p=repack(bytes(bad),policy);reject('base256 size',lambda:verify(b,inventory,p))
    bad=bytearray(raw);bad[124:136]=('%011o\0'%(65536+1)).encode();bad[:512]=checksum(bad[:512]);b,p=repack(bytes(bad),policy);reject('oversized PAX before allocation',lambda:verify(b,inventory,p))
    for name,payload in [('duplicate PAX key',pax_record('mtime','1796971905.340517371')*2),('unknown PAX key',pax_record('atime','1')+pax_record('mtime','1796971905.340517371')),('PAX zero length',b'0 mtime=0\n'),('PAX missing newline',b'11 mtime=0x'),('PAX malformed decimal',b'x mtime=0\n'),('PAX nanosecond overflow',pax_record('mtime','1.0000000001')),('PAX exponent',pax_record('mtime','1e999')),('PAX traversal path',pax_record('mtime','1796971905.340517371')+pax_record('path','../escape'))]:
        b,p=repack(replace_first_pax(raw,payload),policy);reject(name,lambda b=b,p=p:verify(b,inventory,p))
    bad=bytearray(raw);bad[-1]=1;b,p=repack(bytes(bad),policy);reject('nonzero tar endpadding',lambda:verify(b,inventory,p))
    for name,data in [('extra zero padding',raw+bytes(20480)),('too short terminal padding',raw[:last]+bytes(512)),('misaligned zero padding',raw+bytes(512))]:
        b,p=repack(data,policy);reject(name,lambda b=b,p=p:verify(b,inventory,p))
    _,duplicate,_,duppolicy,_=fixture([('generation',None),('generation/tiny.txt',b'hello archive'),('generation/tiny.txt',b'hello archive')])
    duppolicy.update(expected_inventory_members=len(inventory),regular_bytes=policy['regular_bytes']);reject('duplicate real member',lambda:verify(duplicate,inventory,duppolicy))
    _,missing,_,missingpolicy,_=fixture([('generation',None),('generation/tiny.txt',b'hello archive')]);missingpolicy.update(expected_inventory_members=len(inventory),regular_bytes=policy['regular_bytes']);reject('missing real members',lambda:verify(missing,inventory,missingpolicy))
    _,extra,_,extrapolicy,_=fixture([('generation',None),('generation/unlisted.txt',b'hello archive')]);extrapolicy.update(expected_inventory_members=len(inventory),regular_bytes=policy['regular_bytes']);reject('unlisted real member',lambda:verify(extra,inventory,extrapolicy))
    _,bare,bareinv,barepolicy,_=fixture([('generation',None),('generation/tiny.txt',b'hello archive')],format=tarfile.USTAR_FORMAT);reject('missing mandatory PAX mtime',lambda:verify(bare,bareinv,barepolicy))
    _,globalbytes,globalinv,globalpolicy,_=fixture(global_pax={'comment':'unallowed-global'});reject('global PAX extension',lambda:verify(globalbytes,globalinv,globalpolicy))
    payload=b''.join(pax_record(k,v)for k,v in [('mtime','1796971905.340517371'),('path','generation/'),('uid','1000'),('gid','1001'),('size','0')])
    b,p=repack(replace_first_pax(raw,payload),policy);check('explicit PAX path and numeric overrides',verify(b,inventory,p)['inventory_members_verified']==len(inventory))
    for name,k,v in [('PAX UID mismatch','uid','12'),('PAX GID mismatch','gid','13'),('PAX directory size mismatch','size','1'),('PAX noncanonical integer','uid','01000')]:
        payload=pax_record('mtime','1796971905.340517371')+pax_record(k,v);b,p=repack(replace_first_pax(raw,payload),policy);reject(name,lambda b=b,p=p:verify(b,inventory,p))
    bad=bytearray(raw);h=bytearray(bad[1024:1536]);h[156:157]=b'2';h[157:161]=b'evil';bad[1024:1536]=checksum(h);b,p=repack(bytes(bad),policy);reject('symlink and link target excluded',lambda:verify(b,inventory,p))
    b,p=repack(raw[:1024]+bytes(9216),policy);reject('orphan PAX before end',lambda:verify(b,inventory,p))
    with tarfile.open(fileobj=io.BytesIO(raw),mode='r:')as tar:
        tiny=next(m for m in tar if m.name=='generation/tiny.txt');pad_offset=tiny.offset_data+tiny.size
    bad=bytearray(raw);bad[pad_offset]=1;b,p=repack(bytes(bad),policy);reject('nonzero regular-member alignment padding',lambda:verify(b,inventory,p))
    p=dict(policy,archive_sha256=digest(b'not gzip'),archive_bytes=8);reject('non-gzip authenticated fictional bytes',lambda:verify(b'not gzip',inventory,p))
    check('exact negative nanosecond parser',ns['_mtime_ns']('-1.000000001')==-1000000001)
    check('exact nanosecond trailing-zero parser',ns['_mtime_ns']('1796971905.340517370')==1796971905340517370)
    reject('PAX unsafe name byte bound',lambda:ns['_name']('a'*4097))
    over=zip_bytes(bytes(2**20+1));overpolicy=dict(policy,archive_sha256=digest(over),archive_bytes=len(over),max_uncompressed_bytes=10240,regular_bytes=policy['regular_bytes']);reject('bounded decompression total',lambda:verify(over,inventory,overpolicy))
    check('production has only pure imports',all(n.module is None if isinstance(n,ast.ImportFrom)else all(a.name in('hashlib','re','zlib')for a in n.names)for n in ast.parse(source).body if isinstance(n,(ast.Import,ast.ImportFrom))))
    check('production has no filesystem/process/network names',not any(isinstance(n,ast.Name)and n.id in('open','Path','os','sys','subprocess','socket','requests','tarfile','gzip')for n in ast.walk(ast.parse(source))))
    result={'schema':'promotion_tiny_owned_archive_verifier_source_checks_v1','source':{'path':str(H/'stream_verifier.py'),'sha256':digest(source)},'checks':checks,'checks_passed':len(checks),'largest_owned_fixture_regular_bytes':2**20+12345,'actual_archive_or_part_or_native_payload_read':False,'actual_archive_decoded':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    encoded=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode()
    with(H/'source-checks-final.json').open('xb')as f:f.write(encoded)
    print(json.dumps({'checks_passed':len(checks),'source_sha256':digest(source),'report_sha256':digest(encoded),'full_port_complete':False},sort_keys=True))
if __name__=='__main__':main()
