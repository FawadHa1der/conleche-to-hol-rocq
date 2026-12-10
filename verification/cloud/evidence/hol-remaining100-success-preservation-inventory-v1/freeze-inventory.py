"""Finite read-only stream inventory; never decodes a payload or starts a job."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import stat

HERE = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-inventory-v1')
STAT_KEYS = ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')
PINS = {'initial-census.json':'d57baed9c041eb7cc05665c5c242751f63a6315e3d4b2936151d9c5eb29ba40c',
        'union-census-v2.json':'85250db6eb142229fd71b61d9a3c6ee9ec624b9be0161142e81d673b157f4653'}

def need(value, message):
    if not value: raise ValueError(message)

def identity(s):
    return {k:getattr(s,'st_'+k) for k in STAT_KEYS}

def canonical(raw):
    p=Path(raw)
    need(type(raw) is str and p.is_absolute() and str(p)==raw and '..' not in p.parts,'canonical path')
    need(all(x!='.env' and not x.endswith('.env') for x in p.parts),'no environment input')
    parents={}
    for a in reversed(p.parents):
        s=a.lstat()
        need(stat.S_ISDIR(s.st_mode) and a.resolve(strict=True)==a,'canonical ancestor')
        parents[a]=(s.st_dev,s.st_ino,s.st_mode,s.st_nlink)
    return p,parents

def observe(raw, expected):
    p,parents=canonical(raw); before=p.lstat()
    need(identity(before)=={k:expected[k] for k in STAT_KEYS},'retained metadata changed: '+raw)
    need(p.resolve(strict=True)==p,'aliased input')
    value={'path':raw,'kind':expected['kind'],**identity(before)}
    if value['kind']=='file':
        need(stat.S_ISREG(before.st_mode) and before.st_nlink==1,'single-link file')
        h=hashlib.sha256(); count=0
        fd=os.open(p,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK)
        try:
            need(identity(os.fstat(fd))==identity(before),'opened file differs')
            while block:=os.read(fd,1048576): h.update(block); count+=len(block)
            need(identity(os.fstat(fd))==identity(before),'opened file changed')
        finally: os.close(fd)
        need(count==before.st_size,'complete bytes')
        value['sha256']=h.hexdigest()
        need(expected.get('expected_sha256') in (None,value['sha256']),'historical hash differs: '+raw)
    else: need(value['kind']=='directory' and stat.S_ISDIR(before.st_mode),'real directory')
    need(identity(p.lstat())==identity(before) and p.resolve(strict=True)==p,'path changed')
    for a,old in parents.items():
        s=a.lstat();need((s.st_dev,s.st_ino,s.st_mode,s.st_nlink)==old and a.resolve(strict=True)==a,'ancestor changed')
    return value

def save(name, value):
    with (HERE/name).open('x') as f:
        json.dump(value,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n');f.flush();os.fsync(f.fileno())

def main():
    controls={}
    for name,digest in PINS.items():
        raw=(HERE/name).read_bytes();need(hashlib.sha256(raw).hexdigest()==digest,'census source differs')
        controls[name]=json.loads(raw)
    initial=controls['initial-census.json']; union=controls['union-census-v2.json']
    roots=initial['roots']; files=union['payload_files']
    need(len(roots)==12 and len(files)==1518 and sum(x['size'] for x in files.values())==641464318,'closed finite census')
    need(not set(files)&set(union['external_old_payloads']),'external legacy payload duplicated')
    def memberships():
        for raw,children in initial['directory_membership'].items():
            p,_=canonical(raw)
            need(sorted(str(x) for x in p.iterdir())==children,'declared membership changed: '+raw)
    memberships(); expected={}
    for name,value in initial['rows'].items():
        if value['kind']=='directory': expected[name]=value
    for raw,value in files.items():
        matches=[(label,Path(root)) for label,root in roots.items() if Path(raw).is_relative_to(root)]
        need(len(matches)<=1,'overlapping roots')
        if matches:
            label,root=matches[0];name=label+'/'+Path(raw).relative_to(root).as_posix()
        else: name='controls/'+raw.lstrip('/')
        need(name not in expected,'duplicate member');expected[name]=value
    expected=dict(sorted(expected.items()))
    before={name:observe(value['path'],value) for name,value in expected.items()}
    memberships()
    after={name:observe(value['path'],value) for name,value in expected.items()}
    memberships();need(before==after,'before/after exact stream inventory differs')
    save('inventory.json',before)
    report={'schema':'hol_remaining100_success_preservation_inventory_observation_v1',
        'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'roots':roots,'input_census_pins':{str(HERE/k):v for k,v in PINS.items()},
        'inventory':{'path':str(HERE/'inventory.json'),'sha256':hashlib.sha256((HERE/'inventory.json').read_bytes()).hexdigest()},
        'member_count':len(before),'file_count':len(files),'directory_count':len(before)-len(files),
        'file_bytes':sum(x['size'] for x in files.values()),'hash_passes':2,'stream_chunk_bytes':1048576,
        'declared_directory_memberships_exact':True,'before_after_identical':True,
        'external_old_payloads':union['external_old_payloads'],'external_payload_bytes_read':False,
        'artifact_content_interpreted':False,'archive_or_compression_executed':False,
        'original42729_terminal_still_lost':True,'proof_acceptance':False,'full_port_complete':False}
    save('inventory-observation.json',report)
    print(json.dumps({'file_count':len(files),'directory_count':report['directory_count'],'file_bytes':report['file_bytes'],
                      'inventory_sha256':report['inventory']['sha256'],'both_passes_identical':True},sort_keys=True))

if __name__=='__main__': main()
