#!/usr/bin/env python3
"""Preserve the completed failed attempt and controls before any repair."""
import hashlib
import json
from pathlib import Path
import tarfile

ROOT=Path(__file__).resolve().parents[3]
CLOUD=ROOT/'verification/cloud'
BUILD=Path('/workspace/.proof-native/linux-pool-copy0-facts-v1')
DEST=CLOUD/'evidence/pool-copy0-facts-failure-v1'
OUTER=Path('/workspace/.proof-native/cloud-bootstrap/pool-copy0-facts-v1.log')

def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()

def require(ok,message):
    if not ok: raise RuntimeError(message)

def read(path):
    return json.loads(Path(path).read_bytes())

def write(path,value):
    with Path(path).open('x') as stream:
        json.dump(value,stream,indent=2,sort_keys=True);stream.write('\n')

def main():
    result=read(BUILD/'partial-extension-result.json')
    require(result['status']!='passed' and not result['proof_acceptance'], 'not a failed source attempt')
    failing=BUILD/'evidence/20261204T020202-7bd88f6562504c0caf572f80911d8a78/receipt.json'
    receipt=read(failing)
    require(receipt['status']=='command_failed' and type(receipt['exit_code']) is int and receipt['exit_code']==1, 'failure receipt changed')
    require('zero_unsigned' in (failing.parent/'command.log').read_text(), 'expected failure absent')
    require(sha(CLOUD/'pool-copy0-facts-root-launch-plan-v1.json')=='290f4d18b0e4ad1a3baf63486c1e0bfb9f7ae8fc7375b531c8f2be1503bb8e09','root launch changed')
    grow=ROOT/'rocq/AguaLArenaPoolGrow0.v'
    require(sha(grow)==sha(BUILD/grow.name)=='4706e72d9bb9fd86b31a976ba651d0a8a240b6167500c6c78cfb189fd8cd4919','Grow0 changed before preservation')
    files={}
    directories=[]
    for p in sorted(BUILD.rglob('*')):
        require(not p.is_symlink(),'unexpected symlink in failed build')
        if p.is_dir(): directories.append('build/'+str(p.relative_to(BUILD)))
        elif p.is_file(): files['build/'+str(p.relative_to(BUILD))]=p
        else: raise RuntimeError('unexpected special file in failed build')
    controls={grow,OUTER,Path(__file__),CLOUD/'pool-copy0-facts-root-launch-plan-v1.json',
              CLOUD/'pool-copy0-facts-launch-candidate-v1.json',CLOUD/'pool-copy0-root-reviewed-launch-plan-v1.json',
              CLOUD/'pool-copy0-facts-independent-source-review-v1.json',
              CLOUD/'pool-copy0-string-query-source-preparation-v1.json'}
    for name in receipt['inputs']:
        p=Path(name)
        if not p.is_relative_to(BUILD): controls.add(p)
    controls.add(CLOUD/'rocq_fresh.py')
    for rel in ['evidence/pool-copy0-facts-source-v1/manifest.json','evidence/pool-copy0-string-query-source-v1/manifest.json']:
        p=CLOUD/rel;controls.add(p)
        for path,digest in read(p)['files'].items():
            target=ROOT/path;require(sha(target)==digest,'frozen source changed: '+path);controls.add(target)
    for p in sorted(controls):
        require(p.is_absolute() and p.is_file() and not p.is_symlink(),'invalid control path')
        require(p.is_relative_to(Path('/workspace')),'control outside workspace')
        files['controls/'+str(p.relative_to('/workspace'))]=p
    for p in files.values():
        require(p.suffix!='.env','private environment file must not enter evidence')
    rows={name:{'source':str(p),'sha256':sha(p),'bytes':p.stat().st_size} for name,p in files.items()}
    DEST.mkdir(exist_ok=False)
    archive=DEST/'failed-build-and-controls.tar.gz'
    with archive.open('xb') as stream:
        with tarfile.open(fileobj=stream,mode='w:gz',compresslevel=3) as tar:
            for name in directories:
                info=tarfile.TarInfo(name);info.type=tarfile.DIRTYPE;info.mode=0o755;tar.addfile(info)
            for name,p in files.items(): tar.add(p,arcname=name,recursive=False)
    actual=set();actual_dirs=set()
    with tarfile.open(archive,'r:gz') as tar:
        for member in tar:
            require(member.name not in actual and member.name not in actual_dirs,'duplicate archive member')
            if member.isdir(): actual_dirs.add(member.name);continue
            require(member.isfile() and member.name in rows,'unexpected archive member')
            with tar.extractfile(member) as stream: digest=hashlib.file_digest(stream,'sha256').hexdigest()
            require(digest==rows[member.name]['sha256'] and member.size==rows[member.name]['bytes'],'archive readback differs')
            actual.add(member.name)
    require(actual==set(rows) and actual_dirs==set(directories),'archive incomplete')
    for name,p in files.items(): require(sha(p)==rows[name]['sha256'],'source changed during preservation')
    manifest={
        'schema':'pool_copy0_facts_failure_preservation_v1','status':'complete_archive_and_all_member_readback_verified_before_repair',
        'archive':str(archive.relative_to(ROOT)),'archive_sha256':sha(archive),'archive_bytes':archive.stat().st_size,
        'files':rows,'file_count':len(rows),'directory_count':len(directories),
        'failed_build':str(BUILD),'outer_log':str(OUTER),'failure_receipt_sha256':sha(failing),
        'failure_log_sha256':sha(failing.parent/'command.log'),'failure':'AguaLArenaPoolGrow0.v:83 zero_unsigned unresolved',
        'source_before_sha256':sha(grow),'root_launch_sha256':sha(CLOUD/'pool-copy0-facts-root-launch-plan-v1.json'),
        'frozen623_manifest_sha256':sha(CLOUD/'evidence/pool-copy0-string-query-source-v1/manifest.json'),
        'all_files_and_directories_preserved':True,'every_tar_file_readback_hashed':True,
        'new_source_edits_before_archive':False,'kernel_executed':False,'proof_acceptance':False,'full_port_complete':False,
    }
    write(DEST/'manifest.json',manifest)
    print(json.dumps({'archive_sha256':sha(archive),'manifest_sha256':sha(DEST/'manifest.json'),
                     'files':len(rows),'directories':len(directories),'archive_bytes':archive.stat().st_size},indent=2))

if __name__=='__main__':main()
