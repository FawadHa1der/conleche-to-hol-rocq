#!/usr/bin/env python3
"""Preserve completed unified-v2 failure before its explicit-argument repair."""
import hashlib
import json
from pathlib import Path
import tarfile

ROOT=Path(__file__).resolve().parents[3]
CLOUD=ROOT/'verification/cloud'
BUILD=Path('/workspace/.proof-native/linux-x64-decline-unified-v2')
DEST=CLOUD/'evidence/x64-decline-unified-failure-v2'
LOG=Path('/workspace/.proof-native/cloud-bootstrap/x64-decline-unified-v2.log')

def sha(path):
    with Path(path).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def need(ok,message):
    if not ok:raise RuntimeError(message)
def read(path):return json.loads(Path(path).read_bytes())
def write(path,value):
    with Path(path).open('x') as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
def signature(path):
    s=Path(path).lstat();return [s.st_dev,s.st_ino,s.st_mode,s.st_size,s.st_mtime_ns,s.st_ctime_ns]

def main():
    launch_path=CLOUD/'x64-decline-unified-root-launch-plan-v3.json'
    need(sha(launch_path)=='3ed7e95d830d2b7f30ac048563b0d1cd876e2eb1f9aa6c1c0e0b397d908f077f','root launch changed')
    launch=read(launch_path)
    need(sha(BUILD/'request.json')==launch['expected_request_sha256']=='88a02d7832e873bd3c82663ade4ada8b84cdd306d1d16a74f51c3d1e9e8ae906','request differs')
    need(read(BUILD/'request.json')==launch['expected_request'],'actual request differs')
    failed=BUILD/'evidence/20261204T021610-2a968907e3384a7a8ca4b19f805e8341/receipt.json'
    receipt=read(failed)
    need(receipt['status']=='command_failed' and type(receipt['exit_code']) is int and receipt['exit_code']==1,'failure differs')
    need('line 212' in (failed.parent/'command.log').read_text() and 'ReadOnlyInstruction' in (failed.parent/'command.log').read_text(),'expected compiler failure absent')
    target=ROOT/'rocq/X64DeclineUnified.v'
    need(sha(target)==sha(BUILD/target.name)==launch['target_sha256']=='7f6636e84a736439add2ea16685a28d210d67f543ab38803724fec4bb8f31204','target changed before archive')
    plan=read(BUILD/'source-plan.json');identity=read(BUILD/'identity.json')
    need(sha(BUILD/'source-plan.json')==launch['plan_sha256'] and sha(BUILD/'source-pins.json')==launch['source_pins_sha256'],'staged plan/pins changed')
    files={};dirs=[]
    for p in sorted(BUILD.rglob('*')):
        need(not p.is_symlink(),'symlink in failed build')
        if p.is_dir():dirs.append('build/'+str(p.relative_to(BUILD)))
        else:need(p.is_file(),'special failed-build file');files['build/'+str(p.relative_to(BUILD))]=p
    controls={launch_path,LOG,Path(__file__),CLOUD/'x64-decline-unified-source-plan-v2.json',CLOUD/'x64-decline-unified-repair-independent-source-review-v2.json',CLOUD/'X64_DECLINE_UNIFIED_SCOPE_V1.md'}
    for name,digest in receipt['inputs'].items():
        need(sha(name)==digest,'failed receipt input changed: '+name)
        if not Path(name).is_relative_to(BUILD):controls.add(Path(name))
    for name,digest in identity['frozen_helpers'].items():
        need(sha(CLOUD/name)==digest,'driver helper changed');controls.add(CLOUD/name)
    for name,row in plan['modules'].items():
        p=ROOT/row['path'];need(sha(p)==sha(BUILD/(name+'.v'))==row['sha256'],'source map changed');controls.add(p)
    for directory in ['x64-decline-unified-source-v1','x64-decline-unified-repair-v2']:
        for p in (CLOUD/'evidence'/directory).rglob('*'):
            if p.is_file():controls.add(p)
    for p in sorted(controls):
        need(p.is_file() and not p.is_symlink() and p.is_relative_to('/workspace'),'invalid control')
        files['controls/'+str(p.relative_to('/workspace'))]=p
    rows={}
    for name,p in files.items():
        need(p.suffix!='.env','private environment file')
        before=signature(p);digest=sha(p);need(signature(p)==before,'file changed during hash')
        rows[name]={'source':str(p),'sha256':digest,'bytes':p.stat().st_size,'stat':before}
    DEST.mkdir(exist_ok=False);archive=DEST/'failed-build-and-controls.tar.gz'
    with archive.open('xb') as stream:
        with tarfile.open(fileobj=stream,mode='w:gz',compresslevel=3) as tar:
            for name in dirs:
                info=tarfile.TarInfo(name);info.type=tarfile.DIRTYPE;info.mode=0o755;tar.addfile(info)
            for name,p in files.items():tar.add(p,arcname=name,recursive=False)
    members=set();directories=set()
    with tarfile.open(archive,'r:gz') as tar:
        for m in tar:
            need(m.name not in members and m.name not in directories,'duplicate archive member')
            if m.isdir():directories.add(m.name);continue
            need(m.isfile() and m.name in rows,'unexpected archive member')
            with tar.extractfile(m) as stream:digest=hashlib.file_digest(stream,'sha256').hexdigest()
            need(digest==rows[m.name]['sha256'] and m.size==rows[m.name]['bytes'],'archive member differs');members.add(m.name)
    need(members==set(rows) and directories==set(dirs),'archive missing members')
    for name,p in files.items():need(signature(p)==rows[name]['stat'] and sha(p)==rows[name]['sha256'],'input changed during archive')
    report={'schema':'x64_decline_unified_failure_preservation_v2','status':'complete_archive_and_every_member_readback_verified_before_source_repair','files':rows,'file_count':len(rows),'directory_count':len(dirs),'archive':str(archive.relative_to(ROOT)),'archive_sha256':sha(archive),'archive_bytes':archive.stat().st_size,'failed_build':str(BUILD),'source_sha256':sha(target),'root_launch_sha256':sha(launch_path),'request_sha256':sha(BUILD/'request.json'),'failure_receipt_sha256':sha(failed),'failure_log_sha256':sha(failed.parent/'command.log'),'outer_log_sha256':sha(LOG),'outer_execution_from_coordinator':{'session_id':17136,'collected_exit_code':1},'failure':'line212 frame lemma application supplies ReadOnlyInstruction where explicit labels:string->word is required','original_inputs_unmodified':True,'every_archive_file_rehashed':True,'kernel_executed':False,'proof_acceptance':False,'full_port_complete':False}
    write(DEST/'manifest.json',report)
    print(json.dumps({'archive_sha256':sha(archive),'manifest_sha256':sha(DEST/'manifest.json'),'files':len(rows),'directories':len(dirs),'archive_bytes':archive.stat().st_size},indent=2))

if __name__=='__main__':main()
