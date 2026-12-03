"""Review-gated three small admission/auditor/server source compiles only. No proof, link, FIFO request or session launch."""
from pathlib import Path
import argparse,datetime,hashlib,json,os,re,shlex,signal,subprocess,time,traceback,sys,tempfile
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--proposal-sha256',required=True)
ap.add_argument('--build-reviewed',action='store_true');a=ap.parse_args()
proposal=L/'hol-native-promise-force-512m-controls-build-proposal-v1.json'
assert sha(proposal)==a.proposal_sha256
# Additive reference to the reviewed v3 compiler/ABI/resource map; no weakening.
q=json.loads(proposal.read_text());assert sha(__file__)==q['builder_sha256']
base=Path(q['base_proposal']['path']);assert base==L/'hol-native-promise-protocol-controls-build-proposal-v3.json'
assert sha(base)==q['base_proposal']['sha256']=='968ac7cf54a7a99dbd39dc052a634c5245d180384476097092ee73eec78784d5'
d=json.loads(base.read_text());assert len(d['new_sources'])==len(q['controls'])==3
assert d['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=3145728)
assert q['limits']==dict(d['limits'],group_rss_kib=524288,prelaunch_free_kib=2621440);d['limits']=dict(q['limits'])
old_directory=d['build_directory'];old_receipt=json.loads(Path(d['actual_fresh_source_build']).read_text())
old_source_directory=str(Path(old_receipt['new_source_outputs'][0]['cmo']).parent)
assert sha(q['actual_source_receipt']['path'])==q['actual_source_receipt']['sha256']
source_receipt=json.loads(Path(q['actual_source_receipt']['path']).read_text());source=source_receipt['new_source_outputs'][0]
assert source_receipt['status']=='native_promise_force_source_built_not_executed'and source_receipt['kernel_or_session_not_executed']
source_directory=str(Path(source['cmo']).parent)
items=[]
for old,control in zip(d['new_sources'],q['controls']):
 assert old['unit'].replace('promise_protocol','promise_force')==control['unit'];item=dict(old)
 item['unit']=control['unit'];item['compiled_name']=old['compiled_name'].replace('promise_protocol','promise_force')
 item['available_globals']=q['available_globals']
 item['source']=control['source']['path'];item['source_sha256']=control['source']['sha256']
 item['command']=[arg.replace(old_directory,q['build_directory']).replace(old_source_directory,source_directory).replace('native_promise_protocol_','native_promise_force_')for arg in old['command']]
 item['command']=item['command'][:1]+['-I',q['accepted_protocol_directory']]+item['command'][1:]
 assert item['command']==control['command']
 items.append(item)
d['new_sources']=items;d['build_directory']=q['build_directory']
d['expected_interface_crcs'][source['unit']]=source['self_crc']
d['active_preservation']=q['active_preservation']
d['parent_identity']=q['parent_identity']
d['forbidden_required_initialized_globals']=q['forbidden_required_initialized_globals']
d['expected_interface_crcs']['Source_actual_promise_protocol']=q['accepted_protocol_self_crc']
for path,h in q['additional_pins'].items():
 if path in d['pinned_files']:assert d['pinned_files'][path]==h,('pin override forbidden',path)
 d['pinned_files'][path]=h
for item in items:assert d['pinned_files'][item['source']]==item['source_sha256']
assert d['limits']==dict(seconds_per_command=30,group_rss_kib=524288,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=2621440)
for p,h in d['pinned_files'].items():assert sha(p)==h,('changed input',p)

# Explicit revised preservation gate: original61 is historical, not a current liveness claim.
# This read-only checker authenticates exact15 native identities and preserves48 terminal records.
preservation=d['active_preservation']
preservation_dir=Path(tempfile.mkdtemp(prefix=preservation['observation_prefix']))
preservation_output=preservation_dir/'readback.json'
preservation_run=subprocess.run([sys.executable,preservation['reviewer'],'--output',str(preservation_output)],
    stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=240)
(preservation_dir/'stdoutstderr.log').write_text(preservation_run.stdout)
print('PRESERVATION READBACK '+json.dumps(dict(exit_code=preservation_run.returncode,
    report=str(preservation_output),log=str(preservation_dir/'stdoutstderr.log'))),flush=True)
assert preservation_run.returncode==0,preservation_run.stdout
assert sha(preservation_output)==preservation['expected_report_sha256']
preservation_readback=json.loads(preservation_output.read_text())
assert preservation_readback['native_count']==15 and preservation_readback['linux_terminal_count']==48
assert preservation_readback['linux_live_count_claimed']==0
assert any(x['identity']==d['parent_identity'] and x['baseline_units']==preservation['selected_baseline_units']
           for x in preservation_readback['native_parents'])

def host():
    v=subprocess.check_output(['/usr/bin/vm_stat'],text=True,timeout=10)
    page=int(re.search(r'page size of (\d+) bytes',v).group(1))
    count=int(re.search(r'^Pages free:\s+(\d+)\.',v,re.M).group(1))
    pressure=subprocess.check_output(['/usr/bin/memory_pressure','-Q'],text=True,timeout=10)
    return dict(free_kib=count*page//1024,
        free_percent=int(re.search(r'free percentage: (\d+)%',pressure).group(1)))

def group(pgid):
    raw=subprocess.check_output(['/bin/ps','-axo','pid=,ppid=,pgid=,rss=,comm='],
                                 text=True,timeout=10)
    return [dict(pid=int(s[0]),ppid=int(s[1]),pgid=int(s[2]),rss_kib=int(s[3]),command=s[4])
            for line in raw.splitlines() if len(s:=line.split(None,4))==5 and int(s[2])==pgid]

def preflight(minimum_free_kib=2621440):
    assert minimum_free_kib==2621440
    h=host();assert h['free_kib']>=minimum_free_kib and h['free_percent']>=20,h
    assert group(os.getpgrp()),'monitor visibility absent'
    return h

initial=preflight()
if not a.build_reviewed:
    print(json.dumps(dict(status='verified_no_compile_link_or_proof',host=initial,
                          proposal_sha256=a.proposal_sha256)))
    raise SystemExit(0)
B=Path(d['build_directory']);assert not B.exists();B.mkdir()
for item in d['new_sources']:
    target=B/item['compiled_name'];target.write_bytes(Path(item['source']).read_bytes());assert sha(target)==item['source_sha256']
env=dict(os.environ)
for k in ['CAML_LD_LIBRARY_PATH','OCAMLLIB','CAMLLIB','OCAMLPATH','OCAMLRUNPARAM',
          'LD_LIBRARY_PATH','DYLD_LIBRARY_PATH','DYLD_INSERT_LIBRARIES','CPATH',
          'C_INCLUDE_PATH','CPLUS_INCLUDE_PATH','LIBRARY_PATH','SDKROOT',
          'CFLAGS','CPPFLAGS','LDFLAGS','MACOSX_DEPLOYMENT_TARGET','DEVELOPER_DIR',
          'COMPILER_PATH','GCC_EXEC_PREFIX','CCC_OVERRIDE_OPTIONS','CLANG_CONFIG_FILE_SYSTEM_DIR',
          'CLANG_CONFIG_FILE_USER_DIR','OCAMLPARAM','OCAML_TOPLEVEL_PATH',
          'OCAML_COLOR','OCAML_ERROR_STYLE','OCAML_FLEXLINK','CAML_DEBUG_FILE',
          'DYLD_FALLBACK_LIBRARY_PATH','DYLD_FRAMEWORK_PATH','DYLD_FALLBACK_FRAMEWORK_PATH']:
    env.pop(k,None)
env.update(d['compile_environment'])

def interrupt(signum,frame):raise RuntimeError('interrupted '+str(signum))
def expired(signum,frame):raise TimeoutError('strict reviewed native command deadline')
signal.signal(signal.SIGTERM,interrupt);signal.signal(signal.SIGALRM,expired)

def run(label,cmd,seconds,cap=524288,prelaunch=2621440):
    assert (seconds,cap,prelaunch)==(30,524288,2621440)
    fresh=preflight(prelaunch);p=None;err=None;stop=None;peak=0;floor=fresh['free_kib'];pct=fresh['free_percent']
    start=time.monotonic();log=B/(label+'.log');identity=None;cleanup=[]
    signal.setitimer(signal.ITIMER_REAL,seconds)
    try:
        with log.open('x') as out:
            p=subprocess.Popen(cmd,cwd=B,env=env,stdout=out,stderr=subprocess.STDOUT,
                               start_new_session=True)
            while p.poll() is None:
                rows=group(p.pid)
                if not rows:
                    if p.poll() is not None:break
                    raise RuntimeError('active compiler/linker absent from host monitor')
                if identity is None:identity=rows
                h=host();rss=sum(x['rss_kib'] for x in rows)
                peak=max(peak,rss);floor=min(floor,h['free_kib']);pct=min(pct,h['free_percent'])
                if rss>cap or h['free_kib']<2097152 or h['free_percent']<20:
                    stop=dict(group_rss_kib=rss,host=h);break
                time.sleep(.1)
    except BaseException:err=traceback.format_exc()
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
        if p is not None:
            # The process group can outlive its leader. Never gate cleanup on poll().
            try:
                rows=group(p.pid)
                if rows or p.poll() is None:
                    cleanup.append(dict(signal='SIGTERM',rows=rows))
                    try:os.killpg(p.pid,signal.SIGTERM)
                    except ProcessLookupError:pass
                    deadline=time.monotonic()+5
                    while time.monotonic()<deadline:
                        p.poll()
                        if not group(p.pid):break
                        time.sleep(.1)
                    rows=group(p.pid)
                    if rows or p.poll() is None:
                        cleanup.append(dict(signal='SIGKILL',rows=rows))
                        try:os.killpg(p.pid,signal.SIGKILL)
                        except ProcessLookupError:pass
                p.wait(timeout=5)
                deadline=time.monotonic()+5
                while group(p.pid) and time.monotonic()<deadline:time.sleep(.1)
            except BaseException:
                # Even monitor failure must attempt cleanup/reap of the exact new group.
                err=(err or '')+'\nCLEANUP FAILURE\n'+traceback.format_exc()
                try:os.killpg(p.pid,signal.SIGKILL)
                except ProcessLookupError:pass
                try:p.wait(timeout=5)
                except BaseException:err+='\nREAP FAILURE\n'+traceback.format_exc()
    remaining=group(p.pid) if p else []
    r=dict(command=cmd,pid=p.pid if p else None,identity=identity,
        group_rss_cap_kib=cap,prelaunch_free_floor_kib=prelaunch,deadline_seconds=seconds,
        exit_code=p.returncode if p else None,remaining_group=remaining,cleanup=cleanup,
        seconds=round(time.monotonic()-start,3),peak_group_rss_kib=peak,
        minimum_free_kib=floor,minimum_free_percent=pct,guard_stop=stop,
        exception=err,log=str(log),log_sha256=sha(log))
    r['passed']=p is not None and p.returncode==0 and not remaining and not cleanup and err is None and stop is None
    print('ACTUAL '+label.upper()+' EXIT '+json.dumps({k:r[k] for k in
        ['passed','exit_code','seconds','peak_group_rss_kib','minimum_free_kib']}),flush=True)
    return r

pat=re.compile(r'^\s+([0-9a-f]{32})\s+(\S+)\s*$',re.M)
def info(path):
    text=subprocess.check_output([d['ocamlobjinfo'],str(path)],env=env,text=True,timeout=15)
    out=B/(Path(path).name+'.objinfo.txt')
    with out.open('x')as f:f.write(text)
    return text
import importlib.util
spec=importlib.util.spec_from_file_location('metadata_reader',d['object_reader'])
reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
def descriptor(path):
    raw=Path(path).read_bytes();offset=int.from_bytes(raw[12:16],'big')
    return reader.unit(reader.Decoder(raw[offset:]).decode())
report=dict(status='not_passed',proposal_sha256=a.proposal_sha256,
    kernel_or_session_not_executed=True,old_foundation_proofs_not_recompiled=True,
    linux_parents_untouched=True,commands=[],new_source_outputs=[],
    preservation_readback=str(preservation_output),preservation_readback_sha256=sha(preservation_output),
    native_live_retained=15,linux_terminal_historical=48,linux_liveness_or_restoration_claim=False)
try:
    expected=dict(d['expected_interface_crcs'])
    for item in d['new_sources']:
        result=run('compile_'+item['unit'].lower(),item['command'],30)
        report['commands'].append(result);assert result['passed']
        obj=B/(item['unit'].lower()+'.cmo');cmi=obj.with_suffix('.cmi')
        objtext=info(obj);cmitext=info(cmi)
        assert re.findall(r'^Unit name: (\S+)$',objtext,re.M)==[item['unit']]
        imports={n:h for h,n in pat.findall(objtext)}
        miimports={n:h for h,n in pat.findall(cmitext)}
        selfcrc=imports[item['unit']];assert miimports[item['unit']]==selfcrc
        for collection in [imports,miimports]:
            for n,h in collection.items():
                if n!=item['unit']:assert expected[n]==h,(item['unit'],n,h,expected.get(n))
        desc=descriptor(obj)
        assert desc['name']==item['unit']
        needed=set(desc['required_initializers']+desc['relocation_get_compunits'])
        assert not (set(d['forbidden_required_initialized_globals']) & (set(imports)|needed)), 'uninitialized controller global forbidden'
        assert needed<=set(item['available_globals']),(item['unit'],sorted(needed-set(item['available_globals'])))
        expected[item['unit']]=selfcrc
        report['new_source_outputs'].append(dict(unit=item['unit'],source=item['source'],
            source_sha256=item['source_sha256'],compiled_source=str(B/item['compiled_name']),
            cmo=str(obj),cmo_sha256=sha(obj),cmi=str(cmi),cmi_sha256=sha(cmi),self_crc=selfcrc,
            imports=imports,descriptor=desc))
    for p,h in d['pinned_files'].items():assert sha(p)==h,('changed input',p)
    for item in d['new_sources']:assert sha(B/item['compiled_name'])==item['source_sha256']
    report.update(status='native_promise_force_controls_built_not_executed',
        artifacts={str(p):sha(p)for p in B.rglob('*')if p.is_file()})
except BaseException:report['exception']=traceback.format_exc()
out=B/'build-checkpoint.json'
with out.open('x')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps(dict(status=report['status'],checkpoint=str(out),sha256=sha(out))),flush=True)
raise SystemExit(0 if report['status']=='native_promise_force_controls_built_not_executed' else 1)
