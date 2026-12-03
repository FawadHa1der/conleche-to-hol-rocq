"""Review-gated one archived promise-protocol source compile only. No proof, link, FIFO request or session launch."""
from pathlib import Path
import argparse,datetime,hashlib,json,os,re,shlex,signal,subprocess,tempfile,time,traceback
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--proposal-sha256',required=True)
ap.add_argument('--build-reviewed',action='store_true');a=ap.parse_args()
proposal=L/'hol-native-promise-force-cache-build-proposal-v1.json'
assert sha(proposal)==a.proposal_sha256
q=json.loads(proposal.read_text());assert sha(__file__)==q['builder_sha256']
base=Path(q['base_proposal']['path']);assert base==L/'hol-native-promise-protocol-build-proposal-v4.json'
assert sha(base)==q['base_proposal']['sha256']=='22a02e254ace124de52c0b51c85f4a707e82504f43227991a12c1682ed6f907d'
d=json.loads(base.read_text());assert len(d['new_sources'])==1
assert d['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=6291456)
assert q['limits']==dict(d['limits'],prelaunch_free_kib=3145728)
d['limits']=dict(q['limits'])
assert sha(q['protocol_source_receipt']['path'])==q['protocol_source_receipt']['sha256']
provider=json.loads(Path(q['protocol_source_receipt']['path']).read_text())['new_source_outputs'][0]
assert provider['unit']=='Source_actual_promise_protocol'
for key in ['source','cmo','cmi']:assert sha(provider[key])==provider[key+'_sha256']
assert sha(q['protocol_proof_receipt']['path'])==q['protocol_proof_receipt']['sha256']
proof=json.loads(Path(q['protocol_proof_receipt']['path']).read_text())
assert proof['new_parent_retained']and proof['child_actual_exit_verified']and proof['closed_exports']==21 and proof['source_axioms']==3
assert sha(q['protocol_root_endpoint']['path'])==q['protocol_root_endpoint']['sha256']
endpoint=json.loads(Path(q['protocol_root_endpoint']['path']).read_text())
assert endpoint['checkpoint_sha256']==q['protocol_proof_receipt']['sha256']and endpoint['baseline_units']==433
assert sha(q['force_source_receipt']['path'])==q['force_source_receipt']['sha256']
forceprovider=json.loads(Path(q['force_source_receipt']['path']).read_text())['new_source_outputs'][0]
assert forceprovider['unit']=='Source_actual_promise_force'
for key in ['source','cmo','cmi']:assert sha(forceprovider[key])==forceprovider[key+'_sha256']
assert sha(q['force_proof_receipt']['path'])==q['force_proof_receipt']['sha256']
forceproof=json.loads(Path(q['force_proof_receipt']['path']).read_text())
assert forceproof['new_parent_retained']and forceproof['child_actual_exit_verified']and forceproof['closed_exports']==11 and forceproof['source_axioms']==3
assert sha(q['force_root_endpoint']['path'])==q['force_root_endpoint']['sha256']
forceendpoint=json.loads(Path(q['force_root_endpoint']['path']).read_text())
assert forceendpoint['checkpoint_sha256']==q['force_proof_receipt']['sha256']and forceendpoint['baseline_units']==437
assert q['selected_parent_identity']==forceproof['new_parent_identity']and q['selected_baseline_units']==forceproof['new_baseline_units']and len(q['selected_baseline_units'])==437
assert q['forbidden_required_initialized_globals']==d['forbidden_required_initialized_globals']+['Native_promise_protocol_server','Native_promise_force_server']
available=sorted(set(q['selected_baseline_units'])-set(q['forbidden_required_initialized_globals']))
item=dict(d['new_sources'][0]);old_directory=d['build_directory']
item.update(unit='Source_actual_promise_force_cache',source=q['source']['path'],source_sha256=q['source']['sha256'],compiled_name='source_actual_promise_force_cache.ml',available_globals=available)
command=[arg.replace(old_directory,q['build_directory']).replace('source_actual_promise_protocol.ml','source_actual_promise_force_cache.ml').replace('source_actual_promise_protocol.cmo','source_actual_promise_force_cache.cmo')for arg in item['command']]
item['command']=command[:1]+['-I',str(Path(forceprovider['cmi']).parent),'-I',str(Path(provider['cmi']).parent)]+command[1:]
assert item['command']==q['command']and q['available_globals']==available and len(available)==423
d['new_sources']=[item];d['build_directory']=q['build_directory'];d['parent_identity']=q['selected_parent_identity']
d['expected_interface_crcs'][provider['unit']]=provider['self_crc']
d['expected_interface_crcs'][forceprovider['unit']]=forceprovider['self_crc']
d['forbidden_required_initialized_globals']=q['forbidden_required_initialized_globals']
d['current_boundary_verifier']=q['current_boundary']['reviewer']['path'];d['current_boundary_verifier_sha256']=q['current_boundary']['reviewer']['sha256']
for path,h in q['additional_pins'].items():
 if path in d['pinned_files']:assert d['pinned_files'][path]==h,('pin override forbidden',path)
 d['pinned_files'][path]=h
assert d['pinned_files'][item['source']]==item['source_sha256']and d['pinned_files'][d['current_boundary_verifier']]==d['current_boundary_verifier_sha256']
assert d['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=3145728)
for p,h in d['pinned_files'].items():assert sha(p)==h,('changed input',p)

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

def preflight(minimum_free_kib=3145728):
    assert minimum_free_kib==3145728
    h=host();assert h['free_kib']>=minimum_free_kib and h['free_percent']>=20,h
    assert group(os.getpgrp()),'monitor visibility absent'
    return h

# Exact reviewed ten-failure/one-success protocol plus four-failure/one-success force suffix and16-native/48-terminal preservation, before admission.
boundary_dir=Path(tempfile.mkdtemp(prefix='conleche-promise-force-compile-boundary-'))
boundary_report=boundary_dir/'readback.json';boundary_log=boundary_dir/'stdoutstderr.log'
boundary_run=subprocess.run([d['python'],d['current_boundary_verifier'],'--output',str(boundary_report)],capture_output=True,text=True,timeout=60)
boundary_log.write_text(boundary_run.stdout+boundary_run.stderr)
assert boundary_run.returncode==0,(boundary_run.returncode,str(boundary_log))
assert sha(boundary_report)==q['current_boundary']['expected_report']['sha256']
boundary=json.loads(boundary_report.read_text());assert boundary['native_count']==16 and boundary['linux_terminal_count']==48
assert len(boundary['complete_failed_request_chain'])==10 and boundary['no_unreviewed_trailing_log']
assert any(x['identity']==d['parent_identity']and x['baseline_units']==437 for x in boundary['native_parents'])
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

def run(label,cmd,seconds,cap=1048576,prelaunch=3145728):
    assert (seconds,cap,prelaunch)==(30,1048576,3145728)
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
    native_live_retained=16,linux_terminal_historical=48,linux_liveness_or_restoration_claim=False,
    failed_boundary_readback=str(boundary_report),failed_boundary_readback_sha256=sha(boundary_report),commands=[],new_source_outputs=[])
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
    report.update(status='native_promise_force_cache_source_built_not_executed',
        artifacts={str(p):sha(p)for p in B.rglob('*')if p.is_file()})
except BaseException:report['exception']=traceback.format_exc()
out=B/'build-checkpoint.json'
with out.open('x')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps(dict(status=report['status'],checkpoint=str(out),sha256=sha(out))),flush=True)
raise SystemExit(0 if report['status']=='native_promise_force_cache_source_built_not_executed' else 1)
