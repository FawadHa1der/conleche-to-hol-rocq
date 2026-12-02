"""Review-gated fresh trusted-core implementation compilation against explicit original interfaces; no new-kernel execution."""
from pathlib import Path
import argparse,datetime,hashlib,json,os,re,shlex,signal,subprocess,time,traceback
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--proposal-sha256',required=True)
ap.add_argument('--build-reviewed',action='store_true');a=ap.parse_args()
proposal=L/'hol-native-core-interface-nodebug-proposal-v1.json'
assert sha(proposal)==a.proposal_sha256
d=json.loads(proposal.read_text());assert sha(__file__)==d['builder_sha256']
assert d['limits']==dict(ordinary_compile_seconds=30,core_compile_seconds=90,link_seconds=30,group_rss_kib=1048576,
    host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=3145728,
    hol_fast_group_rss_kib=2097152,hol_fast_prelaunch_free_kib=5242880)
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
    assert minimum_free_kib in (3145728,5242880)
    h=host();assert h['free_kib']>=minimum_free_kib and h['free_percent']>=20,h
    assert group(os.getpgrp()),'monitor visibility absent'
    return h

initial=preflight()
if not a.build_reviewed:
    print(json.dumps(dict(status='verified_no_compile_link_or_proof',host=initial,
                          proposal_sha256=a.proposal_sha256)))
    raise SystemExit(0)
B=Path(d['build_directory']);assert not B.exists();B.mkdir()
for item in d['source_compiles']:
    src=Path(item['build_source'])
    assert src.parent==B and not src.exists()
    src.write_bytes(Path(item['source']).read_bytes())
    assert sha(src)==item['source_sha256']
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
    assert (seconds,cap,prelaunch) in [(30,1048576,3145728),(90,2097152,5242880)]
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

def objinfo(path):
    raw=subprocess.check_output([d['ocamlobjinfo'],str(path)],env=env,text=True,timeout=15)
    out=B/(Path(path).name+'.objinfo.txt')
    with out.open('x') as f:f.write(raw)
    return raw

def pins():
    for p,h in d['pinned_files'].items():assert sha(p)==h,('changed input',p)

report=dict(status='not_passed',proposal_sha256=a.proposal_sha256,commands=[],source_outputs=[],
    new_kernel_not_executed=True,linux_parents_untouched=True,old_hol_core_cmos_reused=False,
    original_interfaces_explicitly_retained=True,no_interface_or_crc_patched=True)
try:
    crcs=dict(d['original_kernel_interface_crcs'])
    fresh=set(d['fresh_units'])
    available=set(d['original_prefix_units'])-fresh
    for item in d['source_compiles']:
        pins()
        c=run('compile_'+item['unit'].lower(),item['command'],item['timeout_seconds'],
              item['group_rss_cap_kib'],item['prelaunch_free_floor_kib'])
        report['commands'].append(c);assert c['passed']
        unit=item['unit'];obj=Path(item['output_cmo'])
        retained=item.get('retained_interface')
        if retained:
            cmi=Path(retained['path'])
            assert sha(cmi)==retained['sha256']
            assert not obj.with_suffix('.cmi').exists(),'unexpected regenerated old-unit interface'
        else:cmi=obj.with_suffix('.cmi')
        raw=objinfo(obj);mi=objinfo(cmi)
        names=re.findall(r'^Unit name: (\S+)$',raw,re.M)
        assert names==[unit],(unit,names)
        imports={n:h for h,n in pat.findall(raw)}
        selfcrc=imports.pop(unit)
        miimports={n:h for h,n in pat.findall(mi)}
        assert miimports[unit]==selfcrc
        if unit!='Native_core_audit':assert crcs[unit]==selfcrc,('fresh self CRC differs from original',unit,selfcrc,crcs[unit])
        for n,h in imports.items():assert n in crcs and crcs[n]==h,('CMO import CRC mismatch',unit,n,h,crcs.get(n))
        for n,h in miimports.items():
            if n!=unit:assert n in crcs and crcs[n]==h,('CMI import CRC mismatch',unit,n,h,crcs.get(n))
        required=raw.split('Required globals:',1)[1].split('Uses unsafe features:',1)[0].split()
        assert set(required)<=available,('unsatisfied fresh-unit globals',unit,sorted(set(required)-available))
        crcs[unit]=selfcrc;available.add(unit)
        report['source_outputs'].append(dict(unit=unit,source=item['source'],source_sha256=item['source_sha256'],
            compiled_source=item['build_source'],cmo=str(obj),cmo_sha256=sha(obj),cmi=str(cmi),
            cmi_sha256=sha(cmi),interface_retained=bool(retained),self_crc=selfcrc,imports=imports,required_globals=required))
        pins()
    c=run('link_new_kernel',d['link_command'],30)
    report['commands'].append(c);assert c['passed']
    info=objinfo(B/'kernel')
    units=set(re.findall(r"compilation unit `([^']+)'",info))
    assert units==set(d['expected_linked_units']),('unexpected linked units',sorted(units))
    linked_crcs={n:h for h,n in pat.findall(info)}
    for n in units:assert linked_crcs[n]==crcs[n],('linked interface mismatch',n)
    pins()
    report.update(status='fresh_core_implementations_checked_against_original_interfaces_and_linked_not_booted',
        defined_units=sorted(units),linked_interfaces=linked_crcs,
        artifacts={str(p):sha(p) for p in B.iterdir() if p.is_file()},new_kernel_sha256=sha(B/'kernel'))
except BaseException:report['exception']=traceback.format_exc()
out=B/'build-checkpoint.json'
with out.open('x') as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps(dict(status=report['status'],checkpoint=str(out),sha256=sha(out))),flush=True)
raise SystemExit(0 if report['status']=='fresh_core_implementations_checked_against_original_interfaces_and_linked_not_booted' else 1)
