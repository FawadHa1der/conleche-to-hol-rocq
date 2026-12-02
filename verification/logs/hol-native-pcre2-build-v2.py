"""Review-gated PCRE2 C-stub build ONLY; never executes Camlp5 or HOL."""
from pathlib import Path
import argparse,datetime,hashlib,json,os,re,shlex,signal,subprocess,time,traceback
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--proposal-sha256',required=True)
ap.add_argument('--build-reviewed',action='store_true');a=ap.parse_args()
proposal=L/'hol-native-pcre2-build-proposal-v2.json'
assert sha(proposal)==a.proposal_sha256
d=json.loads(proposal.read_text());assert sha(__file__)==d['builder_sha256']
assert d['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,
    host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=3145728)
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

def preflight():
    h=host();assert h['free_kib']>=3145728 and h['free_percent']>=20,h
    assert group(os.getpgrp()),'monitor visibility absent'
    return h

initial=preflight()
if not a.build_reviewed:
    print(json.dumps(dict(status='verified_no_compile_link_or_proof',host=initial,
                          proposal_sha256=a.proposal_sha256)))
    raise SystemExit(0)
B=Path(d['build_directory']);assert not B.exists();B.mkdir()
src=B/'pcre2_stubs.c';src.write_bytes(Path(d['source']).read_bytes())
assert sha(src)==d['source_sha256']
env=dict(os.environ)
for k in ['CAML_LD_LIBRARY_PATH','OCAMLLIB','CAMLLIB','OCAMLPATH','OCAMLRUNPARAM',
          'LD_LIBRARY_PATH','DYLD_LIBRARY_PATH','DYLD_INSERT_LIBRARIES','CPATH',
          'C_INCLUDE_PATH','CPLUS_INCLUDE_PATH','LIBRARY_PATH','SDKROOT',
          'CFLAGS','CPPFLAGS','LDFLAGS','MACOSX_DEPLOYMENT_TARGET','DEVELOPER_DIR',
          'COMPILER_PATH','GCC_EXEC_PREFIX','CCC_OVERRIDE_OPTIONS','CLANG_CONFIG_FILE_SYSTEM_DIR',
          'CLANG_CONFIG_FILE_USER_DIR']:
    env.pop(k,None)
env.update(d['compile_environment'])

def interrupt(signum,frame):raise RuntimeError('interrupted '+str(signum))
def expired(signum,frame):raise TimeoutError('strict30second native control compile/link limit')
signal.signal(signal.SIGTERM,interrupt);signal.signal(signal.SIGALRM,expired)

def run(label,cmd):
    fresh=preflight();p=None;err=None;stop=None;peak=0;floor=fresh['free_kib'];pct=fresh['free_percent']
    start=time.monotonic();log=B/(label+'.log');identity=None;cleanup=[]
    signal.setitimer(signal.ITIMER_REAL,30)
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
                if rss>1048576 or h['free_kib']<2097152 or h['free_percent']<20:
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
        exit_code=p.returncode if p else None,remaining_group=remaining,cleanup=cleanup,
        seconds=round(time.monotonic()-start,3),peak_group_rss_kib=peak,
        minimum_free_kib=floor,minimum_free_percent=pct,guard_stop=stop,
        exception=err,log=str(log),log_sha256=sha(log))
    r['passed']=p is not None and p.returncode==0 and not remaining and not cleanup and err is None and stop is None
    print('ACTUAL '+label.upper()+' EXIT '+json.dumps({k:r[k] for k in
        ['passed','exit_code','seconds','peak_group_rss_kib','minimum_free_kib']}),flush=True)
    return r

def dependencies(path):
    raw=Path(path).read_text().replace('\\\n',' ')
    target,body=raw.split(':',1)
    assert target.strip()=='pcre2_stub',target
    paths=sorted(set(shlex.split(body)))
    assert paths and str(src) in paths
    allowed=[Path(x).resolve() for x in d['allowed_header_roots']]
    result={}
    for name in paths:
        p=Path(name);assert p.is_absolute() and p.is_file(),name
        resolved=p.resolve()
        assert any(resolved.is_relative_to(root) for root in allowed),('unexpected dependency',name)
        result[name]=dict(resolved=str(resolved),sha256=sha(p),bytes=p.stat().st_size)
    assert any(x.startswith(d['compiler_resource_directory']+'/') for x in result),'missing resource headers'
    assert any(x.startswith(d['compile_environment']['SDKROOT']+'/') for x in result),'missing SDK headers'
    return result

def recheck_closure(closure):
    for name,item in closure.items():
        p=Path(name)
        assert str(p.resolve())==item['resolved'] and sha(p)==item['sha256'],('changed dependency',name)
    for p,h in d['pinned_files'].items():assert sha(p)==h,('input changed',p)

report=dict(status='not_passed',proposal_sha256=a.proposal_sha256,
    preprocessor_and_hol_not_executed=True,linux_parents_untouched=True)
try:
    r=run('discover_dependencies_before',d['dependency_command_before'])
    report['dependency_result_before']=r;assert r['passed']
    closure=dependencies(B/'headers-before.d')
    frozen=B/'header-closure-before.json'
    with frozen.open('x') as f:json.dump(closure,f,indent=2);f.write('\n')
    report['frozen_header_closure']=dict(path=str(frozen),sha256=sha(frozen),count=len(closure))
    recheck_closure(closure)
    r=run('compile_pcre2_stub',d['command']);report['command_result']=r;assert r['passed']
    actual=dependencies(B/'headers-compile.d')
    assert actual==closure,'actual compiler dependency closure changed'
    recheck_closure(closure)
    r=run('discover_dependencies_after',d['dependency_command_after'])
    report['dependency_result_after']=r;assert r['passed']
    after=dependencies(B/'headers-after.d')
    assert after==closure,'postcompile dependency closure changed'
    recheck_closure(closure)
    report['compiler_identities']=d['compiler_identities']
    report['compiler_header_closure']=closure
    report['all_three_dependency_closures_equal']=True
    stub=B/'dllpcre2_stubs.so'
    symbols=subprocess.check_output(['/usr/bin/nm','-gU',str(stub)],text=True,timeout=10)
    exported=sorted({line.split()[-1].removeprefix('_') for line in symbols.splitlines() if line.split()})
    assert exported==d['expected_exports'],('unexpected stub export set',exported)
    raw=subprocess.check_output(['/usr/bin/nm','-u',str(stub)],text=True,timeout=10)
    undefined=sorted({line.split()[-1].removeprefix('_') for line in raw.splitlines() if line.split()})
    ocaml_symbols=subprocess.check_output(['/usr/bin/nm','-gU',d['native_ocamlrun']],text=True,timeout=10)
    ocaml_exported={line.split()[-1].removeprefix('_') for line in ocaml_symbols.splitlines() if line.split()}
    assert {n for n in undefined if n.startswith('caml_')}<=ocaml_exported
    pcre_symbols=subprocess.check_output(['/usr/bin/nm','-gU',d['native_pcre2_library']],text=True,timeout=10)
    pcre_exported={line.split()[-1].removeprefix('_') for line in pcre_symbols.splitlines() if line.split()}
    assert {n for n in undefined if n.startswith('pcre2_')}<=pcre_exported
    assert set(d['missing_preprocessor_primitives'])<=set(exported)
    deps=subprocess.check_output(['/usr/bin/otool','-L',str(stub)],text=True,timeout=10)
    assert d['native_pcre2_library'] in deps
    for p,h in d['pinned_files'].items():assert sha(p)==h,('input changed',p)
    report.update(status='native_pcre2_stub_built_not_loaded',exports=exported,
        undefined_symbols=undefined,native_dependencies=deps,stub_sha256=sha(stub),
        artifacts={str(p):sha(p) for p in B.iterdir() if p.is_file()})
except BaseException:report['exception']=traceback.format_exc()
out=B/'build-checkpoint.json';out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(dict(status=report['status'],checkpoint=str(out),sha256=sha(out))))
raise SystemExit(0 if report['status']=='native_pcre2_stub_built_not_loaded' else 1)
