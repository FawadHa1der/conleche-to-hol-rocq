"""Guarded metadata-only survey of27 recovered original cohort CMIs. No compiler, linker, HOL load, FIFO or initializer execution."""
from pathlib import Path
import argparse,datetime,hashlib,json,os,re,signal,subprocess,time,traceback,fcntl
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  fcntl.fcntl(f.fileno(),48,1)
  for b in iter(lambda:f.read(65536),b''):h.update(b)
 return h.hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--proposal-sha256',required=True)
ap.add_argument('--survey-reviewed',action='store_true');a=ap.parse_args()
proposal=L/'hol-native-dynamic-restore-stage2-cohort-signature-survey-proposal-v5.json'
assert sha(proposal)==a.proposal_sha256
d=json.loads(proposal.read_text());assert sha(__file__)==d['helper_sha256']
assert d['limits']==dict(seconds_per_command=30,group_rss_kib=1048576,host_free_kib=2097152,host_free_percent=20,prelaunch_free_kib=3145728)
assert len(d['original_signatures'])==27
for path,expected in d['pinned_files'].items():
    assert Path(path).is_absolute(), ('nonabsolute metadata input',path)
    assert sha(path)==expected, ('changed metadata input',path)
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

if not a.survey_reviewed:
    print(json.dumps(dict(status='verified_survey_pins_no_process_or_objinfo',proposal_sha256=a.proposal_sha256)))
    raise SystemExit(0)
initial=preflight()
B=Path(d['output_directory']);assert not B.exists();B.mkdir()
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

def interface_imports(text,kind,allow_absent_crc=False):
    """Account for every import row; only a CMO's real next heading ends it."""
    assert kind in ('cmi','cmo')
    lines=text.splitlines()
    headers=[i for i,line in enumerate(lines) if line=='Interfaces imported:']
    assert len(headers)==1, ('missing or duplicate interface-import section',headers)
    imports={}
    ended=False
    for line in lines[headers[0]+1:]:
        if not line.strip():
            continue
        if kind=='cmo' and line=='Required globals:':
            ended=True
            break
        match=re.fullmatch(r'\s+([0-9a-f]{32}|-{32})\s+(\S+)\s*',line)
        assert match is not None, ('malformed interface-import row or terminator',line)
        crc,unit=match.groups()
        assert unit not in imports, ('duplicate imported interface',unit)
        if crc=='-'*32:
            assert allow_absent_crc, ('missing fresh interface CRC',unit)
            imports[unit]=None
        else:
            imports[unit]=crc
    assert kind=='cmi' or ended, 'missing CMO Required globals heading'
    assert imports, 'empty interface-import section'
    return imports

report=dict(status='not_completed',proposal_sha256=a.proposal_sha256,commands=[],original_units=[],
    original_signatures=[],selected_initial_units=d['selected_initial_units'],
    selected_seed_crcs=d['selected_seed_crcs'],unresolved_imports=[],absent_original_alias_crcs=[],
    compiler_or_HOL_or_initializer_executed=False,full_port_complete=False)
try:
    all_units=d['ordered_compile_units'];selected=set(d['selected_initial_units'])
    for original in d['original_signatures']:
        unit=original['unit'];path=Path(original['path'])
        assert sha(path)==original['sha256']
        result=run('objinfo_'+unit.lower(),[d['ocamlobjinfo'],str(path)],30)
        report['commands'].append(result);assert result['passed']
        text=Path(result['log']).read_text()
        assert re.findall(r'^Unit name: (\S+)$',text,re.M)==[unit]
        imports=interface_imports(text,'cmi',allow_absent_crc=True)
        assert imports.get(unit)==original['historical_expected_self_crc']==d['expected_interface_crcs'][unit]
        position=all_units.index(unit);available=selected|set(all_units[:position+1])
        unresolved=[];absent=[]
        for name,crc in imports.items():
            if crc is None:
                absent.append(name)
                report['absent_original_alias_crcs'].append(dict(importer=unit,unit=name))
                continue
            assert d['expected_interface_crcs'].get(name)==crc, ('original signature import CRC differs from pinned expected map',unit,name,crc,d['expected_interface_crcs'].get(name))
            if name not in available:
                kind='later_cohort_signature_seed' if name in all_units else 'external_original_signature'
                unresolved.append(dict(importer=unit,unit=name,crc=crc,kind=kind))
        report['unresolved_imports'].extend(unresolved)
        report['original_units'].append(unit)
        report['original_signatures'].append(dict(unit=unit,path=str(path),sha256=sha(path),
            imports=imports,compile_position=position,absent_alias_crcs=absent,
            unresolved_signature_inputs=unresolved,log=result['log'],log_sha256=result['log_sha256']))
    assert report['original_units']==[x['unit'] for x in d['original_signatures']]
    for path,expected in d['pinned_files'].items():assert sha(path)==expected
    report.update(status=('complete_original_signature_survey_all_cohort_inputs_covered'
        if not report['unresolved_imports'] else 'original_signature_survey_complete_additional_inputs_required'),
        metadata_survey_completed=True,all27_original_self_and_numeric_import_crcs_match_pinned_expected_map=True,
        fresh_import_ABI_unchanged_claim=False,original_absent_alias_policy='Recorded as original signature aliases only; no absent fresh CMO/CMI import is accepted by the unchanged build parser.',
        full_fresh33_final_compatibility_check_still_required=True)
except BaseException:report['exception']=traceback.format_exc()
report['artifacts']={str(p):sha(p) for p in B.glob('*') if p.is_file()}
out=B/'signature-survey-checkpoint.json'
with out.open('x') as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps(dict(status=report['status'],checkpoint=str(out),sha256=sha(out),unresolved_imports=len(report['unresolved_imports']))),flush=True)
raise SystemExit(0 if report.get('metadata_survey_completed') else 1)
