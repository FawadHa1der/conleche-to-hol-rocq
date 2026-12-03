"""Review-gated stage2 remaining cohort1 plus pre/post auditor compilation only. No HOL initializer, link, FIFO or session launch."""
from pathlib import Path
import argparse,datetime,hashlib,json,os,re,shlex,signal,subprocess,time,traceback,fcntl
R=Path(__file__).resolve().parents[3];L=R/'port/verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  fcntl.fcntl(f.fileno(),48,1)
  for b in iter(lambda:f.read(65536),b''):h.update(b)
 return h.hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--proposal-sha256',required=True)
ap.add_argument('--build-reviewed',action='store_true');a=ap.parse_args()
proposal=L/'hol-native-dynamic-restore-stage2-build-proposal-v7.json'
assert sha(proposal)==a.proposal_sha256
d=json.loads(proposal.read_text());assert sha(__file__)==d['builder_sha256']
# Frozen UNREADY interface proposal must fail before any process/memory query.
recovery=d['interface_recovery']
assert recovery['status']=='exact_original_interfaces_materialized_and_reviewed', 'UNREADY interface recovery'
for field in ['artifact_receipt','independent_review','root_review']:
    receipt_pin=recovery[field]
    assert isinstance(receipt_pin,dict) and set(receipt_pin)=={'path','sha256'}, ('missing interface recovery review',field)
    assert Path(receipt_pin['path']).is_absolute() and re.fullmatch(r'[0-9a-f]{64}',receipt_pin['sha256'])
    assert d['pinned_files'].get(receipt_pin['path'])==receipt_pin['sha256'], ('unpinned interface recovery review',field)
    assert sha(receipt_pin['path'])==receipt_pin['sha256'], ('changed interface recovery review',field)
assert recovery['actual_artifacts']==recovery['expected_original_artifacts'], 'unmaterialized interface artifacts'
assert len(recovery['actual_artifacts'])==193
for interface_path,interface_sha in recovery['actual_artifacts'].items():
    assert d['pinned_files'].get(interface_path)==interface_sha, ('unpinned recovered interface',interface_path)
    assert sha(interface_path)==interface_sha, ('changed recovered interface',interface_path)
# Later-cohort original signatures must be recovered and surveyed before any process query.
cohort_recovery=d['cohort_signature_recovery']
assert cohort_recovery['status']=='exact_original_cohort_signatures_materialized_and_reviewed', 'UNREADY cohort signature recovery'
for field in ['artifact_receipt','independent_review','root_review','signature_survey']:
    receipt_pin=cohort_recovery[field]
    assert isinstance(receipt_pin,dict) and set(receipt_pin)=={'path','sha256'}, ('missing cohort signature review',field)
    assert Path(receipt_pin['path']).is_absolute() and re.fullmatch(r'[0-9a-f]{64}',receipt_pin['sha256'])
    assert d['pinned_files'].get(receipt_pin['path'])==receipt_pin['sha256'], ('unpinned cohort signature review',field)
    assert sha(receipt_pin['path'])==receipt_pin['sha256'], ('changed cohort signature review',field)
assert cohort_recovery['actual_artifacts']==cohort_recovery['expected_original_artifacts'], 'unmaterialized cohort signatures'
assert len(cohort_recovery['actual_artifacts'])==27
for interface_path,interface_sha in cohort_recovery['actual_artifacts'].items():
    assert d['pinned_files'].get(interface_path)==interface_sha, ('unpinned cohort signature',interface_path)
    assert sha(interface_path)==interface_sha, ('changed cohort signature',interface_path)
survey=json.loads(Path(cohort_recovery['signature_survey']['path']).read_text())
assert survey['status']=='complete_original_signature_survey_all_cohort_inputs_covered'
assert survey['unresolved_imports']==[]
assert survey['original_units']==cohort_recovery['original_units'] and len(survey['original_units'])==27
assert survey['selected_seed_crcs']==d['seeded_cohort_interface_crcs']
assert survey['selected_initial_units']==[x['unit'] for x in d['selected_interfaces']]
assert set(d['seeded_cohort_interface_crcs']) <= set(x['unit'] for x in d['new_sources'])
assert len({x['unit'] for x in d['selected_interfaces']})==len(d['selected_interfaces'])
for interface in d['selected_interfaces']:
    if interface['unit'] in d['seeded_cohort_interface_crcs']:
        assert interface['expected_crc']==d['seeded_cohort_interface_crcs'][interface['unit']]
        assert cohort_recovery['actual_artifacts'].get(interface['source'])==interface['sha256']
assert set(d['seeded_cohort_interface_crcs']) <= set(x['unit'] for x in d['selected_interfaces'])
# Original signature closure additions remain signature-only and independently pinned.
closure=d['signature_closure_recovery']
assert closure['status']=='exact_original_signature_closure_materialized_and_reviewed', 'UNREADY full signature closure recovery'
for field in ['artifact_receipt','independent_review','root_review']:
    receipt_pin=closure[field]
    assert isinstance(receipt_pin,dict) and set(receipt_pin)=={'path','sha256'}, ('missing signature closure review',field)
    assert Path(receipt_pin['path']).is_absolute() and re.fullmatch(r'[0-9a-f]{64}',receipt_pin['sha256'])
    assert d['pinned_files'].get(receipt_pin['path'])==receipt_pin['sha256'], ('unpinned signature closure review',field)
    assert sha(receipt_pin['path'])==receipt_pin['sha256'], ('changed signature closure review',field)
assert closure['actual_artifacts']==closure['expected_original_artifacts']
assert len(closure['actual_artifacts'])==32
for interface_path,interface_sha in closure['actual_artifacts'].items():
    assert d['pinned_files'].get(interface_path)==interface_sha
    assert sha(interface_path)==interface_sha
assert len(d['declared_interfaces'])==27
assert set(d['declared_interfaces'])==set(d['seeded_cohort_interface_crcs'])
for unit,declared in d['declared_interfaces'].items():
    assert declared['unit']==unit
    assert cohort_recovery['actual_artifacts'].get(declared['source'])==declared['sha256']
    assert declared['expected_crc']==d['seeded_cohort_interface_crcs'][unit]
    assert declared['output']==str(Path(d['build_directory'])/(unit.lower()+'.cmi'))
assert all(Path(path).is_absolute() for path in d['pinned_files']), 'nonabsolute pinned path'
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

if not a.build_reviewed:
    print(json.dumps(dict(status='verified_pins_no_process_or_compile_or_proof',
                          proposal_sha256=a.proposal_sha256)))
    raise SystemExit(0)
initial=preflight()
B=Path(d['build_directory']);assert not B.exists();B.mkdir()
I=B/'interfaces';I.mkdir()
for item in d['selected_interfaces']:
    target=I/item['basename']
    with Path(item['source']).open('rb') as inp, target.open('xb') as out:
        fcntl.fcntl(inp.fileno(),48,1)
        for chunk in iter(lambda:inp.read(65536),b''):out.write(chunk)
    assert sha(target)==item['sha256']
assert sorted(p.name for p in I.iterdir())==sorted(x['basename'] for x in d['selected_interfaces'])
for item in d['new_sources']:
    target=B/item['compiled_name'];target.write_bytes(Path(item['source']).read_bytes());assert sha(target)==item['source_sha256']
# Preserve each exact declared interface at its output path; compilation must not replace it.
for unit,declared in d['declared_interfaces'].items():
    target=Path(declared['output'])
    assert target.parent==B and not target.exists()
    with Path(declared['source']).open('rb') as inp, target.open('xb') as out:
        fcntl.fcntl(inp.fileno(),48,1)
        for chunk in iter(lambda:inp.read(65536),b''):out.write(chunk)
        out.flush();os.fsync(out.fileno())
    assert sha(target)==declared['sha256']
    target.chmod(0o444)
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
metadata_cache={}
def info(path):
    key=str(path)
    if key not in metadata_cache:
        label='objinfo_'+str(len(metadata_cache))+'_'+Path(path).name.replace('.','_')
        result=run(label,[d['ocamlobjinfo'],key],30)
        report['commands'].append(result);assert result['passed']
        metadata_cache[key]=Path(result['log']).read_text()
    return metadata_cache[key]
import types
reader=types.ModuleType('pinned_metadata_reader')
exec(compile(Path(d['object_reader']).read_text(),d['object_reader'],'exec'),reader.__dict__)
def descriptor(path):
    with Path(path).open('rb') as f:
        fcntl.fcntl(f.fileno(),48,1)
        assert f.read(12)==b'Caml1999O036'
        offset=int.from_bytes(f.read(4),'big');assert 16<=offset<path.stat().st_size
        f.seek(offset);header=f.read(20)
        assert int.from_bytes(header[:4],'big')==0x8495a6be, 'unsupported CMO descriptor encoding'
        size=int.from_bytes(header[4:8],'big');assert size<=16777216
        body=f.read(size);assert len(body)==size
    return reader.unit(reader.Decoder(header+body).decode())
report=dict(status='not_passed',proposal_sha256=a.proposal_sha256,
    kernel_or_session_not_executed=True,old_foundation_proofs_not_recompiled=True,
    linux_parents_untouched=True,commands=[],new_source_outputs=[],selected_interface_metadata={})
try:
    expected=dict(d['expected_interface_crcs'])
    selected={x['unit']:I/x['basename'] for x in d['selected_interfaces']}
    def validate_import(n,h):
        assert n in selected, ('no pinned selected CMI',n)
        cmitext=info(selected[n])
        selected_crcs=interface_imports(cmitext,'cmi',allow_absent_crc=True)
        report['selected_interface_metadata'][n]=dict(path=str(selected[n]),sha256=sha(selected[n]),imports=selected_crcs,absent_alias_crcs=[unit for unit,crc in selected_crcs.items() if crc is None])
        assert selected_crcs.get(n)==h,('actual selected CMI CRC mismatch',n,h,selected_crcs.get(n))
        assert expected.get(n)==h,('accepted ABI CRC mismatch',n,h,expected.get(n))
    for item in d['new_sources']:
        declared=d['declared_interfaces'].get(item['unit'])
        if declared is not None:
            assert sha(declared['output'])==declared['sha256']
            assert item['command'].count('-cmi-file')==1
            assert item['command'][item['command'].index('-cmi-file')+1]==declared['output']
        else:
            assert '-cmi-file' not in item['command']
        result=run('compile_'+item['unit'].lower(),item['command'],30)
        report['commands'].append(result);assert result['passed']
        obj=B/(item['unit'].lower()+'.cmo');cmi=obj.with_suffix('.cmi')
        if declared is not None:
            assert str(cmi)==declared['output'] and sha(cmi)==declared['sha256'], ('declared interface bytes changed',item['unit'])
        objtext=info(obj);cmitext=info(cmi)
        assert re.findall(r'^Unit name: (\S+)$',objtext,re.M)==[item['unit']]
        imports=interface_imports(objtext,'cmo')
        miimports=interface_imports(cmitext,'cmi')
        selfcrc=imports[item['unit']];assert miimports[item['unit']]==selfcrc
        if item['unit'] in d['seeded_cohort_interface_crcs']:
            assert selfcrc==d['seeded_cohort_interface_crcs'][item['unit']], ('fresh cohort self CRC differs from original signature seed',item['unit'],selfcrc,d['seeded_cohort_interface_crcs'][item['unit']])
        for collection in [imports,miimports]:
            for n,h in collection.items():
                if n!=item['unit']:validate_import(n,h)
        desc=descriptor(obj)
        assert desc['name']==item['unit']
        assert desc['provided_compunits']==[item['unit']], ('wrong provided global',desc)
        needed=set(desc['required_initializers']+desc['relocation_get_compunits'])
        assert not (set(d['forbidden_required_initialized_globals']) & (set(imports)|needed)), 'uninitialized controller global forbidden'
        assert needed<=set(item['available_globals']),(item['unit'],sorted(needed-set(item['available_globals'])))
        expected[item['unit']]=selfcrc
        selected[item['unit']]=cmi
        report['new_source_outputs'].append(dict(unit=item['unit'],source=item['source'],
            source_sha256=item['source_sha256'],compiled_source=str(B/item['compiled_name']),
            cmo=str(obj),cmo_sha256=sha(obj),cmi=str(cmi),cmi_sha256=sha(cmi),self_crc=selfcrc,
            imports=imports,interface_imports=miimports,descriptor=desc,
            cmi_origin=('preserved_original_checked_by_implementation_inclusion' if declared is not None else 'fresh_inferred'),
            declared_interface=declared,fresh_implementation_CMO=True))
    # Recheck earlier outputs after all later interfaces have replaced their seeds.
    assert len(report['new_source_outputs'])==len(d['new_sources'])==33
    final_import_rows=0
    for output in report['new_source_outputs']:
        for collection in [output['imports'],output['interface_imports']]:
            for name,crc in collection.items():
                validate_import(name,crc)
                final_import_rows+=1
    report['final_import_compatibility']=dict(passed=True,source_units=33,
        import_rows=final_import_rows,all_fresh_cmo_and_cmi_imports_match_final_selected_interfaces=True,
        seeded_cohort_self_crcs={name:expected[name] for name in d['seeded_cohort_interface_crcs']})
    for p,h in d['pinned_files'].items():assert sha(p)==h,('changed input',p)
    for item in d['new_sources']:assert sha(B/item['compiled_name'])==item['source_sha256']
    for item in d['selected_interfaces']:assert sha(I/item['basename'])==item['sha256']
    for declared in d['declared_interfaces'].values():assert sha(declared['output'])==declared['sha256']
    report['preserved_original_interfaces_checked_by_implementation_inclusion']=27
    report.update(status='native_dynamic_restore_stage2_compiled_not_proof_audited',
        artifacts={str(p):sha(p)for p in B.rglob('*')if p.is_file()})
except BaseException:report['exception']=traceback.format_exc()
out=B/'build-checkpoint.json'
with out.open('x')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps(dict(status=report['status'],checkpoint=str(out),sha256=sha(out))),flush=True)
raise SystemExit(0 if report['status']=='native_dynamic_restore_stage2_compiled_not_proof_audited' else 1)
