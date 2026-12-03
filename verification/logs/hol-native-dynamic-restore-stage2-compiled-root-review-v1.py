from pathlib import Path
import datetime, fcntl, hashlib, importlib.util, json, re

W = Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight')
L = W/'port/verification/logs'
def sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        fcntl.fcntl(f.fileno(), 48, 1)
        for chunk in iter(lambda: f.read(65536), b''): h.update(chunk)
    return h.hexdigest()
def read(path): return json.loads(Path(path).read_text())
def pin(path): return dict(path=str(path), sha256=sha(path))
P=L/'hol-native-dynamic-restore-stage2-build-proposal-v8.json'
R=W/'.proof-native/hol-restoration-v1/dynamic-restore-stage2-build-v8/build-checkpoint.json'
A=L/'hol-native-dynamic-restore-stage2-build-attempt5/archive-manifest.json'
I=L/'hol-native-dynamic-restore-stage2-compiled-review-v1.json'
assert sha(P)=='d1fb1967e6d19749c74738793dea77b1c4ad35df0c1e6a64f0ec23ac04086497'
assert sha(R)=='b7bad042ea470d05acc07e3ee5fbba6b025f163604008568f049d95b06cd823f'
assert sha(A)=='36b31fba4d78621e36c0b3190acbadf1a50c70d5f2d04ffdbe71394d53845170'
assert sha(I)=='679e12b6ea4900ff833d0789f38bce4f94170ce0785ae389e6619e278f402e9b'
p,r,a,i=map(read,[P,R,A,I])
assert r['status']=='native_dynamic_restore_stage2_compiled_not_proof_audited'
assert r['proposal_sha256']==sha(P) and r['kernel_or_session_not_executed']
for path,h in p['pinned_files'].items(): assert Path(path).is_absolute() and sha(path)==h, path
for path,h in r['artifacts'].items(): assert sha(path)==h, path
for path,h in a['files'].items(): assert sha(W/'port'/path)==h, path
assert len(r['commands'])==683 and len(r['new_source_outputs'])==33
assert r['new_source_outputs']==i['compiled_target_outputs']
objlogs={}
compiles=[]
for c in r['commands']:
    assert c['passed'] and c['exit_code']==0
    assert not any(c[k] for k in ['remaining_group','cleanup','guard_stop','exception'])
    assert c['group_rss_cap_kib']==1048576 and c['prelaunch_free_floor_kib']==3145728 and c['deadline_seconds']==30
    assert c['peak_group_rss_kib']<=1048576 and c['minimum_free_kib']>=2097152 and c['minimum_free_percent']>=20 and c['seconds']<=30
    assert sha(c['log'])==c['log_sha256']
    if Path(c['command'][0]).name=='ocamlc': compiles.append(c['command'])
    else:
        assert c['command'][0]==p['ocamlobjinfo']
        key=c['command'][-1]
        assert key not in objlogs
        objlogs[key]=Path(c['log']).read_text()
assert compiles==[s['command'] for s in p['new_sources']]
assert len(objlogs)==650
def imports(text,kind):
    lines=text.splitlines(); assert lines.count('Interfaces imported:')==1
    rows=lines[lines.index('Interfaces imported:')+1:]
    if kind=='cmo':
        assert rows.count('Required globals:')==1
        rows=rows[:rows.index('Required globals:')]
    result={}
    for line in rows:
        if not line.strip(): continue
        m=re.fullmatch(r'\s+([0-9a-f]{32}|-{32})\s+(\S+)\s*',line); assert m,line
        h,n=m.groups(); assert n not in result
        result[n]=None if h=='-'*32 else h
    return result
spec=importlib.util.spec_from_file_location('cmo_reader',p['object_reader'])
reader=importlib.util.module_from_spec(spec);spec.loader.exec_module(reader)
def descriptor(path):
    with Path(path).open('rb') as f:
        fcntl.fcntl(f.fileno(),48,1)
        assert f.read(12)==b'Caml1999O036'
        off=int.from_bytes(f.read(4),'big');assert 16<=off<Path(path).stat().st_size
        f.seek(off); header=f.read(20); size=int.from_bytes(header[4:8],'big');assert size<=16777216
        body=f.read(size);assert len(body)==size
    raw=reader.Decoder(header+body).decode()
    im={}
    for pair in reader.ls(raw.fields[4]):
        name,crc=pair.fields;name=name.decode();assert name not in im
        im[name]=None if crc==0 else crc.fields[0].hex()
    return reader.unit(raw),im
final={n:imports(objlogs[m['path']],'cmi') for n,m in r['selected_interface_metadata'].items()}
assert len(final)==599
for n,m in r['selected_interface_metadata'].items():
    assert sha(m['path'])==m['sha256'] and final[n]==m['imports']
    assert [n for n,h in final[n].items() if h is None]==m['absent_alias_crcs']
rows=0
for s,o in zip(p['new_sources'],r['new_source_outputs']):
    assert s['unit']==o['unit']
    assert sha(s['source'])==sha(o['compiled_source'])==o['source_sha256']==s['source_sha256']
    assert sha(o['cmo'])==o['cmo_sha256'] and sha(o['cmi'])==o['cmi_sha256']
    desc,rawimports=descriptor(o['cmo'])
    assert desc==o['descriptor'] and rawimports==o['imports']
    assert set(desc['required_initializers'])<=set(s['available_globals'])
    assert set(desc['relocation_get_compunits'])<=set(s['available_globals'])
    assert not (set(desc['required_initializers'])|set(desc['relocation_get_compunits']))&set(p['forbidden_required_initialized_globals'])
    for kind,key in [('cmo','imports'),('cmi','interface_imports')]:
        tab=imports(objlogs[o[kind]],kind);assert tab==o[key] and all(tab.values())
        for n,h in tab.items(): assert final[n][n]==h;rows+=1
    assert o['imports'][o['unit']]==o['interface_imports'][o['unit']]==o['self_crc']
    if o['unit'] in p['declared_interfaces']:
        d=p['declared_interfaces'][o['unit']]
        assert o['cmi_sha256']==d['sha256'] and o['self_crc']==d['expected_crc']
        assert s['command'][s['command'].index('-cmi-file')+1]==o['cmi']
assert rows==30870 and r['final_import_compatibility']['passed']
assert r['preserved_original_interfaces_checked_by_implementation_inclusion']==27
out=dict(status='passed_root_actual33_compiled_artifact_review_HOL_proof_pending',
    recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    proposal=pin(P),actual_build_receipt=pin(R),independent_review=pin(I),durable_archive=pin(A),
    input_pins_rehashed=len(p['pinned_files']),native_artifacts_rehashed=len(r['artifacts']),durable_archive_files_rehashed=len(a['files']),
    actual_commands=683,actual_fresh_implementation_objects=33,declared_interface_inclusions=27,
    all_commands_match_recipe=True,all_commands_passed_without_stops=True,
    raw_CMO_descriptors_and_imports_redecoded=33,raw_log_import_tables_reparsed=650,
    final_selected_interfaces=599,all_fresh_CMO_CMI_import_rows_reconciled=rows,
    original_sources_runtime_global_admissions_and_memory_guards_unchanged=True,
    compressed_CMI_payloads_independently_decoded=False,
    compressed_CMI_limitation='Six fresh inferred signatures rely on exact pinned compiler and objinfo outputs; raw CMO descriptors/imports were independently decoded.',
    HOL_proof_executed=False,accepted_HOL_registry_count=446,full_port_complete=False)
O=L/'hol-native-dynamic-restore-stage2-compiled-root-review-v1.json'
with O.open('x') as f: json.dump(out,f,indent=2);f.write('\n')
O.chmod(0o444)
print(json.dumps(pin(O)))
