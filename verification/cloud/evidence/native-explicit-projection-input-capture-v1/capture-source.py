"""Exact 91-file source-only acquisition authorized by the root agent.

No Git/network/tool/provider/process/lock operation and no source-tree walk.
All current source reads are exact inventory members, with regular nofollow
descriptors, canonical ancestor/leaf checks, second hashes and plain snapshots.
"""
from pathlib import Path
import datetime
import hashlib
import json
import os
import stat

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT = C/'evidence/native-explicit-projection-input-capture-v1'
PINS = {
 'native-explicit-target-workflow-root-design-review-v1.json':'d7d9922000fcbf2881297fb3335eb851fb660a75934f37076765de8f46897993',
 'native-explicit-target-workflow-design-v1.json':'df26a4aaaacf3660f2f39cd2fa1edf5d2992b304f7ab504c09214b659e78853e',
 'evidence/native-explicit-header-census-v1/capture-request.json':'2a9e31311427dc4841797138d6663e11a334518dd666f6921a30d30381de00f0',
 'evidence/native-staging-v1/kraken-staging-receipt.json':'40d0bdbabc30420deec2d1677992b2c9da7568469aac53ddce2109b0ed56b5f2',
 'evidence/native-staging-v1/con-leche-source-inventory.json':'f088528b30af5e866ad998f6f78a4257b84cae267aa738c2b17aa9bf3a647c36',
 'evidence/native-staging-v1/con-agua-source-inventory.json':'fdcb61b9a5433c409e8b70871ca791206855c9e514c558bd93ec33aae3e38e1b',
 'evidence/native-staging-v1/kraken-source-inventory.json':'0d235d72f627ee4a6913f2b8f7c7cc501fe44e09b3c25a95ed8ed4ca95db96cb',
}
IDENTITIES = {}
MEMBERS = {}
MAX_FILE = 64*1024*1024
MAX_TOTAL = 256*1024*1024

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def strict(raw):
    def pairs(xs):
        result = {}
        for k,v in xs:
            require(k not in result,'duplicate JSON key')
            result[k] = v
        return result
    return json.loads(raw,object_pairs_hook=pairs,
        parse_constant=lambda s: (_ for _ in ()).throw(ValueError(s)))

def identity(path):
    s = path.lstat()
    require(stat.S_ISDIR(s.st_mode) or stat.S_ISREG(s.st_mode),'non-directory/nonregular path')
    directory = stat.S_ISDIR(s.st_mode)
    return dict(device=s.st_dev,inode=s.st_ino,mode=s.st_mode,uid=s.st_uid,gid=s.st_gid,
        nlink=None if directory else s.st_nlink,size=None if directory else s.st_size,
        mtime_ns=None if directory else s.st_mtime_ns,ctime_ns=None if directory else s.st_ctime_ns)

def bind(path):
    require(path.is_absolute() and '..' not in path.parts,'absolute canonical path required')
    require(path.resolve(strict=True) == path,'source path alias')
    for part in [path,*path.parents]:
        row = identity(part)
        key = str(part)
        require(key not in IDENTITIES or IDENTITIES[key] == row,'source identity changed: '+key)
        IDENTITIES[key] = row
    return IDENTITIES[str(path)]

def read(path, expected):
    before = bind(path)
    require(stat.S_ISREG(before['mode']) and before['nlink'] == 1,'regular single-link leaf required')
    fd = os.open(path,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK)
    try:
        st = os.fstat(fd)
        fields = lambda s: dict(device=s.st_dev,inode=s.st_ino,mode=s.st_mode,uid=s.st_uid,gid=s.st_gid,
            nlink=s.st_nlink,size=s.st_size,mtime_ns=s.st_mtime_ns,ctime_ns=s.st_ctime_ns)
        require(fields(st) == before,'opened descriptor identity differs')
        require(st.st_size <= MAX_FILE,'capture per-file size bound')
        chunks, total = [],0
        while True:
            chunk = os.read(fd,1024*1024)
            if not chunk:
                break
            total += len(chunk)
            require(total <= MAX_FILE,'capture file grew beyond bound')
            chunks.append(chunk)
        require(fields(os.fstat(fd)) == before,'descriptor changed during read')
    finally:
        os.close(fd)
    bind(path)
    raw = b''.join(chunks)
    require(sha(raw) == expected,'source hash mismatch: '+str(path))
    return raw

def save(relative, raw):
    require(not relative.startswith('/') and all(x not in ('','.','..') for x in relative.split('/')),'snapshot relative path')
    path = OUT/relative
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as stream:
        stream.write(raw);stream.flush();os.fsync(stream.fileno())
    path.chmod(0o444)
    require(path.read_bytes() == raw and path.stat().st_nlink == 1,'snapshot readback')
    MEMBERS[relative] = dict(bytes=len(raw),sha256=sha(raw))

def jsonsave(relative, value):
    save(relative,(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode())

def run():
    # No current upstream/source-native input is opened before exact membership
    # and provenance controls have been serialized in the new packet.
    OUT.mkdir(exist_ok=False)
    completed = []
    result = dict(schema='native_explicit_projection_input_capture_result_v1',
        started_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        authorized_source_file_count=91,source_capture_complete=False,
        selected_source_bytes=0,completed_sources=completed,failures=[],
        source_capture_only=True,actual_commit_probe=False,Git_or_network_used=False,
        native_artifact_or_toolchain_or_provider_read=False,source_tree_walk=False,
        archive_or_compression=False,process_or_lock_operation=False,
        actual_proof_or_native_command=False,proof_acceptance=False,runtime_acceptance=False,
        old_D_satisfied=False,full_port_complete=False)
    try:
        own = Path(__file__).resolve()
        own_raw = own.read_bytes()
        save('capture-source.py',own_raw)
        controls = {name:read(C/name,digest) for name,digest in PINS.items()}
        for name,raw in controls.items():
            save('controls/'+name,raw)
        bounds = (C/'NATIVE_EXPLICIT_TARGET_PROJECTION_BOUNDS_V1.md').read_bytes()
        save('NATIVE_EXPLICIT_TARGET_PROJECTION_BOUNDS_V1.md',bounds)
        design = strict(controls['native-explicit-target-workflow-design-v1.json'])
        root_review = strict(controls['native-explicit-target-workflow-root-design-review-v1.json'])
        require(root_review['source_design_clear'] is True and root_review['old_D_satisfied'] is False,'root design scope')
        prior = strict(controls['evidence/native-explicit-header-census-v1/capture-request.json'])
        roots = {}
        for package in ['conleche','conagua']:
            candidates = {r['source_root'] for r in prior['source_membership'] if r['project'] == package}
            require(len(candidates) == 1,'unique retained project root')
            roots[package] = next(iter(candidates))
        kraken = strict(controls['evidence/native-staging-v1/kraken-staging-receipt.json'])
        require(kraken['commit'] == design['expected_source_commits']['Kraken'],'Kraken historical commit binding')
        require(kraken['source_inventory_sha256'] == PINS['evidence/native-staging-v1/kraken-source-inventory.json'],'Kraken inventory binding')
        roots['kraken'] = kraken['path']
        rows = []
        for package,label in [('conleche','con-leche'),('conagua','con-agua'),('kraken','kraken')]:
            inv_name = f'evidence/native-staging-v1/{label}-source-inventory.json'
            inv = strict(controls[inv_name])
            selected = sorted(n for n in inv if (package == 'kraken' and (n.endswith('.lean') or n == 'lakefile.toml')) or n in ['lake-manifest.json','lean-toolchain'])
            require(len(selected) == (87 if package == 'kraken' else 2),'exact source selection count')
            for name in selected:
                require(not name.startswith('/') and all(p not in ('','.','..') for p in name.split('/')),'inventory source path')
                rows.append(dict(package=package,source_root=roots[package],source_relative=name,
                    source_path=roots[package]+'/'+name,source_sha256=inv[name],
                    original_commit=design['expected_source_commits']['Kraken' if package == 'kraken' else package],
                    inventory=inv_name,inventory_sha256=PINS[inv_name],snapshot_relative=f'sources/{package}/{name}'))
        require(len(rows) == 91 and sum(r['source_relative'].endswith('.lean') for r in rows) == 84,'91/84 selection')
        request = dict(schema='native_explicit_projection_input_capture_request_v1',source_membership=rows,
            input_controls=PINS,capture_source_sha256=sha(own_raw),bounds_document_sha256=sha(bounds),
            root_source_acquisition_authorization='Root message authorizes exactly 91 source files only; historical paths/commits/inventories, nofollow regular reads, before/after identities and hashes, exclusive plain snapshots.',
            source_capture_authorized=True,native_execution_authorized=False,
            maximum_file_bytes=MAX_FILE,maximum_total_source_bytes=MAX_TOTAL,
            actual_commit_probe=False,archive_or_compression=False,proof_acceptance=False,full_port_complete=False)
        jsonsave('capture-request.json',request)
        for row in rows:
            raw = read(Path(row['source_path']),row['source_sha256'])
            result['selected_source_bytes'] += len(raw)
            require(result['selected_source_bytes'] <= MAX_TOTAL,'capture aggregate size bound')
            save(row['snapshot_relative'],raw)
            completed.append(dict(row,bytes=len(raw)))
        for row in rows:
            raw = read(Path(row['source_path']),row['source_sha256'])
            require((OUT/row['snapshot_relative']).read_bytes() == raw,'second original/snapshot equality')
        for name,expected in PINS.items():
            read(C/name,expected)
        require(own.read_bytes() == own_raw and (C/'NATIVE_EXPLICIT_TARGET_PROJECTION_BOUNDS_V1.md').read_bytes() == bounds,'capture controls changed')
        result['source_capture_complete'] = True
        result['original_sources_unchanged_after_copy'] = True
        result['snapshot_readback_complete'] = True
    except Exception as error:
        result['failures'].append(dict(type=type(error).__name__,message=str(error)))
    result['completed_source_count'] = len(completed)
    result['completed_utc'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    jsonsave('path-identities.json',IDENTITIES)
    jsonsave('result.json',result)
    for name,row in list(MEMBERS.items()):
        raw = (OUT/name).read_bytes()
        require(sha(raw) == row['sha256'] and len(raw) == row['bytes'],'final packet readback')
    manifest = dict(schema='native_explicit_projection_input_capture_manifest_v1',files=dict(MEMBERS),
        source_count=len(completed),source_capture_complete=result['source_capture_complete'],
        runtime_acceptance=False,proof_acceptance=False,full_port_complete=False)
    jsonsave('manifest.json',manifest)
    summary = dict(source_capture_complete=result['source_capture_complete'],source_count=len(completed),
        source_bytes=result['selected_source_bytes'],failures=result['failures'],
        result_sha256=MEMBERS['result.json']['sha256'],manifest_sha256=MEMBERS['manifest.json']['sha256'])
    print(json.dumps(summary,indent=2))
    if not result['source_capture_complete']:
        raise SystemExit(1)

if __name__ == '__main__':
    run()
