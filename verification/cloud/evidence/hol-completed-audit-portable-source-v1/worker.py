"""Independent full archive validation and exact portable split; future root serial job only."""
import contextlib,datetime,decimal,hashlib,json,math,os,re,stat,sys,tarfile,zlib
from pathlib import Path,PurePosixPath
STAT_KEYS=("mode","uid","gid","dev","ino","nlink","size","mtime_ns","ctime_ns")

def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def same(left, right):
    if type(left) is not type(right): return False
    if type(left) is dict: return left.keys() == right.keys() and all(same(left[k], right[k]) for k in left)
    if type(left) is list: return len(left) == len(right) and all(same(a, b) for a, b in zip(left, right))
    return left == right


def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def constant(value): raise RuntimeError('nonfinite JSON constant')
    def floating(value):
        result = float(value); need(math.isfinite(result), 'nonfinite JSON number'); return result
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=constant, parse_float=floating)


def lexical(raw):
    need(type(raw) is str, 'path must be a string')
    path = Path(raw)
    need(path.is_absolute() and str(path) == raw and '..' not in path.parts, 'canonical lexical path')
    need(all(part != '.env' and not part.endswith('.env') for part in path.parts), 'environment paths excluded')
    return path


def ancestors(path):
    for parent in reversed(path.parents):
        info = parent.lstat()
        need(stat.S_ISDIR(info.st_mode) and not stat.S_ISLNK(info.st_mode)
             and parent.resolve(strict=True) == parent, 'real canonical ancestor required')


def stat_identity(info):
    return {key: getattr(info, 'st_' + key) for key in STAT_KEYS}


@contextlib.contextmanager
def opened(path, expected):
    ancestors(path)
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and path.resolve(strict=True) == path,
         'canonical single-link regular file required')
    need(same(stat_identity(before), {key: expected[key] for key in STAT_KEYS}), 'file metadata changed before open')
    with path.open('rb') as stream:
        need(same(stat_identity(os.fstat(stream.fileno())), stat_identity(before)), 'opened descriptor identity differs')
        yield stream
        need(same(stat_identity(os.fstat(stream.fileno())), stat_identity(before)), 'opened descriptor changed')
    need(same(stat_identity(path.lstat()), stat_identity(before)) and path.resolve(strict=True) == path,
         'file path changed during read')


def row(raw):
    path = lexical(raw); ancestors(path)
    info = path.lstat()
    kind = 'file' if stat.S_ISREG(info.st_mode) else 'directory' if stat.S_ISDIR(info.st_mode) else None
    need(kind is not None and path.resolve(strict=True) == path, 'special or aliased input')
    need(kind != 'file' or info.st_nlink == 1, 'hardlinked file excluded')
    result = {'path': str(path), 'kind': kind, **stat_identity(info)}
    if kind == 'file':
        with opened(path, result) as stream:
            result['sha256'] = hashlib.file_digest(stream, 'sha256').hexdigest()
    need(same(stat_identity(path.lstat()), stat_identity(info)), 'input changed during inventory')
    return result


def file_bytes(path, expected_sha):
    value = row(str(path)); need(value['kind'] == 'file' and value['sha256'] == expected_sha, 'pinned file differs')
    with opened(path, value) as stream: raw = stream.read()
    need(hashlib.sha256(raw).hexdigest() == expected_sha, 'pinned read bytes differ')
    return raw


def check_member(member, expected, payload_sha):
    need((member.mode, member.uid, member.gid) ==
         (stat.S_IMODE(expected['mode']), expected['uid'], expected['gid']), 'archive metadata changed')
    need(set(member.pax_headers) <= {'path', 'mtime'}, 'unexpected PAX metadata')
    need('mtime' in member.pax_headers and decimal.Decimal(member.pax_headers['mtime']) * 10**9 == expected['mtime_ns'],
         'archive mtime changed')
    need(not member.linkname, 'archive links forbidden')
    if expected['kind'] == 'file':
        need(member.isfile() and member.size == expected['size'] and payload_sha == expected['sha256'], 'archive file bytes differ')
    else:
        need(member.isdir() and member.size == 0 and payload_sha is None, 'archive directory differs')


def complete_gzip(path):
    decoder = zlib.decompressobj(31)
    total, tail = 0, b''
    with path.open('rb') as stream:
        while block := stream.read(65536):
            need(not decoder.eof, 'extra compressed member or trailing bytes')
            data = decoder.decompress(block)
            need(not decoder.unused_data and not decoder.unconsumed_tail, 'extra gzip payload')
            need(len(data) <= 68 * 1024**2, 'decompression block bound')
            total += len(data); tail = (tail + data)[-20480:]
    need(decoder.eof and decoder.flush() == b'', 'incomplete gzip envelope')
    return total, tail


def check_padding(total, tail, last_end):
    need(type(total) is int and type(last_end) is int and 0 <= last_end <= total
         and type(tail) is bytes, 'valid decompressed byte offsets')
    padding = total - last_end
    need(1024 <= padding <= 11264 and total % 10240 == 0 and padding <= len(tail)
         and tail[-padding:] == bytes(padding), 'tar end blocks or zero padding differ')
    return padding


ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'; E = C / 'evidence'
PRESERVED = E / 'hol-completed-audit-failure-preserved-v1'
ARCHIVE = PRESERVED / 'whole-failed-audit-generation.tar.gz'
ARCHIVE_SHA = '3e62f0f380a44b589d97eaeda668bc93a43680ea64d670eb77d7d5ddd169aa05'
ARCHIVE_BYTES = 132759064
OUT = E / 'hol-completed-audit-portable-parts-v1'
PART_BYTES = 48 * 2**20
PART_SIZES = (50331648, 50331648, 32095768)
RECEIPT = Path('/workspace/.proof-native/hol-completed-audit-failure-preservation-jobs-v1/20261210T154116-d8c0b8b115da4629b9f46a6419734f65/receipt.json')
ROOT_OBSERVATION = E / 'hol-completed-audit-failure-preservation-root-launch-v1/root-evidence-observation.json'
PINS = {
    str(PRESERVED / 'archive-manifest.json'): '05dc5678c3afcd7fbcbb0d039d4d2144f7f388b032a9302d6c07fa7e04fdc323',
    str(PRESERVED / 'inventory-before.json'): 'db44fc936376ed25eb2ebb55be19e5405db0c51fde2bf2b370e547d0a16a130b',
    str(PRESERVED / 'inventory-after.json'): 'db44fc936376ed25eb2ebb55be19e5405db0c51fde2bf2b370e547d0a16a130b',
    str(RECEIPT): 'de0923d5feefd8215b14a099ac351b46538acba8ef63f82857f2e16ffde5e079',
    str(ROOT_OBSERVATION): '6a9fa9f85d1953e90524498af6b124cf49811c410359de929563ed844b7a3d80',
}


def validate_expected(inventory, manifest, receipt, observation):
    need(type(inventory) is dict and len(inventory) == 829, 'exact829 retained members')
    paths = set(); files = 0; total = 0
    for name, item in inventory.items():
        need(type(name) is str and name and not name.startswith('/') and name == str(PurePosixPath(name))
             and '..' not in PurePosixPath(name).parts, 'canonical archive member')
        need(all(p != '.env' and not p.endswith('.env') for p in PurePosixPath(name).parts), 'no environment member')
        need(type(item) is dict and item.get('kind') in ('file','directory'), 'retained item kind')
        fields = {'path','kind',*STAT_KEYS} | ({'sha256'} if item['kind']=='file' else set())
        need(set(item) == fields, 'closed retained metadata')
        # Original member paths are labels only. Never pass these labels to file I/O.
        lexical(item['path']); need(item['path'] not in paths, 'unique original path label'); paths.add(item['path'])
        need(all(type(item[k]) is int and item[k]>=0 for k in STAT_KEYS), 'strict retained stat integers')
        if item['kind']=='file':
            need(stat.S_ISREG(item['mode']) and item['nlink']==1 and type(item['sha256']) is str
                 and re.fullmatch('[0-9a-f]{64}',item['sha256']) is not None, 'retained regular file')
            files += 1; total += item['size']
        else: need(stat.S_ISDIR(item['mode']), 'retained real directory mode')
    need(files==824 and total==584901048, 'complete retained file census')
    need(manifest['schema']=='hol_completed_audit_failed_generation_preservation_v1'
         and same(manifest['archive'],{'path':str(ARCHIVE),'sha256':ARCHIVE_SHA,'bytes':ARCHIVE_BYTES}), 'whole archive descriptor')
    for key,value in (('members',829),('original_members',819),('accepted_HOL_replay_units_unchanged',242),('outer_session',82422),('outer_exit_code',1)):
        need(type(manifest[key]) is int and manifest[key]==value, 'manifest typed census '+key)
    for key in ('whole_generation_preserved','originals_unchanged','all794_declared_inputs_preserved'):
        need(manifest[key] is True,'original preservation report '+key)
    for record in (manifest,receipt,observation):
        need(record['proof_acceptance'] is False and record['full_port_complete'] is False,'no proof acceptance')
    need(manifest['usable_as_origin'] is False and manifest['auditor_reached'] is False
         and manifest['original42729_terminal_still_lost'] is True,'failed mathematical origin unchanged')
    need(type(receipt['schema']) is int and receipt['schema']==1 and type(receipt['exit_code']) is int
         and receipt['exit_code']==0 and receipt['status']=='command_passed_not_proof_accepted'
         and receipt['runner_sha256']=='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6','completed preservation receipt')
    need(receipt['outputs'].get(str(ARCHIVE))==ARCHIVE_SHA
         and all(receipt['outputs'].get(str(PRESERVED/n))==PINS[str(PRESERVED/n)] for n in
                 ('archive-manifest.json','inventory-before.json','inventory-after.json')), 'receipt binds exact preserved outputs')
    need(observation['schema']=='hol_completed_audit_failure_preservation_root_metadata_observation_v1'
         and type(observation['session_id']) is int and observation['session_id']==52489
         and observation['root_explicit_tool_terminal_collected'] is True
         and observation['complete_output_envelope_and_raw_transcript_verified'] is True
         and observation['independent_archive_payload_review_pending'] is True
         and observation['portable_archive_parts_pending'] is True,'root retained boundary')


def verify_tar(stream, inventory):
    seen = set(); previous_end = 0; file_bytes = 0
    with tarfile.open(fileobj=stream,mode='r|gz') as archive:
        for member in archive:
            name = member.name[:-1] if member.name.endswith('/') else member.name
            need(name in inventory and name not in seen, 'unexpected or repeated tar member')
            need(member.offset==previous_end and member.offset_data%512==0
                 and 512<=member.offset_data-member.offset<=16384,'complete consecutive tar headers')
            expected = inventory[name]
            need(member.type == (tarfile.REGTYPE if expected['kind']=='file' else tarfile.DIRTYPE)
                 and member.sparse is None,'only plain regular/directory tar entries')
            if 'path' in member.pax_headers:
                need(member.pax_headers['path'] in ({name} if expected['kind']=='file' else {name,name+'/'}), 'exact PAX path')
            digest = None
            if expected['kind']=='file':
                with archive.extractfile(member) as payload:
                    digest = hashlib.file_digest(payload,'sha256').hexdigest()
                file_bytes += member.size
            check_member(member,expected,digest)
            seen.add(name); previous_end=member.offset_data+((member.size+511)//512)*512
    need(seen==set(inventory), 'full exact tar membership')
    return {'members':len(seen),'file_bytes':file_bytes,'last_payload_end':previous_end}


def copy_exact(source, output, count, digest):
    need(type(count) is int and count>=0,'nonnegative exact byte count')
    remaining = count
    while remaining:
        block = source.read(min(1048576,remaining))
        need(type(block) is bytes and 0<len(block)<=remaining,'short or invalid split input')
        need(output.write(block)==len(block),'incomplete part write')
        digest.update(block); remaining-=len(block)


def recombine(parts, expected_total, expected_sha):
    need(type(parts) is list and len(parts)==3,'exact three parts')
    total=0; combined=hashlib.sha256()
    for index,part in enumerate(parts):
        need(part['index']==index and type(part['index']) is int
             and part['bytes']==PART_SIZES[index] and type(part['bytes']) is int
             and part['bytes']<=64*2**20,'ordered bounded part sizes')
        path=OUT/('whole-failed-audit-generation.tar.gz.part-'+str(index).zfill(3))
        need(part['name']==path.name,'closed part basename')
        item=row(str(path));need(item['kind']=='file' and item['size']==part['bytes']
                                 and item['sha256']==part['sha256'],'part metadata/hash')
        with opened(path,item) as stream:
            while block:=stream.read(1048576):combined.update(block);total+=len(block)
    need(total==expected_total and combined.hexdigest()==expected_sha,'complete concatenation differs from original whole')
    return {'bytes':total,'sha256':combined.hexdigest(),'materialized_combined_copy':False}


def save(path,value):
    with path.open('x') as stream:
        json.dump(value,stream,sort_keys=True,indent=2,allow_nan=False);stream.write('\n');stream.flush();os.fsync(stream.fileno())


def main():
    need(sys.flags.isolated and sys.flags.optimize==0 and sys.dont_write_bytecode and len(sys.argv)==1,
         'exact isolated unoptimized worker invocation')
    controls={p:row(p) for p in PINS}
    need(all(r['kind']=='file' and r['sha256']==PINS[p] for p,r in controls.items()),'finite retained metadata pins')
    values={p:strict_json(file_bytes(Path(p),d)) for p,d in PINS.items()}
    expected=values[str(PRESERVED/'inventory-before.json')]
    need(same(expected,values[str(PRESERVED/'inventory-after.json')]),'identical preserved inventories')
    validate_expected(expected,values[str(PRESERVED/'archive-manifest.json')],values[str(RECEIPT)],values[str(ROOT_OBSERVATION)])
    before=row(str(ARCHIVE))
    need(before['kind']=='file' and before['size']==ARCHIVE_BYTES and before['sha256']==ARCHIVE_SHA,'exact original whole archive')
    with opened(ARCHIVE,before) as source:tar_result=verify_tar(source,expected)
    inflated,tail=complete_gzip(ARCHIVE)
    padding=check_padding(inflated,tail,tar_result['last_payload_end'])
    need(tar_result['file_bytes']==584901048 and padding==2048,'complete known tar file bytes/end padding')
    need(same(row(str(ARCHIVE)),before),'whole changed during independent verification')
    need(not os.path.lexists(OUT),'exclusive fresh portable output');ancestors(OUT);OUT.mkdir(mode=0o700)
    parts=[]
    with opened(ARCHIVE,before) as source:
        for index,count in enumerate(PART_SIZES):
            name='whole-failed-audit-generation.tar.gz.part-'+str(index).zfill(3);path=OUT/name;digest=hashlib.sha256()
            with path.open('xb') as target:
                copy_exact(source,target,count,digest);target.flush();os.fsync(target.fileno())
            parts.append({'index':index,'name':name,'bytes':count,'sha256':digest.hexdigest()})
        need(source.read(1)==b'','original whole has unexpected trailing bytes')
    concatenation=recombine(parts,ARCHIVE_BYTES,ARCHIVE_SHA)
    need(same(row(str(ARCHIVE)),before) and all(same(row(p),r) for p,r in controls.items()),'original metadata/whole changed after split')
    validation={'schema':'hol_completed_audit_portable_independent_archive_verification_v1',
        'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'archive_before':before,'archive_after':row(str(ARCHIVE)),'retained_metadata_pins':PINS,
        'tar':tar_result,'gzip_inflated_bytes':inflated,'terminal_zero_padding_bytes':padding,
        'single_gzip_crc_size_eof_and_no_trailing_member':True,'every_tar_member_kind_metadata_and_payload_verified':True,
        'original_archive_unchanged':True,'original_member_paths_opened':False,
        'archive_extracted':False,'kernel_executed':False,'usable_as_origin':False,
        'proof_acceptance':False,'full_port_complete':False}
    save(OUT/'independent-verification.json',validation)
    manifest={'schema':'hol_completed_audit_portable_parts_manifest_v1','archive_name':ARCHIVE.name,
        'original_archive':{'path':str(ARCHIVE),'sha256':ARCHIVE_SHA,'bytes':ARCHIVE_BYTES},
        'parts':parts,'concatenation':concatenation,'part_ceiling_bytes':64*2**20,
        'verification':{'name':'independent-verification.json','sha256':row(str(OUT/'independent-verification.json'))['sha256']},
        'reconstruction':'Concatenate exactly parts 000, 001 and 002 in listed order; verify full byte count and SHA256 before use.',
        'original_archive_unchanged':True,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
    save(OUT/'parts-manifest.json',manifest)
    need(same(row(str(ARCHIVE)),before) and all(same(row(p),r) for p,r in controls.items()),'final immutable inputs changed')
    print(json.dumps({'manifest':str(OUT/'parts-manifest.json'),'manifest_sha256':row(str(OUT/'parts-manifest.json'))['sha256'],
                      'parts':3,'archive_sha256':ARCHIVE_SHA,'proof_acceptance':False,'full_port_complete':False}))


if __name__=='__main__':main()
