"""SOURCE ONLY: byte preservation; future root serial archive job, never proof acceptance."""
import base64,contextlib,datetime,decimal,gzip,hashlib,json,math,os,re,stat,sys,tarfile,zlib
from pathlib import Path
ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OBS = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-inventory-v1/inventory-observation.json')
INV = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-inventory-v1/inventory.json')
PLAN = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-source-v1/extra-controls.json')
DEST = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preserved-v1')
WORKER = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-source-v1/worker.py')
ROOTS = {'auditor-activation': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-completed-audit-activation-v3', 'auditor-jobs': '/workspace/.proof-native/hol-remaining100-completed-audit-jobs-v3', 'auditor-outer': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-completed-audit-outer-v3', 'auditor-output': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-completed-audit-actual-v3', 'capture-binding': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-completed-audit-post-capture-binding-v1', 'capture-output': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-completed-audit-post-capture-actual-v1', 'independent-review': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-completed-audit-independent-actual-terminal-review-v1', 'producer-activation': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-root-activation-v6', 'producer-build': '/workspace/.proof-native/hol-linux-remaining100-v3', 'producer-evidence': '/workspace/.proof-native/hol-linux-remaining100-evidence-v3', 'producer-outer': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-actual-launch-v6', 'root-finalization': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-completed-audit-root-finalization-v1'}
BASE_PINS = {'/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-inventory-v1/inventory.json': '4aaa65b909b1723c5da3e7616a23df1847385a023f7f2c0131b3d87f714f38b9', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-inventory-v1/inventory-observation.json': 'd761b9741375609ee4bca6996bc5de2a2a9a1188eb952e27c7ec55a401ce1565', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-inventory-v1/inventory-tool-collection.json': '30a753cc820791b498b1bc92c9b140557fea00053db9bad331fedc9d4462b6b8', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-inventory-v1/freeze-inventory.py': '34a59cff7390e4798e911a59f2b912cb66ea4782064371dc4047a15efcb1b610'}
EXTERNAL = {'/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-completed-audit-failure-preserved-v1/whole-failed-audit-generation.tar.gz': {'bytes': 132759064, 'sha256': '3e62f0f380a44b589d97eaeda668bc93a43680ea64d670eb77d7d5ddd169aa05'}, '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-completed-audit-portable-parts-v1/whole-failed-audit-generation.tar.gz.part-000': {'bytes': 50331648, 'sha256': '03e8c4528a6d9e88830e45a90c5ff1ae3a60794f621e70194a6c439fa7b4c819'}, '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-completed-audit-portable-parts-v1/whole-failed-audit-generation.tar.gz.part-001': {'bytes': 50331648, 'sha256': 'e2bd40e6165db874350414a27e3b42c140bf7f440bd9017a84b44d5e690feb3a'}, '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-completed-audit-portable-parts-v1/whole-failed-audit-generation.tar.gz.part-002': {'bytes': 32095768, 'sha256': '432000afcf5d055e17b62769c93773885d795a28d232a9947916fcba7b7ef62a'}}
REPLAY_SHA = '2923d58b16e4d41bded0b95c0a56db81c6f73265698dd0fc4f7d88b0315519d2'
STAT_KEYS = ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')
HEX = re.compile('[0-9a-f]{64}\\Z',re.ASCII)
POLICY = {'rss_cap_bytes': 2147483648, 'timeout_seconds': 600, 'reserve_bytes': 7516192768, 'sampling_seconds': 0.1, 'lock': '/workspace/.proof-linux/proof.lock'}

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

def sha(path):
    return row(str(path))['sha256']

def save(path, value):
    with path.open('x') as stream:
        json.dump(value, stream, indent=2, sort_keys=True, allow_nan=False)
        stream.write('\n'); stream.flush(); os.fsync(stream.fileno())

def directory_children(expected):
    paths = {item['path'] for item in expected.values()}
    return {item['path']: sorted(p for p in paths if str(Path(p).parent) == item['path'])
            for item in expected.values() if item['kind'] == 'directory'}

def inventory(expected):
    # Enumerate only the five declared directories, compare names first, and
    # never open or recursively descend through an unlisted child.
    for parent, children in directory_children(expected).items():
        path = lexical(parent); ancestors(path)
        need(path.resolve(strict=True) == path and stat.S_ISDIR(path.lstat().st_mode), 'real input directory')
        need(sorted(str(p) for p in path.iterdir()) == children, 'original directory membership changed')
    return {name: row(item['path']) for name, item in expected.items()}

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

def validate_inventory(value, observation):
    need(type(value) is dict and len(value)==1639, 'exact frozen 1639 members')
    need(observation['schema']=='hol_remaining100_success_preservation_inventory_observation_v1'
         and same(observation['roots'],ROOTS), 'fixed twelve roots')
    need(same(observation['inventory'],{'path':str(INV),'sha256':BASE_PINS[str(INV)]}), 'inventory anchor')
    need(observation['before_after_identical'] is True and observation['declared_directory_memberships_exact'] is True,
         'two-pass finite inventory')
    for key,count in (('member_count',1639),('file_count',1518),('directory_count',121),('file_bytes',641464318),('hash_passes',2)):
        need(type(observation[key]) is int and observation[key]==count, 'frozen typed census '+key)
    need(same(observation['external_old_payloads'],EXTERNAL), 'exact separately retained legacy payloads')
    seen=set();files=0;total=0
    for name,item in value.items():
        need(type(name) is str and type(item) is dict and item.get('kind') in ('file','directory'),'member shape')
        need(set(item)=={'path','kind',*STAT_KEYS}|({'sha256'} if item['kind']=='file' else set()),'closed member metadata')
        path=lexical(item['path']);need(str(path) not in seen and str(path) not in EXTERNAL,'unique nonexternal member')
        seen.add(str(path));need(all(type(item[k]) is int and item[k]>=0 for k in STAT_KEYS),'strict stat integers')
        matches=[(label,Path(root)) for label,root in ROOTS.items() if path.is_relative_to(root)]
        need(len(matches)<=1,'roots must not overlap')
        if matches:
            label,root=matches[0];expected_name=label if path==root else label+'/'+path.relative_to(root).as_posix()
        else: need(item['kind']=='file','outside control must be file');expected_name='controls/'+str(path).lstrip('/')
        need(name==expected_name,'exact finite member name')
        if item['kind']=='file':
            need(stat.S_ISREG(item['mode']) and item['nlink']==1 and type(item['sha256']) is str
                 and HEX.fullmatch(item['sha256']) is not None,'single-link pinned regular file')
            files+=1;total+=item['size']
        else:need(stat.S_ISDIR(item['mode']),'real directory')
    need(files==1518 and total==641464318,'complete file census')
    need(all(value.get(label,{}).get('path')==root and value[label]['kind']=='directory' for label,root in ROOTS.items()),
         'all exact root directory members')
    need(all(observation[k] is False for k in ('external_payload_bytes_read','artifact_content_interpreted',
         'archive_or_compression_executed','proof_acceptance','full_port_complete')),'inventory scope')
    need(observation['original42729_terminal_still_lost'] is True,'producer terminal gap unchanged')


def validate_plan(plan):
    need(type(plan) is dict and set(plan)=={'schema','extra_controls','destination','policy','execution_authorization',
         'proof_acceptance','full_port_complete'},'closed source-control plan')
    need(plan['schema']=='hol_remaining100_success_preservation_controls_v1' and plan['destination']==str(DEST)
         and same(plan['policy'],POLICY),'fixed plan destination/policy')
    need(type(plan['extra_controls']) is dict and 4<=len(plan['extra_controls'])<=64,'bounded source controls')
    for path,digest in plan['extra_controls'].items():
        need(lexical(path).is_relative_to(CLOUD) and path!=str(PLAN),'repository controls without self-reference')
        need(type(digest) is str and HEX.fullmatch(digest) is not None,'control hash')
    need(all(plan['extra_controls'].get(p)==d for p,d in BASE_PINS.items()) and str(WORKER) in plan['extra_controls'],
         'complete base and worker source controls')
    need(all(plan[k] is False for k in ('execution_authorization','proof_acceptance','full_port_complete')),'source is not activation')


def validate_retained_evidence(before):
    by_path={item['path']:item for item in before.values()}
    def document(path):
        item=by_path[str(path)]
        need(item['kind']=='file' and item['size']<=64*2**20,'bounded explicitly selected JSON')
        return strict_json(file_bytes(Path(path),item['sha256']))
    acceptance=document(CLOUD/'hol-linux-math-prefix342-root-acceptance-v1.json')
    need(acceptance['schema']=='hol_linux_mathematical_prefix342_root_acceptance_v1'
         and acceptance['issuer']=='root' and acceptance['component_replay_accepted'] is True,'retained root342 acceptance')
    need(type(acceptance['accepted_mathematical_source_prefix']) is int and acceptance['accepted_mathematical_source_prefix']==342
         and type(acceptance['new_command_count']) is int and acceptance['new_command_count']==106,'retained accepted census')
    need(all(acceptance[k] is False for k in ('original_tool_terminal_collected','original_parent_exit_reobserved',
         'compiler_launch_authorized','port_proof_acceptance','full_port_complete')),'retained limitations unchanged')
    disposition=document(CLOUD/'hol-remaining100-completed-audit-root-terminal-disposition-v1.json')
    need(disposition['schema']=='hol_remaining100_completed_audit_root_terminal_disposition_v1'
         and disposition['issuer']=='root' and disposition['status']=='read_only_completed_auditor_report_verified'
         and disposition['new_audit_tool_terminal_collected'] is True
         and type(disposition['new_audit_tool_exit_code']) is int and disposition['new_audit_tool_exit_code']==0,'collected auditor disposition')
    need(all(disposition[k] is False for k in ('original_tool_terminal_collected','original_parent_exit_reobserved',
         'compiler_launch_authorized','proof_acceptance','full_port_complete')),'no new mathematical authority')
    result=document(Path(ROOTS['producer-build'])/'remaining100-result.json')
    need(type(result['commands']) is list and len(result['commands'])==106
         and result['status']=='fresh_remaining100_exact516_exports_and_state_extension_passed'
         and result['full_port_complete'] is False and result['port_proof_acceptance'] is False,'original producer result retained')
    receipt_paths={str(Path(row['attempt'])/'receipt.json') for row in result['commands']}
    actual_receipts={item['path'] for name,item in before.items() if name.startswith('producer-evidence/') and name.endswith('/receipt.json')}
    need(len(receipt_paths)==106 and receipt_paths==actual_receipts,'complete exact106 original receipts')
    for command in result['commands']:
        path=str(Path(command['attempt'])/'receipt.json')
        need(by_path[path]['sha256']==command['receipt_sha256'],'original result/receipt hash')
    replay=by_path[str(Path(result['replay_attempt'])/'command.log')]
    need(replay['size']==145236068 and replay['sha256']==REPLAY_SHA,'complete original raw replay bytes')
    terminal=document(Path(ROOTS['auditor-outer'])/'tool-terminal-collection.json')
    outcome=document(Path(ROOTS['auditor-outer'])/'outer-outcome.json')
    need(terminal['tool']=='write_stdin' and type(terminal['session_id']) is int and terminal['session_id']==98727
         and terminal['arguments']['session_id']==98727 and type(terminal['tool_result']['exit_code']) is int
         and terminal['tool_result']['exit_code']==0 and same(strict_json(terminal['tool_result']['output']),outcome),
         'exact actual successful auditor terminal')
    transcript=by_path[str(Path(ROOTS['auditor-outer'])/'runner-combined-output.bin')]
    raw=file_bytes(Path(transcript['path']),transcript['sha256']);envelope=outcome['runner_combined_output']
    need(base64.b64decode(envelope['data'],validate=True)==raw and envelope['sha256']==transcript['sha256']
         and type(envelope['byte_count']) is int and envelope['byte_count']==len(raw),'complete raw auditor runner transcript')


def main():
    need(sys.flags.isolated and sys.flags.optimize==0 and sys.dont_write_bytecode,'isolated unoptimized -I -B')
    need(len(sys.argv)==2 and HEX.fullmatch(sys.argv[1]) is not None,'exact source control plan SHA')
    plan_sha=sys.argv[1];plan=strict_json(file_bytes(PLAN,plan_sha));validate_plan(plan)
    observation=strict_json(file_bytes(OBS,BASE_PINS[str(OBS)]))
    expected=strict_json(file_bytes(INV,BASE_PINS[str(INV)]));validate_inventory(expected,observation)
    before=inventory(expected);need(same(before,expected),'frozen original inventory changed')
    by_path={item['path']:item for item in before.values()}
    for path,digest in {**plan['extra_controls'],str(PLAN):plan_sha}.items():
        value=row(path);need(value['kind']=='file' and value['sha256']==digest,'source control differs')
        if path in by_path:need(same(value,by_path[path]),'duplicate source control differs')
        else:before['source-controls/'+path.lstrip('/')]=value;by_path[path]=value
    validate_retained_evidence(before)
    need(not os.path.lexists(DEST),'exclusive fresh output required')
    ancestors(DEST);need(DEST.parent.resolve(strict=True)==DEST.parent,'canonical output parent')
    DEST.mkdir();save(DEST/'inventory-before.json',before)
    archive=DEST/'whole-successful-producer-and-auditor.tar.gz'
    with archive.open('xb') as stream:
        with gzip.GzipFile(filename='',fileobj=stream,mode='wb',mtime=0,compresslevel=1) as zipped:
            with tarfile.open(fileobj=zipped,mode='w|',format=tarfile.PAX_FORMAT) as tar:
                for name,expected_row in before.items():
                    path=Path(expected_row['path']);need(same(row(str(path)),expected_row),'input changed before archive')
                    info=tar.gettarinfo(str(path),arcname=name)
                    info.pax_headers['mtime']=str(decimal.Decimal(expected_row['mtime_ns'])/decimal.Decimal(10**9))
                    if expected_row['kind']=='file':
                        with opened(path,expected_row) as data:tar.addfile(info,data)
                    else:tar.addfile(info)
        stream.flush();os.fsync(stream.fileno())
    archive_sha=sha(archive);seen=set();last_end=0
    with tarfile.open(archive,'r:gz') as tar:
        for member in tar:
            name=member.name.rstrip('/')
            need(name in before and name not in seen,'unexpected or duplicate archive member');seen.add(name)
            payload_sha=None
            if member.isfile():
                with tar.extractfile(member) as data:payload_sha=hashlib.file_digest(data,'sha256').hexdigest()
            check_member(member,before[name],payload_sha)
            last_end=member.offset_data+((member.size+511)//512)*512
    need(seen==set(before),'incomplete archive membership')
    total,tail=complete_gzip(archive);padding=check_padding(total,tail,last_end)
    after=inventory(before);need(same(after,before) and sha(archive)==archive_sha,'input/archive changed after readback')
    save(DEST/'inventory-after.json',after)
    report={'schema':'hol_remaining100_successful_generation_preservation_v1',
        'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'archive':{'path':str(archive),'sha256':archive_sha,'bytes':archive.stat().st_size},
        'inventory_before_sha256':sha(DEST/'inventory-before.json'),'inventory_after_sha256':sha(DEST/'inventory-after.json'),
        'original_inventory_sha256':BASE_PINS[str(INV)],'source_control_plan_sha256':plan_sha,
        'original_members':1639,'members':len(seen),'original_file_count':1518,'original_file_bytes':641464318,
        'all_declared_members_preserved':True,'single_gzip_envelope_crc_size_eof_checked':True,
        'complete_tar_membership_bytes_metadata_checked':True,'tar_end_zero_padding_bytes':padding,
        'original42729_terminal_still_lost':True,'original_tool_terminal_collected':False,'original_parent_exit_reobserved':False,
        'retained_completed_auditor_session':98727,'retained_completed_auditor_exit_code':0,
        'accepted_HOL_replay_units_unchanged':342,'originals_unchanged':True,'whole_selected_generation_preserved':True,
        'external_legacy_payloads':EXTERNAL,'external_legacy_payloads_embedded':False,
        'standalone_full_prior_evidence_closure':False,'kernel_executed':False,'compiler_launch_authorized':False,
        'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False,
        'scope':'Byte preservation of full original producer directories, successful auditor and selected reviewed controls; prior failed-generation payload is an explicit separately retained dependency.'}
    save(DEST/'archive-manifest.json',report)
    need(same(inventory(before),before) and sha(archive)==archive_sha,'final preservation identities changed')
    print(json.dumps({'manifest':str(DEST/'archive-manifest.json'),'manifest_sha256':sha(DEST/'archive-manifest.json'),
        'archive':report['archive'],'members':len(seen),'proof_acceptance':False,'full_port_complete':False}))


if __name__=='__main__':main()
