"""SOURCE ONLY: independent finite archive decoder and dynamic portable split."""

import ast,base64,contextlib,datetime,decimal,hashlib,json,math,os,re,shlex,stat,sys,tarfile,zlib

from pathlib import Path,PurePosixPath

STAT_KEYS=("mode","uid","gid","dev","ino","nlink","size","mtime_ns","ctime_ns")

def need(condition, message):
    if not condition:
        raise RuntimeError(message)

def same(left, right):
    if type(left) is not type(right):
        return False
    if type(left) is dict:
        return left.keys() == right.keys() and all((same(left[k], right[k]) for k in left))
    if type(left) is list:
        return len(left) == len(right) and all((same(a, b) for a, b in zip(left, right)))
    return left == right

def strict_json(raw):

    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, 'duplicate JSON key')
            result[key] = value
        return result

    def constant(value):
        raise RuntimeError('nonfinite JSON constant')

    def floating(value):
        result = float(value)
        need(math.isfinite(result), 'nonfinite JSON number')
        return result
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=constant, parse_float=floating)

def lexical(raw):
    need(type(raw) is str, 'path must be a string')
    path = Path(raw)
    need(path.is_absolute() and str(path) == raw and ('..' not in path.parts), 'canonical lexical path')
    need(all((part != '.env' and (not part.endswith('.env')) for part in path.parts)), 'environment paths excluded')
    return path

def ancestors(path):
    for parent in reversed(path.parents):
        info = parent.lstat()
        need(stat.S_ISDIR(info.st_mode) and (not stat.S_ISLNK(info.st_mode)) and (parent.resolve(strict=True) == parent), 'real canonical ancestor required')

def stat_identity(info):
    return {key: getattr(info, 'st_' + key) for key in STAT_KEYS}

@contextlib.contextmanager
def opened(path, expected):
    ancestors(path)
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and (path.resolve(strict=True) == path), 'canonical single-link regular file required')
    need(same(stat_identity(before), {key: expected[key] for key in STAT_KEYS}), 'file metadata changed before open')
    with path.open('rb') as stream:
        need(same(stat_identity(os.fstat(stream.fileno())), stat_identity(before)), 'opened descriptor identity differs')
        yield stream
        need(same(stat_identity(os.fstat(stream.fileno())), stat_identity(before)), 'opened descriptor changed')
    need(same(stat_identity(path.lstat()), stat_identity(before)) and path.resolve(strict=True) == path, 'file path changed during read')

def row(raw):
    path = lexical(raw)
    ancestors(path)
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
    value = row(str(path))
    need(value['kind'] == 'file' and value['sha256'] == expected_sha, 'pinned file differs')
    with opened(path, value) as stream:
        raw = stream.read()
    need(hashlib.sha256(raw).hexdigest() == expected_sha, 'pinned read bytes differ')
    return raw

def check_member(member, expected, payload_sha):
    need((member.mode, member.uid, member.gid) == (stat.S_IMODE(expected['mode']), expected['uid'], expected['gid']), 'archive metadata changed')
    need(set(member.pax_headers) <= {'path', 'mtime'}, 'unexpected PAX metadata')
    need('mtime' in member.pax_headers and decimal.Decimal(member.pax_headers['mtime']) * 10 ** 9 == expected['mtime_ns'], 'archive mtime changed')
    need(not member.linkname, 'archive links forbidden')
    if expected['kind'] == 'file':
        need(member.isfile() and member.size == expected['size'] and (payload_sha == expected['sha256']), 'archive file bytes differ')
    else:
        need(member.isdir() and member.size == 0 and (payload_sha is None), 'archive directory differs')

def complete_gzip(path):
    decoder = zlib.decompressobj(31)
    total, tail = (0, b'')
    with path.open('rb') as stream:
        while (block := stream.read(65536)):
            need(not decoder.eof, 'extra compressed member or trailing bytes')
            data = decoder.decompress(block)
            need(not decoder.unused_data and (not decoder.unconsumed_tail), 'extra gzip payload')
            need(len(data) <= 68 * 1024 ** 2, 'decompression block bound')
            total += len(data)
            tail = (tail + data)[-20480:]
    need(decoder.eof and decoder.flush() == b'', 'incomplete gzip envelope')
    return (total, tail)

def check_padding(total, tail, last_end):
    need(type(total) is int and type(last_end) is int and (0 <= last_end <= total) and (type(tail) is bytes), 'valid decompressed byte offsets')
    padding = total - last_end
    need(1024 <= padding <= 11264 and total % 10240 == 0 and (padding <= len(tail)) and (tail[-padding:] == bytes(padding)), 'tar end blocks or zero padding differ')
    return padding

def verify_tar(stream, inventory):
    seen = set()
    previous_end = 0
    file_bytes = 0
    with tarfile.open(fileobj=stream, mode='r|gz') as archive:
        for member in archive:
            name = member.name[:-1] if member.name.endswith('/') else member.name
            need(name in inventory and name not in seen, 'unexpected or repeated tar member')
            need(member.offset == previous_end and member.offset_data % 512 == 0 and (512 <= member.offset_data - member.offset <= 16384), 'complete consecutive tar headers')
            expected = inventory[name]
            need(member.type == (tarfile.REGTYPE if expected['kind'] == 'file' else tarfile.DIRTYPE) and member.sparse is None, 'only plain regular/directory tar entries')
            if 'path' in member.pax_headers:
                need(member.pax_headers['path'] in ({name} if expected['kind'] == 'file' else {name, name + '/'}), 'exact PAX path')
            digest = None
            if expected['kind'] == 'file':
                with archive.extractfile(member) as payload:
                    digest = hashlib.file_digest(payload, 'sha256').hexdigest()
                file_bytes += member.size
            check_member(member, expected, digest)
            seen.add(name)
            previous_end = member.offset_data + (member.size + 511) // 512 * 512
    need(seen == set(inventory), 'full exact tar membership')
    return {'members': len(seen), 'file_bytes': file_bytes, 'last_payload_end': previous_end}

def copy_exact(source, output, count, digest):
    need(type(count) is int and count >= 0, 'nonnegative exact byte count')
    remaining = count
    while remaining:
        block = source.read(min(1048576, remaining))
        need(type(block) is bytes and 0 < len(block) <= remaining, 'short or invalid split input')
        need(output.write(block) == len(block), 'incomplete part write')
        digest.update(block)
        remaining -= len(block)

def save(path, value):
    with path.open('x') as stream:
        json.dump(value, stream, sort_keys=True, indent=2, allow_nan=False)
        stream.write('\n')
        stream.flush()
        os.fsync(stream.fileno())

SOURCE_PINS={'/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-inventory-v1/inventory.json': '4aaa65b909b1723c5da3e7616a23df1847385a023f7f2c0131b3d87f714f38b9', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-source-v1/extra-controls.json': '3652b34f27a88eac0392390774d20f151c1dc2178845bbdfd7315757a410f8fa', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-source-v1/launch-recipe.json': '4f54118ba48fe0bc6d0b4a87a45b2472a4890736b498babc7087bc1e99b0d1dc', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py': '35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3', '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-remaining100-success-preservation-outer-source-v2/outer-command-template.json': '4c7231499bfc9c9941fa8b5cddc677b981e740f16e543375ab26f7e2ac96bace'}

EXTERNAL={'/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-completed-audit-failure-preserved-v1/whole-failed-audit-generation.tar.gz': {'bytes': 132759064, 'sha256': '3e62f0f380a44b589d97eaeda668bc93a43680ea64d670eb77d7d5ddd169aa05'}, '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-completed-audit-portable-parts-v1/whole-failed-audit-generation.tar.gz.part-000': {'bytes': 50331648, 'sha256': '03e8c4528a6d9e88830e45a90c5ff1ae3a60794f621e70194a6c439fa7b4c819'}, '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-completed-audit-portable-parts-v1/whole-failed-audit-generation.tar.gz.part-001': {'bytes': 50331648, 'sha256': 'e2bd40e6165db874350414a27e3b42c140bf7f440bd9017a84b44d5e690feb3a'}, '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/hol-completed-audit-portable-parts-v1/whole-failed-audit-generation.tar.gz.part-002': {'bytes': 32095768, 'sha256': '432000afcf5d055e17b62769c93773885d795a28d232a9947916fcba7b7ef62a'}}

MANIFEST_KEYS={'archive', 'compiler_launch_authorized', 'proof_acceptance', 'original_inventory_sha256', 'original_file_count', 'kernel_executed', 'standalone_full_prior_evidence_closure', 'original_parent_exit_reobserved', 'inventory_after_sha256', 'whole_selected_generation_preserved', 'retained_completed_auditor_session', 'external_legacy_payloads_embedded', 'source_control_plan_sha256', 'tar_end_zero_padding_bytes', 'original_members', 'all_declared_members_preserved', 'accepted_HOL_replay_units_unchanged', 'inventory_before_sha256', 'recorded_utc', 'members', 'original_file_bytes', 'single_gzip_envelope_crc_size_eof_checked', 'originals_unchanged', 'complete_tar_membership_bytes_metadata_checked', 'usable_as_origin', 'scope', 'original42729_terminal_still_lost', 'schema', 'full_port_complete', 'retained_completed_auditor_exit_code', 'original_tool_terminal_collected', 'external_legacy_payloads'}

MANIFEST_SCOPE='Byte preservation of full original producer directories, successful auditor and selected reviewed controls; prior failed-generation payload is an explicit separately retained dependency.'

ROOT=Path('/workspace/conleche-to-hol-rocq'); C=ROOT/'verification/cloud'; E=C/'evidence'
HERE=E/'hol-remaining100-success-portable-source-v2'; SELF=HERE/'worker.py'
BINDING=E/'hol-remaining100-success-portable-binding-v1/root-bindings.json'
PRESERVED=E/'hol-remaining100-success-preserved-v1'; ARCHIVE=PRESERVED/'whole-successful-producer-and-auditor.tar.gz'
OUT=E/'hol-remaining100-success-portable-parts-v1'
OUTER=E/'hol-remaining100-success-preservation-outer-v1'
ROOT_LAUNCH=E/'hol-remaining100-success-preservation-root-launch-v1'
JOBS=Path('/workspace/.proof-native/hol-remaining100-success-preservation-jobs-v1')
SOURCE=E/'hol-remaining100-success-preservation-source-v1'
BASE_INVENTORY=E/'hol-remaining100-success-preservation-inventory-v1/inventory.json'
PLAN=SOURCE/'extra-controls.json'; RECIPE=SOURCE/'launch-recipe.json'
POST=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'
OUTER_TEMPLATE=E/'hol-remaining100-success-preservation-outer-source-v2/outer-command-template.json'
PART_BYTES=48*2**20; PART_CEILING=50*2**20; MAX_ARCHIVE_BYTES=2*2**30
RUNNER_SHA='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
FIXED_REFS={'producer_manifest':PRESERVED/'archive-manifest.json',
 'inventory_before':PRESERVED/'inventory-before.json','inventory_after':PRESERVED/'inventory-after.json',
 'outer_outcome':OUTER/'outer-outcome.json','outer_transcript':OUTER/'runner-combined-output.bin',
 'tool_collection':ROOT_LAUNCH/'tool-terminal-collection.json',
 'root_observation':ROOT_LAUNCH/'root-evidence-observation.json',
 'root_activation':C/'hol-remaining100-success-preservation-outer-root-disposition-v2.json'}

def sha_text(value):
    need(type(value) is str and re.fullmatch('[0-9a-f]{64}',value) is not None,'exact SHA256')
    return value

def positive(value,maximum=None):
    need(type(value) is int and value>0 and (maximum is None or value<=maximum),'bounded positive integer')
    return value

def timestamp(value):
    need(type(value) is str,'UTC timestamp string')
    instant=datetime.datetime.fromisoformat(value.replace('Z','+00:00'))
    need(instant.tzinfo is not None and instant.utcoffset()==datetime.timedelta(0),'UTC timestamp required')
    return instant

def descriptor(value,path):
    need(type(value) is dict and set(value)=={'path','sha256'} and value['path']==str(path),'exact finite descriptor')
    lexical(value['path']);sha_text(value['sha256']);return value

def part_sizes(total):
    positive(total,MAX_ARCHIVE_BYTES)
    sizes=[min(PART_BYTES,total-offset) for offset in range(0,total,PART_BYTES)]
    need(sizes and all(0<n<=PART_CEILING for n in sizes) and sum(sizes)==total,'positive complete portable parts')
    return sizes

def validate_binding(value,outer_template):
    fields={'schema','issuer','recorded_utc','archive','producer_receipt','outer_argv',
            'compiler_launch_authorized','proof_acceptance','full_port_complete',*FIXED_REFS}
    need(type(value) is dict and set(value)==fields,'closed root decoder binding')
    need(value['schema']=='hol_remaining100_success_portable_root_bindings_v1' and value['issuer']=='root','root binding scope')
    timestamp(value['recorded_utc'])
    need(all(value[k] is False for k in ('compiler_launch_authorized','proof_acceptance','full_port_complete')),'no mathematical authority')
    archive=value['archive'];need(type(archive)is dict and set(archive)=={'path','sha256','bytes'} and archive['path']==str(ARCHIVE),'fixed whole archive')
    sha_text(archive['sha256']);part_sizes(archive['bytes'])
    pins={str(ARCHIVE):archive['sha256']}
    for key,path in FIXED_REFS.items():
        desc=descriptor(value[key],path);pins[desc['path']]=desc['sha256']
    receipt=value['producer_receipt'];need(type(receipt)is dict and set(receipt)=={'path','sha256'},'receipt descriptor')
    p=lexical(receipt['path']);sha_text(receipt['sha256'])
    need(p.name=='receipt.json' and p.parent.parent==JOBS and re.fullmatch('[0-9]{8}T[0-9]{6}-[0-9a-f]{32}',p.parent.name),'one exact producer attempt')
    pins[str(p)]=receipt['sha256']
    expected=list(outer_template['argv']);need(expected[-1] is None,'inert outer activation slot')
    expected[-1]=value['root_activation']['sha256']
    need(same(value['outer_argv'],expected),'exact actual archive outer argv')
    for p,h in SOURCE_PINS.items():
        need(p not in pins or pins[p]==h,'source/input collision');pins[p]=h
    return pins

def collection_functions(raw):
    need(hashlib.sha256(raw).hexdigest()==SOURCE_PINS[str(POST)],'checked collection validator source')
    names={'require','integer','utc','no_acceptance','canon','strict_json','same','validate_collection'}
    nodes=[n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef) and n.name in names]
    need({n.name for n in nodes}==names and len(nodes)==len(names),'exact pure collection definitions')
    ns={'ROOT':str(ROOT),'datetime':datetime,'math':math,'json':json,'shlex':shlex,'re':re}
    exec(compile(ast.Module(body=nodes,type_ignores=[]),str(POST),'exec',dont_inherit=True,optimize=0),ns)
    return ns

def validate_collection(collection,argv,outcome,functions):
    need(type(collection)is dict and collection.get('schema')=='hol_remaining100_success_preservation_actual_tool_terminal_collection_v1','archive actual collection schema')
    adapted=dict(collection);adapted['schema']='hol_remaining100_completed_audit_actual_tool_terminal_collection_v1'
    return functions['validate_collection'](adapted,argv,outcome)

def validate_expected(inventory,manifest,binding,base,plan):
    need(type(inventory)is dict and len(inventory)==1645 and type(base)is dict and len(base)==1639,'exact complete member counts')
    need(all(name in inventory and same(inventory[name],row) for name,row in base.items()),'frozen complete original inventory retained')
    extras={**plan['extra_controls'],str(PLAN):SOURCE_PINS[str(PLAN)]}
    base_paths={r['path'] for r in base.values()}
    additions={'source-controls/'+p.lstrip('/'):h for p,h in extras.items() if p not in base_paths}
    need(len(additions)==6 and set(inventory)==set(base)|set(additions),'exact six added source controls')
    seen=set();file_count=0;total=0
    for name,item in inventory.items():
        need(type(name)is str and name and not name.startswith('/') and str(PurePosixPath(name))==name and '..' not in PurePosixPath(name).parts,'canonical tar member label')
        need(all(p!='.env' and not p.endswith('.env') for p in PurePosixPath(name).parts),'no environment member')
        need(type(item)is dict and item.get('kind') in ('file','directory'),'retained member kind')
        need(set(item)=={'path','kind',*STAT_KEYS}|({'sha256'} if item['kind']=='file' else set()),'closed metadata row')
        lexical(item['path']);need(item['path'] not in seen,'unique original path label');seen.add(item['path'])
        need(all(type(item[k])is int and item[k]>=0 for k in STAT_KEYS),'strict stat integers')
        if item['kind']=='file':
            need(stat.S_ISREG(item['mode']) and item['nlink']==1,'single-link regular member');sha_text(item['sha256'])
            file_count+=1;total+=item['size']
        else:need(stat.S_ISDIR(item['mode']),'real directory member')
        if name in additions:
            need(item['kind']=='file' and item['path']=='/'+name[len('source-controls/'):] and item['sha256']==additions[name],'exact added source bytes')
    need(file_count==1524 and total==641464318+sum(inventory[n]['size'] for n in additions),'complete source and payload byte census')
    need(type(manifest)is dict and set(manifest)==MANIFEST_KEYS and manifest['schema']=='hol_remaining100_successful_generation_preservation_v1','closed producer preservation manifest')
    need(same(manifest['archive'],binding['archive']) and manifest['inventory_before_sha256']==binding['inventory_before']['sha256']
         and manifest['inventory_after_sha256']==binding['inventory_after']['sha256'],'exact produced archive and inventories')
    need(manifest['original_inventory_sha256']==SOURCE_PINS[str(BASE_INVENTORY)] and manifest['source_control_plan_sha256']==SOURCE_PINS[str(PLAN)],'fixed generation controls')
    for key,value in [('original_members',1639),('members',1645),('original_file_count',1518),('original_file_bytes',641464318),
                      ('retained_completed_auditor_session',98727),('retained_completed_auditor_exit_code',0),('accepted_HOL_replay_units_unchanged',342)]:
        need(type(manifest[key])is int and manifest[key]==value,'strict manifest count '+key)
    positive(manifest['tar_end_zero_padding_bytes'],11264);need(manifest['tar_end_zero_padding_bytes']>=1024,'tar padding lower bound')
    for key in ('all_declared_members_preserved','single_gzip_envelope_crc_size_eof_checked','complete_tar_membership_bytes_metadata_checked',
                'original42729_terminal_still_lost','originals_unchanged','whole_selected_generation_preserved'):
        need(manifest[key] is True,'retained preservation claim '+key)
    for key in ('original_tool_terminal_collected','original_parent_exit_reobserved','external_legacy_payloads_embedded',
                'standalone_full_prior_evidence_closure','kernel_executed','compiler_launch_authorized','usable_as_origin','proof_acceptance','full_port_complete'):
        need(manifest[key] is False,'retained scope limit '+key)
    need(same(manifest['external_legacy_payloads'],EXTERNAL),'exact separately retained legacy dependency')
    timestamp(manifest['recorded_utc']);need(manifest['scope']==MANIFEST_SCOPE,'exact source-produced scope')
    return total

def require(value, message):
    if not value:
        raise ValueError(message)

def integer(value, name, positive=False):
    require(type(value) is int and value >= (1 if positive else 0), 'invalid integer ' + name)
    return value

def leader(value):
    require(type(value) is dict and set(value) == {'pid', 'pgrp', 'ppid', 'start_ticks', 'rss_bytes', 'state'}, 'leader shape')
    for key in ('pid', 'pgrp', 'start_ticks'):
        integer(value[key], key, True)
    for key in ('ppid', 'rss_bytes'):
        integer(value[key], key)
    require(value['pid'] == value['pgrp'] and type(value['state']) is str and (len(value['state']) == 1) and (value['state'] in 'RSDZTWtXxKWPI'), 'leader group/state')
    return value

def parse_fresh_proc_stat(name, raw):
    """Pure Linux stat decoder; comm may contain spaces, newlines or ')'."""
    require(type(name) is str and re.fullmatch('[1-9][0-9]*', name) is not None, 'noncanonical process entry PID')
    require(type(raw) is str, 'raw stat must be text')
    payload = raw[:-1] if raw.endswith('\n') else raw
    header, separator, tail = payload.rpartition(') ')
    require(bool(separator), 'missing stat comm delimiter')
    raw_pid, opening, comm = header.partition(' (')
    require(bool(opening) and raw_pid == name, 'raw stat PID differs from process entry')
    fields = tail.split(' ')
    require(len(fields) >= 50, 'incomplete Linux stat fields')
    require(len(fields[0]) == 1 and fields[0] in 'RSDZTtXxKWPI', 'invalid Linux process state')
    require(all((re.fullmatch('-?[0-9]+', token) is not None for token in fields[1:])), 'invalid numeric Linux stat field')
    values = [int(token) for token in fields[1:]]
    require(all((values[index] >= 0 for index in (0, 1, 2, 18))), 'negative ppid/pgrp/session/start_ticks')
    return {'pid': int(name), 'pgrp': values[1], 'start_ticks': values[18], 'state': fields[0], 'raw_stat': raw}

def validate_control_identity(identity,pid,parent=None):
    need(type(identity)is dict and set(identity)=={'pid','ppid','pgrp','session','start_ticks','state','raw_stat'},'closed control identity')
    positive(pid)
    for key in ('pid','ppid','pgrp','session','start_ticks'):positive(identity[key])
    raw=identity['raw_stat'];need(type(raw)is str and '\x00'not in raw,'complete raw control stat')
    parsed=parse_fresh_proc_stat(str(pid),raw)
    fields=(raw[:-1] if raw.endswith('\n') else raw).rpartition(') ')[2].split(' ')
    need(len(fields)==50,'exact Linux stat field count')
    parsed.update(ppid=int(fields[1]),session=int(fields[3]))
    need(same(identity,parsed) and (parent is None or identity['ppid']==positive(parent)),'exact primitive/raw control aliases and parent')
    return identity

def validate_terminal(binding,values,raw,recipe,functions):
    outcome=values['outer_outcome'];receipt=values['producer_receipt'];collection=values['tool_collection']
    validate_collection(collection,binding['outer_argv'],outcome,functions)
    need(outcome['schema']=='hol_remaining100_success_preservation_outer_outcome_v1'
         and type(outcome['outer_exit_code'])is int and outcome['outer_exit_code']==0
         and type(outcome['runner_exit_code'])is int and outcome['runner_exit_code']==0 and outcome['error'] is None,'successful collected producer outer')
    need(same(outcome['receipt_refs'],[binding['producer_receipt']]) and outcome['all_command_receipts_listed'] is True
         and outcome['unrecorded_child_group_identity'] is False,'one complete actual receipt')
    need(same(outcome['recipe'],{'path':str(RECIPE),'sha256':SOURCE_PINS[str(RECIPE)]})
         and same(outcome['root_disposition'],binding['root_activation']),'exact producer recipe and activation')
    need(same(outcome['source'],{'path':binding['outer_argv'][5],'sha256':binding['outer_argv'][6]}),'exact collected archive outer source')
    need(outcome['direct_tool_terminal_collected'] is False and outcome['root_terminal_verification'] is None
         and outcome['later_history_role']=='ordinary_proof_or_audit','persisted outcome does not impersonate collection')
    for value in (outcome,receipt):
        need(value['proof_acceptance'] is False and value['full_port_complete'] is False,'no proof acceptance')
    need(outcome['compiler_launch_authorized'] is False,'no compiler authority')
    envelope=outcome['runner_combined_output']
    need(type(envelope)is dict and set(envelope)=={'path','exists','byte_count','sha256','encoding','data'}
         and envelope['path']==binding['outer_transcript']['path'] and envelope['exists'] is True and envelope['encoding']=='base64'
         and type(envelope['byte_count'])is int and envelope['byte_count']==len(raw)
         and envelope['sha256']==hashlib.sha256(raw).hexdigest()==binding['outer_transcript']['sha256']
         and base64.b64decode(envelope['data'],validate=True)==raw,'complete exact combined producer transcript')
    terminal=strict_json(raw)
    need(type(terminal)is dict and set(terminal)=={'attempt','status','failure'} and terminal['attempt']==str(Path(binding['producer_receipt']['path']).parent)
         and terminal['status']=='command_passed_not_proof_accepted' and terminal['failure'] is None,'exact runner terminal receipt link')
    need(type(receipt['schema'])is int and receipt['schema']==1 and receipt['runner_sha256']==RUNNER_SHA
         and type(receipt['exit_code'])is int and receipt['exit_code']==0 and receipt['status']==terminal['status']
         and receipt['failure'] is None and receipt['scope']=='command execution evidence only','successful archive receipt')
    need(same(receipt['inputs'],recipe['exact_input_sha256']) and same(receipt['command'],recipe['worker_command_argv']),'full source-pinned producer input/command map')
    outputs={str(ARCHIVE):binding['archive']['sha256'],**{binding[k]['path']:binding[k]['sha256'] for k in ('producer_manifest','inventory_before','inventory_after')}}
    need(same(receipt['outputs'],outputs),'all four exact producer output hashes')
    need(timestamp(outcome['started_utc'])<=timestamp(receipt['started_utc'])<=timestamp(receipt['finished_utc'])
         <=timestamp(outcome['finished_utc'])<=timestamp(collection['recorded_utc'])<=timestamp(binding['recorded_utc']),'producer/binding chronology')
    launcher=positive(outcome['launcher_pid']);runner=positive(outcome['runner_pid'])
    need(launcher!=runner and same(outcome['control_pids'],[launcher,runner]),'complete distinct producer controls')
    for key,pid,parent in [('launcher_identity',launcher,None),('runner_identity',runner,launcher)]:
        validate_control_identity(outcome[key],pid,parent)
    receipt_leader=leader(receipt['leader'])
    need(receipt_leader['ppid']==runner,'receipt parent is recorded runner')


def recombine(parts,expected_total,expected_sha):
    sizes=part_sizes(expected_total);need(type(parts)is list and len(parts)==len(sizes),'exact dynamic part count')
    total=0;combined=hashlib.sha256()
    for index,(part,count) in enumerate(zip(parts,sizes)):
        need(type(part)is dict and set(part)=={'index','name','bytes','sha256'} and type(part['index'])is int
             and part['index']==index and type(part['bytes'])is int and part['bytes']==count,'closed ordered positive parts')
        path=OUT/(ARCHIVE.name+'.part-'+str(index).zfill(3));need(part['name']==path.name,'exact part basename');sha_text(part['sha256'])
        item=row(str(path));need(item['kind']=='file' and item['size']==count and item['sha256']==part['sha256'],'part bytes/hash')
        with opened(path,item) as stream:
            while block:=stream.read(1048576):combined.update(block);total+=len(block)
    need(total==expected_total and combined.hexdigest()==expected_sha,'ordered complete concatenation differs')
    return {'bytes':total,'sha256':combined.hexdigest(),'materialized_combined_copy':False}

def main():
    need(sys.flags.isolated and sys.flags.optimize==0 and sys.dont_write_bytecode and len(sys.argv)==2,'isolated exact binding SHA invocation')
    binding_sha=sha_text(sys.argv[1]);binding_row=row(str(BINDING));need(binding_row['size']<=64*2**20,'bounded binding JSON')
    binding=strict_json(file_bytes(BINDING,binding_sha))
    template=strict_json(file_bytes(OUTER_TEMPLATE,SOURCE_PINS[str(OUTER_TEMPLATE)]))
    pins=validate_binding(binding,template);pins[str(BINDING)]=binding_sha
    controls={p:row(p) for p in pins if p!=str(ARCHIVE)}
    need(all(r['kind']=='file' and r['sha256']==pins[p] and r['size']<=64*2**20 for p,r in controls.items()),'finite bounded source/metadata controls')
    values={k:strict_json(file_bytes(Path(binding[k]['path']),binding[k]['sha256'])) for k in (*FIXED_REFS,'producer_receipt') if k!='outer_transcript'}
    raw=file_bytes(Path(binding['outer_transcript']['path']),binding['outer_transcript']['sha256'])
    base=strict_json(file_bytes(BASE_INVENTORY,SOURCE_PINS[str(BASE_INVENTORY)]))
    plan=strict_json(file_bytes(PLAN,SOURCE_PINS[str(PLAN)]));recipe=strict_json(file_bytes(RECIPE,SOURCE_PINS[str(RECIPE)]))
    functions=collection_functions(file_bytes(POST,SOURCE_PINS[str(POST)]))
    validate_terminal(binding,values,raw,recipe,functions)
    expected=values['inventory_before'];need(same(expected,values['inventory_after']),'identical preserved inventories')
    expected_bytes=validate_expected(expected,values['producer_manifest'],binding,base,plan)
    before=row(str(ARCHIVE));need(before['kind']=='file' and before['size']==binding['archive']['bytes'] and before['sha256']==binding['archive']['sha256'],'exact original whole archive')
    with opened(ARCHIVE,before) as stream:tar_result=verify_tar(stream,expected)
    inflated,tail=complete_gzip(ARCHIVE);padding=check_padding(inflated,tail,tar_result['last_payload_end'])
    need(tar_result['file_bytes']==expected_bytes and padding==values['producer_manifest']['tar_end_zero_padding_bytes'],'full decoded byte census and actual producer padding')
    need(same(row(str(ARCHIVE)),before),'whole changed during independent decode')
    need(not os.path.lexists(OUT),'exclusive fresh portable destination');ancestors(OUT);OUT.mkdir(mode=0o700)
    parts=[]
    with opened(ARCHIVE,before) as stream:
        for index,count in enumerate(part_sizes(before['size'])):
            name=ARCHIVE.name+'.part-'+str(index).zfill(3);digest=hashlib.sha256()
            with (OUT/name).open('xb') as target:copy_exact(stream,target,count,digest);target.flush();os.fsync(target.fileno())
            parts.append({'index':index,'name':name,'bytes':count,'sha256':digest.hexdigest()})
        need(stream.read(1)==b'','unexpected trailing split input')
    concatenation=recombine(parts,before['size'],before['sha256'])
    need(same(row(str(ARCHIVE)),before) and all(same(row(p),r) for p,r in controls.items()),'inputs changed after split')
    report={'schema':'hol_remaining100_success_portable_independent_archive_verification_v1',
      'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'binding':{'path':str(BINDING),'sha256':binding_sha},
      'archive_before':before,'archive_after':row(str(ARCHIVE)),'retained_metadata_and_source_pins':pins,
      'producer_receipt':binding['producer_receipt'],'producer_tool_collection':binding['tool_collection'],
      'tar':tar_result,'gzip_inflated_bytes':inflated,'terminal_zero_padding_bytes':padding,
      'single_gzip_crc_size_eof_and_no_trailing_member':True,'every_tar_member_kind_metadata_and_payload_verified':True,
      'original_archive_unchanged':True,'original_member_paths_opened':False,'archive_extracted':False,
      'original42729_terminal_still_lost':True,'original_tool_terminal_collected':False,'original_parent_exit_reobserved':False,
      'accepted_HOL_replay_units_unchanged':342,'external_legacy_payloads':EXTERNAL,'standalone_full_prior_evidence_closure':False,
      'kernel_executed':False,'compiler_launch_authorized':False,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
    save(OUT/'independent-verification.json',report)
    manifest={'schema':'hol_remaining100_success_portable_parts_manifest_v1','archive_name':ARCHIVE.name,
      'original_archive':binding['archive'],'binding':{'path':str(BINDING),'sha256':binding_sha},
      'producer_manifest':binding['producer_manifest'],'producer_receipt':binding['producer_receipt'],
      'producer_tool_collection':binding['tool_collection'],'parts':parts,'concatenation':concatenation,
      'part_target_bytes':PART_BYTES,'part_ceiling_bytes':PART_CEILING,
      'verification':{'name':'independent-verification.json','sha256':row(str(OUT/'independent-verification.json'))['sha256']},
      'reconstruction':'Concatenate exactly the listed part names in index order; verify the full byte count and SHA256 before use.',
      'original_archive_unchanged':True,'external_legacy_payloads':EXTERNAL,'standalone_full_prior_evidence_closure':False,
      'original42729_terminal_still_lost':True,'original_tool_terminal_collected':False,'original_parent_exit_reobserved':False,
      'kernel_executed':False,'compiler_launch_authorized':False,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False}
    save(OUT/'parts-manifest.json',manifest)
    need(same(row(str(ARCHIVE)),before) and all(same(row(p),r) for p,r in controls.items()),'final immutable input identities')
    print(json.dumps({'manifest':str(OUT/'parts-manifest.json'),'manifest_sha256':row(str(OUT/'parts-manifest.json'))['sha256'],
      'parts':len(parts),'archive_sha256':before['sha256'],'proof_acceptance':False,'full_port_complete':False}))

if __name__=='__main__':main()

