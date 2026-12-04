#!/usr/bin/env python3
"""Independent bounded actual-result corroboration; no subprocess/proof/lock."""
import collections
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import struct
import tarfile

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
B = Path('/workspace/.proof-native/linux-x64-decline-unified-v3')
PREFIX = Path('/workspace/.proof-native/opam/conleche-linux')
HERE = Path(__file__).resolve().parent
P = C / 'evidence/x64-decline-unified-actual-preservation-v1'
A = C / 'evidence/x64-decline-unified-completed-audit-v1'
T = C / 'evidence/x64-decline-unified-actual-launch-v3'
PINS = {
    B / 'extension-result.json': '1ef44829529608bbe7241ecf904cca50c3b70638a0439081c97159e9a67e89b6',
    B / 'identity.json': 'b916354873974d041055e7b9b60580c5750e4253a4689eaf7149a5990a63d64a',
    B / 'request.json': 'd12fe4feb13b588e50275452972c0a104e01403ae54f42abd18bf03830c24b3b',
    A / 'report.json': '194e38d1828245be27ae8c2b65137dc0acf46d329bbadb00075c58238a7dfaac',
    P / 'archive-manifest.json': 'd1f75084d804112a821f25c3cea7a43712be6ea42bd2ea835b9f59d3a627770a',
    C / 'review_rocq_extension_v3.py': '35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281',
    C / 'x64-decline-unified-root-launch-plan-v4.json': 'a0f7eccf1b170e8a204e7120c066e0244235626d28c3f21e6352252093441ef7',
}
READS = {}
BINDINGS = {}


def binding(p):
    s = p.lstat()
    return (s.st_dev, s.st_ino, stat.S_IFMT(s.st_mode), str(p.resolve()),
            os.readlink(p) if p.is_symlink() else None,
            (s.st_size, s.st_mtime_ns, s.st_ctime_ns) if not p.is_dir() else None)


def read(path, expected=None):
    p = Path(path)
    assert p.is_absolute() and str(p).startswith('/workspace/')
    for q in [p, *p.parents]:
        now = binding(q)
        if q in BINDINGS:
            assert BINDINGS[q] == now, ('changed path binding', q)
        BINDINGS[q] = now
    data = p.read_bytes()
    h = hashlib.sha256(data).hexdigest()
    if expected is not None:
        assert h == expected, ('hash mismatch', p)
    if p in READS:
        assert READS[p] == h, ('changed bytes', p)
    READS[p] = h
    return data


def js(path, expected=None):
    return json.loads(read(path, expected))


def reference(ref):
    return js(ref['path'], ref['sha256'])


def memory(m):
    headroom = m['host_available_bytes']
    for cg in m['cgroups']:
        for limit in cg['limits_bytes'].values():
            if limit is not None:
                headroom = min(headroom, max(0, limit - cg['usage_bytes']))
    assert headroom == m['effective_headroom_bytes']
    return headroom


def main():
    assert not (HERE / 'review.json').exists()
    for p, h in PINS.items():
        read(p, h)
    read(Path(__file__))
    result, ident, request = [js(B / n) for n in ('extension-result.json', 'identity.json', 'request.json')]
    audit = js(A / 'report.json')
    execution = js(A / 'execution.json')
    assert execution['exit_code'] == 0 and execution['report_sha256'] == PINS[A / 'report.json']
    assert read(A / 'stderr.log', execution['stderr_sha256']) == b''
    assert audit['status'] == 'execution_evidence_verified' and audit['verifier_sha256'] == PINS[C / 'review_rocq_extension_v3.py']
    assert audit['anchors']['result_sha256'] == PINS[B / 'extension-result.json']
    assert audit['anchors']['identity_sha256'] == PINS[B / 'identity.json']
    assert audit['anchors']['request_sha256'] == PINS[B / 'request.json']
    assert audit['outer_process_exit_status'] is None  # Supplied independently below.
    assert result['status'] == 'extension_recursive_kernel_check_passed'
    assert result['recursive_kernel_checked'] is True
    assert (result['source_modules'], result['compiled_modules'], result['reused_modules']) == (8, 2, 6)
    assert result['targets'] == ['X64DeclineUnified']
    launch = js(C / 'x64-decline-unified-root-launch-plan-v4.json')
    assert launch['expected_request'] == request
    outer = js(T / 'outer-outcome.json'); collected = js(T / 'outer-session-collection.json')
    assert collected['process_handle'] == 22898 and collected['result']['exit_code'] == 0
    assert json.loads(collected['result']['output']) == outer
    assert outer['outer_exit_code'] == 0 and outer['command_argv'] == launch['command_argv']
    assert outer['expected_request_sha256'] == PINS[B / 'request.json']
    preflight = js(T / 'preflight.json')
    assert preflight['command_argv'] == outer['command_argv']
    for p, h in preflight['checked_inputs'].items():
        read(p, h)
    read(outer['outer_log'])
    plan = js(B / 'source-plan.json', ident['plan_sha256'])
    pins = js(B / 'source-pins.json', ident['source_pins_sha256'])
    assert plan['module_count'] == 8 and plan['order'][-2:] == ident['compile_modules'] == ['X64DeclineBytes', 'X64DeclineUnified']
    assert pins == {n: row['sha256'] for n, row in plan['modules'].items()}
    for n, row in plan['modules'].items():
        read(ROOT / row['path'], row['sha256']); read(B / (n + '.v'), row['sha256'])
        marker = js(B / 'compiled' / (n + '.json'))
        read(B / (n + '.vo'), marker['object_sha256'])
        assert marker['source_sha256'] == row['sha256']
        for dep, values in marker['dependencies'].items():
            read(B / 'compiled' / (dep + '.json'), values['marker_sha256'])
            read(B / (dep + '.vo'), values['object_sha256'])
            read(B / (dep + '.v'), values['source_sha256'])
        if marker['kind'] == 'reused':
            cp = js(marker['copy_receipt'], marker['copy_receipt_sha256'])
            assert cp['destination'] == str(B / (n + '.vo'))
            read(cp['source'], cp['source_sha256'])
            assert cp['source_sha256'] == cp['destination_sha256'] == marker['object_sha256']
            assert cp['origin_kernel_result_sha256'] == result['origin_kernel_result_sha256']
            js(cp['origin_compile_receipt']['receipt'], cp['origin_compile_receipt']['receipt_sha256'])
    for name, digest in audit['helpers'].items():
        read(C / name, digest)

    expected = [
        [str(PREFIX / 'bin/coqdep'), '-sort', '-R', '.', 'ConLeche', *[n+'.v' for n in plan['order']]],
        [str(PREFIX / 'bin/coqdep'), '-R', '.', 'ConLeche', *[n+'.v' for n in plan['order']]],
        *[[str(PREFIX / 'bin/coqc'), '-q', '-R', '.', 'ConLeche', n+'.v'] for n in ident['compile_modules']],
        [str(PREFIX / 'bin/coqchk'), '-silent', '-o', '-R', '.', 'ConLeche', 'ConLeche.X64DeclineUnified'],
    ]
    assert result['commands'] == audit['commands'] and len(expected) == len(result['commands']) == 5
    resources = []; leaders = []; raw_kernel = None
    for ref, command in zip(result['commands'], expected):
        receipt = js(ref['receipt'], ref['receipt_sha256']); attempt = Path(ref['receipt']).parent
        assert receipt['command'] == command and receipt['cwd'] == str(B)
        assert receipt['status'] == 'command_passed_not_proof_accepted' and receipt['exit_code'] == 0 and receipt['failure'] is None
        assert receipt['policy'] == audit['resource_policies'][ref['label']]
        assert receipt['runner_sha256'] == audit['helpers']['linux_job.py']
        read(receipt['executable']['path'], receipt['executable']['sha256'])
        for p, h in {**receipt['inputs'], **receipt['outputs']}.items():
            read(p, h)
        for name, h in receipt['evidence_files'].items():
            assert Path(name).name == name
            read(attempt / name, h)
        raw_request = js(attempt / 'request.json')
        for key in ('command', 'cwd', 'executable', 'inputs', 'expected_outputs', 'policy', 'runner_sha256'):
            assert raw_request[key] == receipt[key]
        assert set(receipt['expected_outputs']) == set(receipt['outputs'])
        samples = [json.loads(x) for x in read(attempt / 'samples.jsonl').splitlines()]
        initial = js(attempt / 'admission.json'); final = js(attempt / 'final-memory.json')
        policy = receipt['policy']; cap = policy['rss_cap_bytes']; reserve = policy['reserve_bytes']
        assert memory(initial) >= cap + reserve
        peak = 0; minimum = memory(initial); elapsed = -1
        for sample in samples:
            assert elapsed <= sample['elapsed_seconds'] <= receipt['elapsed_seconds']
            elapsed = sample['elapsed_seconds']; rss = sum(m['rss_bytes'] for m in sample['members'])
            assert all(m['pgrp'] == receipt['leader']['pgrp'] for m in sample['members'])
            assert rss <= cap and memory(sample['memory']) >= reserve
            peak = max(peak, rss); minimum = min(minimum, memory(sample['memory']))
        for snapshot in [*(s['memory'] for s in samples), final]:
            assert len(snapshot['cgroups']) == len(initial['cgroups'])
            for a, z in zip(initial['cgroups'], snapshot['cgroups']):
                assert a['path'] == z['path']
                for event in ('oom', 'oom_kill', 'oom_group_kill'):
                    assert a['events'].get(event, 0) == z['events'].get(event, 0)
        assert peak == receipt['sampled_peak_group_rss_bytes'] and minimum == receipt['minimum_headroom_bytes']
        assert receipt['elapsed_seconds'] <= policy['timeout_seconds']
        leaders.append(receipt['leader'])
        resources.append({'label': ref['label'], 'samples': len(samples), 'elapsed_seconds': receipt['elapsed_seconds'],
                          'sampled_peak_group_rss_bytes': peak, 'minimum_headroom_bytes': minimum})
        if ref['label'] == 'recursive_kernel':
            raw_kernel = read(attempt / 'command.log').decode()
            assert receipt['outputs'] == {} and result['kernel_receipt']['receipt_sha256'] == ref['receipt_sha256']
    for category in audit['assumption_categories']:
        assert audit['assumption_categories'][category] == result['assumption_categories'][category] == 'empty'
        assert raw_kernel.count(category + ' <none>') == 1
    assert '* Theory: Set is predicative' in raw_kernel and '* Theory: Rewrite rules are not allowed' in raw_kernel

    current = read(ROOT / 'rocq/X64DeclineUnified.v').decode()
    original = read(C / 'evidence/x64-decline-unified-source-v1/frozen-X64DeclineUnified.v').decode()
    before_v3 = read(C / 'evidence/x64-decline-unified-repair-v3/before-X64DeclineUnified.v').decode()
    statements = re.compile(r'^(?:Lemma|Theorem)\s+(\w+)\b(.*?)\bProof\.', re.S | re.M)
    headers = statements.findall(current)
    assert len(headers) == 22 and headers == statements.findall(original) == statements.findall(before_v3)
    bodies = re.compile(r'\bProof\.(.*?)\bQed\.', re.S)
    assert len(bodies.findall(current)) == 22
    assert bodies.sub('Proof. <body omitted> Qed.', current) == bodies.sub('Proof. <body omitted> Qed.', original)
    statement_hashes = {name: hashlib.sha256((name+body).encode()).hexdigest() for name, body in headers}
    preserved_statements = js(C / 'evidence/x64-decline-unified-repair-v3/statement-preservation.json')
    assert statement_hashes == preserved_statements['statement_sha256']
    assert not re.search(r'\b(?:Admitted|admit|Axioms?|Parameters?|Abort)\b', current)
    byte_source = read(ROOT / 'rocq/X64DeclineBytes.v').decode()
    literal = bytes(int(s.strip()) for s in re.search(r'Definition imageBytes : list Z := \[(.*?)\]\.', byte_source, re.S).group(1).split(';'))
    image_evidence = js(C / 'evidence/x64-decline-image-source-v1/receipt.json')
    assert len(literal) == 140 and hashlib.sha256(literal).hexdigest() == image_evidence['image_sha256']
    assert read(C / 'evidence/x64-decline-image-source-v1/decline-image.bin') == literal
    elf_path = Path('/workspace/.proof-native/native-tools/validation-v2/upstream-checker/checker')
    elf = read(elf_path, '1f435d5f40e0648523c830f0c00c7e3c788df4f9b315cf17f76f24965f1fa9a6')
    assert elf[:7] == b'\x7fELF\x02\x01\x01'
    h = struct.unpack_from('<HHIQQQIHHHHHH', elf, 16)
    assert (h[0], h[1], h[2], h[7], h[8], h[10]) == (3, 62, 1, 64, 56, 64)
    segments = [struct.unpack_from('<IIQQQQQQ', elf, h[4]+i*h[8]) for i in range(h[9])]
    start, end = 0x198f36, 0x198fc2
    matches = [s for s in segments if s[0] == 1 and s[3] <= start and end <= s[3]+s[5]]
    assert len(matches) == 1 and matches[0][1] == 5
    offset = matches[0][2] + start - matches[0][3]
    assert offset == 1670966 and elf[offset:offset+140] == literal
    sections = [struct.unpack_from('<IIQQQQIIQQ', elf, h[5]+i*h[10]) for i in range(h[11])]
    symbols = {}; relocations = 0
    for s in sections:
        if s[1] in (2, 11):
            strings = sections[s[6]]; strings = elf[strings[4]:strings[4]+strings[5]]
            assert s[9] == 24
            for pos in range(s[4], s[4]+s[5], 24):
                name, _, _, _, value, _ = struct.unpack_from('<IBBHQQ', elf, pos)
                label = strings[name:strings.index(0, name)]
                if label in (b'ca_start', b'ca_drv_decline'):
                    assert label not in symbols or symbols[label] == value
                    symbols[label] = value
        if s[1] in (4, 9):
            for pos in range(s[4], s[4]+s[5], s[9]):
                target = struct.unpack_from('<Q', elf, pos)[0]
                assert not start <= target < end
                relocations += 1
    assert symbols == {b'ca_start': start, b'ca_drv_decline': start+125} and relocations == 35
    exact_encodings = {0: '48b810000000b0050000', 10: '4939c1', 13: '726e',
                       125: '48c7c000000000', 132: '48c7c201000000', 139: 'c3'}
    for pos, code in exact_encodings.items():
        assert literal[pos:pos+len(bytes.fromhex(code))] == bytes.fromhex(code)
    assert int.from_bytes(literal[2:10], 'little') == 6253472382992 and 13+2+literal[14] == 125

    manifest = js(P / 'archive-manifest.json')
    before_bytes = read(manifest['inventory_before']['path'], manifest['inventory_before']['sha256'])
    assert before_bytes == read(manifest['inventory_after']['path'], manifest['inventory_after']['sha256'])
    inv = json.loads(before_bytes); entries = inv['entries']
    archive = Path(manifest['archive']['path']); read(archive, manifest['archive']['sha256'])
    assert archive.stat().st_size == manifest['archive']['bytes'] == 4009150
    archive_names = set(); member_hashes = {}; byte_count = 0
    with tarfile.open(archive, mode='r|gz') as stream:
        for member in stream:
            name = member.name.rstrip('/')
            assert name not in archive_names and not name.startswith('/') and '..' not in Path(name).parts
            archive_names.add(name)
            if name == 'preservation/inventory-before.json':
                assert hashlib.sha256(stream.extractfile(member).read()).hexdigest() == manifest['inventory_before']['sha256']
                continue
            row = entries[name]
            assert member.uid == row['uid'] and member.gid == row['gid'] and member.mode == stat.S_IMODE(row['mode'])
            assert abs(float(member.mtime)-row['mtime_ns']/1e9) < 0.000001
            if row['kind'] == 'file':
                data_hash = member_hashes[member.linkname] if member.islnk() else hashlib.sha256(stream.extractfile(member).read()).hexdigest()
                assert data_hash == row['sha256']; member_hashes[name] = data_hash
                if not member.islnk():
                    assert member.size == row['size']; byte_count += member.size
                read(row['original_path'], row['sha256'])
            else:
                assert row['kind'] == 'directory' and member.isdir()
    assert archive_names == set(entries) | {'preservation/inventory-before.json'}
    assert len(archive_names) == manifest['archive_member_count'] == 654
    assert byte_count == manifest['readback_regular_bytes'] == 16601703
    generation_paths = {str(B), *[str(p) for p in B.rglob('*')]}
    assert generation_paths == {v['original_path'] for k,v in entries.items() if k == 'generation' or k.startswith('generation/')}
    scope = reference(manifest['preservation_scope'])
    assert scope['kernel_raw_log'] == raw_kernel and scope['outer_finished_utc'] == outer['finished_utc']
    read(manifest['preservation_script']['path'], manifest['preservation_script']['sha256'])
    js(P / 'preservation-collection.json'); read(P / 'preservation.log')

    # Current process-group observation is finite and does not invoke or signal a process.
    groups = {row['pgrp'] for row in leaders}; live_members = []; proc_errors = []
    for p in Path('/proc').iterdir():
        if p.name.isdigit():
            try:
                text = (p/'stat').read_text(); fields = text[text.rfind(')')+2:].split()
                if int(fields[2]) in groups:
                    live_members.append({'pid': int(p.name), 'state': fields[0], 'pgrp': int(fields[2]), 'start_ticks': int(fields[19])})
            except FileNotFoundError:
                pass
            except (PermissionError, ValueError) as exc:
                proc_errors.append(type(exc).__name__)
    assert not live_members and not proc_errors
    for p, digest in list(READS.items()):
        assert hashlib.sha256(p.read_bytes()).hexdigest() == digest, ('terminal content', p)
    for p, observed in BINDINGS.items():
        assert binding(p) == observed, ('terminal binding', p)
    assert generation_paths == {str(B), *[str(p) for p in B.rglob('*')]}
    report = {
        'schema': 'x64_unified_v3_independent_bounded_acceptance_review_v1',
        'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'reviewer': '/root/hol_audit', 'status': 'bounded_acceptance_recommended',
        'bounded_acceptance_recommended': True, 'proof_acceptance': False,
        'full_port_complete': False, 'certificate_issued': False, 'usable_as_origin': False,
        'compiler_or_kernel_executed': False, 'proof_lock_acquired': False,
        'frozen_full_auditor_rerun': False,
        'anchors': {str(p): digest for p, digest in PINS.items()},
        'source_artifact_receipt_metadata_pins': {str(p): digest for p, digest in sorted(READS.items())},
        'independent_checks': {
            'outer_session': 22898, 'outer_exit_code': 0,
            'source_modules': 8, 'reused_object_bytes_rechecked': 6, 'fresh_compiles': 2,
            'new_command_request_receipt_chains': 5, 'resources': resources,
            'all_four_kernel_assumption_categories_empty': True,
            'statement_headers_unchanged_from_original_draft': 22,
            'all_nonproof_bytes_unchanged_from_original_draft': True,
            'statement_hashes': statement_hashes,
            'elf': {'path': str(elf_path), 'sha256': READS[elf_path], 'virtual_start': start,
                    'file_offset': offset, 'bytes': 140, 'image_sha256': image_evidence['image_sha256'],
                    'symbols_independently_parsed': {k.decode():v for k,v in symbols.items()},
                    'relocation_entries_checked': relocations, 'relocations_in_image': 0,
                    'six_exact_instruction_encodings': exact_encodings},
            'whole_archive_independent_readback': {'sha256': manifest['archive']['sha256'],
                'members': 654, 'regular_bytes': byte_count, 'all_live_archived_file_hashes_equal': True},
            'current_child_groups_empty': True, 'current_proc_scan_errors': proc_errors,
            'terminal_content_and_path_binding_rechecks': len(READS),
        },
        'mathematical_scope': {
            'theorem': 'X64DeclineUnified.actual_unified_declines_small_region',
            'premises': ['ImageFits loadBias: nonnegative load bias and end+140 below wordModulus.',
                         'CodeImage loadBias (dmem d): exact 140 bytes already loaded in the same partial byte memory.',
                         'U(regs d R9) < driverNeed = 6253472382992.',
                         'load 8 (dmem d) (regs d RSP) = Some ra.'],
            'derivation': 'Six concrete offsets 0,10,13,125,132,139 are decoded from current dmem at every step. The comparison derives the below branch; all six instructions preserve dmem. RET reads its eight-byte return word from that same dmem. Finite UnifiedEventually yields the exact decline result and preserved CodeImage.',
            'conclusion': 'Return pc W ra; RAX=0; RDX=1; RSP=old RSP+8 modulo word width; dmem and vector registers unchanged; every general register other than RAX/RDX/RSP unchanged; loaded image retained.',
            'effect_boundary': 'All rejects Invalid and external loads/stores, universally treats Undefined choices, and erases access requests. This is the existing scalar model, not hardware permissions or fault semantics.',
            'decoder_boundary': 'Five supported encodings for six path instructions; fetch reads at most ten bytes and one at final RET, not a general ISA decoder.',
        },
        'explicit_limits': [
            'The full inherited origin, complete prefix inventory, and historical command provenance remain anchored to the actually completed frozen35c audit report; this independent review does not rerun that full audit.',
            'ImageFits and CodeImage are external loading/address premises, not an established loader or operating-system mapping theorem. ELF extraction is external byte evidence, not a verified ELF parser.',
            'No hardware/ISA validation, compiler correctness, canonical address, permission/fault, C harness, concurrent modification/cache coherence, other-path or accepting-checker correspondence is claimed.',
            'No full-checker, HOL/Rocq source correspondence, end-to-end port completion, new reusable origin or success certificate is issued.',
            'Historical source draft comments and prior plans remain unchanged; actual acceptance scope is stated only in this additive review.',
            'Terminal content/path observations are finite, not atomic against concurrent write-and-restore; sampled RSS/headroom is not a hard memory reservation.',
        ],
        'blocking_findings': [],
    }
    output = HERE / 'review.json'
    with output.open('x') as stream:
        json.dump(report, stream, indent=2, sort_keys=True); stream.write('\n')
    print(json.dumps({'report': str(output), 'sha256': hashlib.sha256(output.read_bytes()).hexdigest(),
                      'status': report['status'], 'paths_rehashed': len(READS), 'resource_samples': sum(r['samples'] for r in resources)}))


if __name__ == '__main__':
    main()
