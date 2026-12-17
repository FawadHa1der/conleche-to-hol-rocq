"""Inspect completed kernel and preflight receipts for a fully reused joint build."""
import json
from pathlib import Path
import re

from rocq_incremental import fresh, need, sha, GIB


def starts(log):
    return re.findall(rb'^Checking library: ConLeche\.([A-Za-z0-9_]+)$', log, re.M)


def process_identity(record):
    return record['pid'], record['ppid'], record['pgrp'], record['start_ticks']


def check_closed_run(folder, build, request_file, controls, prefix, order, entries, ordered, links,
                     request, admission, identity, launch, driver):
    attempt = request_file.parent
    log = (attempt / 'command.log').read_bytes()
    for prior, count in [('x64-linked-checker-v1', 569), ('x64-main-call-v2', 423),
                         ('agua-source-pending-v4', 1040), ('agua-source-aborts-v2', 395)]:
        saved = json.loads((folder.parent / prior / 'plan.json').read_bytes())['modules']
        need(len(saved) == count and all(entries[k] == v for k, v in saved.items()),
             'different prior entries ' + prior)
        print(prior, count, 'unchanged project module entries')

    result = json.loads((build / 'result.json').read_bytes())
    need(result['status'] == 'recursive_kernel_checked_not_correspondence_accepted'
         and result['recursive_kernel_checked'] is True and result['compile_only'] is False
         and result['partial_certificate_issued'] is False, 'incomplete result')
    need(not result['failed_modules'] and not result['blocked_modules'] and not result['compiled_modules']
         and sorted(result['reused_modules']) == sorted(order), 'incomplete reuse')
    ref = result['kernel_receipt']
    need(len(result['commands']) == 6 and ref == result['commands'][-1]
         and ref['receipt'] == str(attempt / 'receipt.json'), 'wrong kernel reference')
    verified = fresh.checked_receipt(ref, request['command'], build, map(Path, request['inputs']),
                                     [], request['executable']['sha256'])
    need(verified == attempt, 'wrong kernel execution')
    receipt = json.loads((attempt / 'receipt.json').read_bytes())
    for doc in (result, receipt):
        need(doc['full_port_complete'] is False and doc['proof_acceptance'] is False, 'flags')
    need(driver['wait_status'] == 0 and driver['exit_code'] == 0 and driver['signal'] is None
         and driver['result_sha256'] == sha(build / 'result.json')
         and driver['driver_pid'] == receipt['leader']['ppid'], 'driver wait status or kernel parent')
    last = json.loads((folder / 'driver.log').read_text().splitlines()[-1])
    need(last == dict(status=result['status'], compiled=0, reused=len(order), recursive_kernel_checked=True,
                      proof_acceptance=False, full_port_complete=False), 'terminal driver summary')
    terminal = folder / 'terminal-tool-return.json'
    if terminal.exists():
        response = json.loads(terminal.read_bytes())
        need(response['tool'] == 'write_stdin'
             and response['arguments']['session_id'] == launch['result']['session_id']
             and response['result']['exit_code'] == 0
             and 'session_id' not in response['result'], 'terminal return')
    print('Verified driver wait status zero. Terminal tool response present', terminal.exists())
    expected = process_identity(receipt['leader'])
    elapsed = -1
    need(expected[0] == expected[2], 'kernel group')
    minimum = admission['effective_headroom_bytes']
    peak = count = 0
    with (attempt / 'samples.jsonl').open('rb') as stream:
        for count, line in enumerate(stream, 1):
            sample = json.loads(line)
            need(elapsed < sample['elapsed_seconds'], 'sample order')
            elapsed = sample['elapsed_seconds']
            need([process_identity(r) for r in sample['members']] == [expected], 'kernel identity')
            minimum = min(minimum, sample['memory']['effective_headroom_bytes'])
            peak = max(peak, sum(r['rss_bytes'] for r in sample['members']))
    need(21600 >= receipt['elapsed_seconds'] >= elapsed and receipt['sampled_peak_group_rss_bytes'] == peak, 'samples')
    need(count > 0 and elapsed <= 21600 and peak <= 14 * GIB
         and receipt['minimum_headroom_bytes'] == minimum >= 7 * GIB, 'kernel resource limits')
    print(count, 'samples, peak group RSS', peak, 'bytes, minimum headroom', minimum, 'bytes')
    need(set(receipt['evidence_files']) == {'admission.json', 'command.log', 'final-memory.json',
                                           'request.json', 'samples.jsonl'}, 'incomplete kernel evidence')
    need(all(receipt[k] == v for k, v in request.items() if k not in ('status', 'exit_code')),
         'kernel launch changed')
    need(result['reused_modules'] == ordered['order'], 'compiler order')
    for record, ref in zip((ordered, links), result['commands'][3:5]):
        need(all(record[k] == v for k, v in ref.items()), 'dependency result reference')


    def check_preflight():
        inputs_control = list(map(Path, controls))
        sources = [build / (name + '.v') for name in order]
        options = ['-R', '.', 'ConLeche'] + [p.name for p in sources]
        jobs = [('coqc', ['--version']), ('ocamlc', ['-version']), ('coqc', ['-where']),
                ('coqdep', ['-sort'] + options), ('coqdep', options)]
        checks = []
        for i, (name, args) in enumerate(jobs):
            ref = result['commands'][i]
            path = Path(ref['receipt'])
            need(path.parent.parent == build / 'evidence' and path.name == 'receipt.json', 'preflight path')
            tool = prefix / 'bin' / name
            tool_sha = identity['tool_sha256'][name]
            need(sha(tool) == tool_sha, 'preflight executable')
            expected = inputs_control if i < 3 else inputs_control + sources
            attempt_dir = fresh.checked_receipt(ref, [str(tool), *args], build, expected, [], tool_sha)
            record = json.loads(path.read_bytes())
            fresh.verify_policy(record, fresh.runner_policy(30 if i < 3 else 120, GIB))
            need(record['proof_acceptance'] is False and record['full_port_complete'] is False,
                 'preflight flags')
            need(set(record['evidence_files']) == set(receipt['evidence_files']), 'preflight evidence')
            checks.append((attempt_dir / 'command.log').read_text())
        need(re.search(r'version 9\.2(?:\.0)?(?:\s|$).*OCaml 5\.4\.1', checks[0], re.S)
             and re.search(r'^5\.4\.1\s*$', checks[1]) and checks[2].strip() == identity['runtime']['ROCQLIB'],
             'toolchain and library')
        names = checks[3].split()
        need(all(re.fullmatch(r'(?:\./)?[A-Za-z][A-Za-z0-9_]*\.v', name) for name in names)
             and [Path(name).stem for name in names] == ordered['order'], 'dependency order')
        adjacency = fresh.dependency_adjacency(checks[4], entries, build, prefix)
        need(adjacency == links['imports'], 'dependency adjacency')
        print('Verified all five preflight commands and both coqdep reports')


    check_preflight()

    libraries = [name.decode() for name in starts(log)]
    need(sorted(libraries) == sorted(order), 'missing, duplicate or unplanned library')
    need(fresh.kernel_summary(log.decode()) == result['assumption_categories'], 'assumption categories')
    print('Kernel result', sha(build / 'result.json'))
    print('Kernel receipt', sha(attempt / 'receipt.json'))
    print('All', len(libraries), 'project libraries reached exactly once')
    print(result['assumption_categories'])
    print('full_port_complete=false')
