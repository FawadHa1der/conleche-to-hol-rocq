"""Audit direct Linux inputs of four closed focused checks from publications only.

No live files, proof jobs, retirement or extraction. Run from the repository root.
"""
import io
import re
import subprocess
import tarfile
from pathlib import Path
from typing import NamedTuple

import rocq_diagnostic_archive as retry
from rocq_diagnostic_archive import digest, encode, need, parse, read_path

EVIDENCE = Path('verification/cloud/evidence')
NATIVE = '/workspace/.proof-native/'
TOOLS = NATIVE + 'opam/conleche-linux/bin/'
SUCCESS = 'command_passed_not_proof_accepted'
CONTROLS = ('linux_job', 'rocq_dependencies', 'rocq_focus', 'rocq_fresh_v2',
            'rocq_incremental', 'rocq_timeout')
FILES = ('admission.json', 'samples.jsonl', 'command.log', 'request.json', 'final-memory.json')


class Case(NamedTuple):
    origin: str
    focus: str
    module: str
    count: int
    retry_sha: str
    focus_sha: str


CASES = (
    Case('x64-rom-check-return-v2', 'x64-rom-check-argument-focus-v1', 'AguaLInstallSource', 1763,
         '4e033b2fe26415dd252f79c5c36625602abee64f33157291172bbbc1bc8a4a1f',
         '3473359d1bf2df3a8e385d766e92705e4c3c5fbebafbb935f798a9949ce927a6'),
    Case('x64-rom-check-return-v3', 'x64-rom-check-vector-focus-v1', 'X64RomReturnVector', 1768,
         '6e9defe6e9625159dd2a384b574d6e94f4cf98b2ae6ad9eafedf1a7bf515dc27',
         '57759b36183946ec507aa4e5ef6c4eb6ceae5833d6c3ac7f3e36c9fdab0be13a'),
    Case('x64-rom-check-return-v4', 'x64-rom-check-outer-argument-focus-v1', 'X64DriverAllPins', 1779,
         '9262aff3d07c8170058de3beb97814f8ccd2c83e86a03588e129c0c596ca4387',
         'f636b5dcda8c322d07fbcfb6f195b5e26e2afe2caaead99efa8945af0ea9043b'),
    Case('x64-rom-check-agreement-v1', 'x64-rom-check-fuel-focus-v1', 'X64CheckAFuel', 1797,
         '0c463277bc19fd26e5f8cea8dee1ca72f6f324dee6752fb60e7801810ee63ac2',
         'c919d96f60c9f8675c34492120dfe07d5ef589d89ae3019423b9315780cae4e4'),
)


def focus_files(case):
    raw = read_path(EVIDENCE / case.focus / 'build.tar.zst', case.focus_sha)
    decoded = subprocess.run(['/usr/bin/zstd', '-qdc'], input=raw, stdout=subprocess.PIPE,
                             check=True).stdout
    files = {}
    with tarfile.open(fileobj=io.BytesIO(decoded), mode='r:') as stream:
        for member in stream:
            root, *parts = retry.parts(member.name)
            need(root == case.focus and (member.isfile() or member.isdir()), 'unexpected member')
            path = '/'.join(parts)
            need(path not in files, 'duplicate member')
            files[path] = stream.extractfile(member).read() if member.isfile() else None
    return files


def origin_data(case, base):
    name, tree = retry.decode(base, retry.V4,
                              read_path(EVIDENCE / case.origin / 'build.retry.xz', case.retry_sha))
    need(name == case.origin, 'wrong retry')
    retry.validate(name, tree)
    result = parse(tree['result.json'].data)
    need(result['status'] == 'failed' and case.module in result['failed_modules'], 'not the cited failure')
    successes = result['compiled_modules'] + result['reused_modules']
    need(len(successes) == case.count, 'unexpected population')
    controls = ('identity.json', 'source-plan.json', 'source-pins.json', 'result.json')
    prefix = NATIVE + name + '/'
    inputs = {prefix + p: digest(tree[p].data) for p in controls}
    inputs.update({prefix + n + '.vo': parse(tree['compiled/' + n + '.json'].data)['object_sha256']
                   for n in successes})
    return inputs, parse(tree['identity.json'].data)['tool_sha256'], digest(tree[case.module + '.v'].data)


def audit(case, files, origin):
    inputs, tools, previous = origin
    source, obj = case.module + '.v', case.module + '.vo'
    cwd, parent = NATIVE + case.focus, NATIVE + case.origin
    record = parse(files['focus.json'])
    need(record['schema'] == 'rocq_focus_v1' and record['module'] == case.module
         and record['origin'] == parent and record['verified_objects'] == case.count
         and record['origin_result_sha256'] == inputs[parent + '/result.json']
         and record['previous_source_sha256'] == previous != digest(files[source])
         and record['source_sha256'] == digest(files[source]) and record['compile_only'] is True
         and record['recursive_kernel_checked'] is False and record['partial_certificate_issued'] is False
         and all(record[k] is False for k in retry.FLAGS), 'wrong focus origin or status')
    expected = {**inputs, cwd + '/' + source: digest(files[source])}
    expected.update({cwd + '/controls/' + k + '.py': digest(files['controls/' + k + '.py'])
                     for k in CONTROLS})
    refs = record['commands']
    need([x['tool'] for x in refs] == ['coqdep', 'coqc'], 'wrong commands')
    for ref in refs:
        command = ref['tool']
        need(re.fullmatch(re.escape(cwd) + r'/evidence/[0-9]{8}T[0-9]{6}-[0-9a-f]{32}/receipt\.json',
                          ref['receipt']), 'wrong receipt path')
        path = ref['receipt'][len(cwd)+1:]
        folder = path.removesuffix('receipt.json')
        need(digest(files[path]) == ref['receipt_sha256'], 'receipt hash')
        receipt = parse(files[path])
        hashes = {k: digest(files[folder + k]) for k in FILES}
        need(receipt['evidence_files'] == hashes, 'evidence mismatch')
        request = parse(files[folder + 'request.json'])
        flags = ['-q', '-time'] if command == 'coqc' else []
        argv = [TOOLS + command, *flags, '-R', parent, 'ConLeche', '-R', '.', 'ConLeche', source]
        outputs = {cwd + '/' + obj: digest(files[obj])} if command == 'coqc' else {}
        need(ref['status'] == receipt['status'] == SUCCESS and receipt['exit_code'] == 0
             and receipt['failure'] is None and receipt['outputs'] == outputs, 'command failed')
        need(request['status'] == 'not_started' and request['exit_code'] is request['failure'] is None
             and receipt['policy'] == request['policy'], 'wrong request')
        for doc in (request, receipt):
            need(doc['schema'] == 1 and doc['cwd'] == cwd and doc['command'] == argv
                 and doc['executable'] == dict(path=argv[0], sha256=tools[command])
                 and doc['expected_outputs'] == list(outputs)
                 and doc['runner_sha256'] == expected[cwd + '/controls/linux_job.py']
                 and all(doc[k] is False for k in retry.FLAGS), 'wrong command or controls')
            need(doc['inputs'] == expected, 'focus inputs differ from successful retry markers')
    objects = {p: h for p, h in inputs.items() if p.endswith('.vo')}
    need(len(objects) == case.count, 'incomplete object roster')
    return dict(origin=case.origin, focus=case.focus, module=case.module, protected_objects=len(objects),
                object_map_sha256=digest(encode(objects)), inputs_per_command=len(expected),
                receipts={r['tool']: r['receipt_sha256'] for r in refs})


def review():
    _, base = retry.read_base(read_path(EVIDENCE / 'agua-pending-erec-suffix-v4/build.tar.gz', retry.V4))
    rows = [audit(case, focus_files(case), origin_data(case, base)) for case in CASES]
    return dict(protected=rows, objects=sum(r['protected_objects'] for r in rows),
                proof_job_run=False, live_objects_read=False, **retry.FLAGS)


if __name__ == '__main__':
    print(encode(review()).decode())
