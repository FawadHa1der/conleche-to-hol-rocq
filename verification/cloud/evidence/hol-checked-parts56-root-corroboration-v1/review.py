"""Independent read-only raw ledger/resource corroboration; no proof execution."""
import sys
sys.dont_write_bytecode = True
import hashlib
import json
from pathlib import Path

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
BUILD = Path('/workspace/.proof-native/hol-linux-checked-parts56-v1')
def sha(p):
    with Path(p).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()
def read(p):
    return json.loads(Path(p).read_text())
assert sha(CLOUD/'review_native_conleche_v2.py') == 'df7e701cee75170e43471118bd8307778a8b910861f3453c219cb3e6225e62dc'
sys.path.insert(0, str(CLOUD))
import review_native_conleche_v2 as memory
anchors = {
    BUILD/'checked_parts56-result.json': 'b55eeb5fc2feee38d27f3228c5a07fb561c489d60ad82556aaa4958a6fa332c5',
    BUILD/'checked_parts56-ledger.json': '1ebc5c6443ce5e47ecd06019677807f7ee23ff5084a8c7cf1226babee54e4afb',
    CLOUD/'evidence/hol-checked-parts56-v1-review/actual-checked-parts56-review.json': 'ddae3a8a45a67c3e823ca7aaf8dd99272aa5e45625394c7e93115f4bdf3cb5bd',
    ROOT/'verification/logs/hol-native-checked-parts56-export-ledger-v1.json': 'dee9c85f5de1bff1164fab35c4e2b40371f1aef67145d233533c9321806e09ef',
}
for p,h in anchors.items(): assert sha(p) == h, p
result = read(BUILD/'checked_parts56-result.json')
ledger = read(BUILD/'checked_parts56-ledger.json')
expected = read(ROOT/'verification/logs/hol-native-checked-parts56-export-ledger-v1.json')
prior = read(Path(result['table21_build'])/'table21-ledger.json')
assert sha(Path(result['table21_build'])/'table21-ledger.json') == result['table21_ledger_sha256']
assert ledger['embedded_table21'] == prior
assert len(result['commands']) == 62
checked = {}
def check(p,h):
    p = str(p)
    if p in checked: assert checked[p] == h
    else:
        assert sha(p) == h, p
        checked[p] = h
samples_count = 0
for index, entry in enumerate(result['commands']):
    attempt = Path(entry['attempt'])
    check(attempt/'receipt.json', entry['receipt_sha256'])
    receipt = read(attempt/'receipt.json')
    assert type(receipt['exit_code']) is int and receipt['exit_code'] == 0
    assert receipt['status'] == 'command_passed_not_proof_accepted'
    assert receipt['command'] == entry['command'] and receipt['outputs'] == entry['outputs']
    for name,h in receipt['evidence_files'].items(): check(attempt/name,h)
    request = read(attempt/'request.json')
    for key in ('command','cwd','policy','inputs','expected_outputs'):
        assert request[key] == receipt[key], (attempt,key)
    for path,h in receipt['inputs'].items(): check(path,h)
    for path,h in receipt['outputs'].items(): check(path,h)
    policy = receipt['policy']
    assert policy['rss_cap_bytes'] == 1024**3 and policy['reserve_bytes'] == 7*1024**3
    assert policy['timeout_seconds'] == (600 if index == 61 else (60 if index == 60 else 180))
    admission, final = read(attempt/'admission.json'), read(attempt/'final-memory.json')
    headroom, paths, total = memory.check_memory(admission)
    assert headroom >= 8*1024**3
    memory.check_memory(final,paths,total)
    memory.check_oom_frame(admission,final)
    peak, minimum, last = 0,headroom,0
    with (attempt/'samples.jsonl').open() as f:
        for line in f:
            sample = json.loads(line); samples_count += 1
            assert last <= sample['elapsed_seconds'] <= receipt['elapsed_seconds']
            last = sample['elapsed_seconds']
            head, _, _ = memory.check_memory(sample['memory'],paths,total)
            memory.check_oom_frame(admission,sample['memory'])
            ids = [(m['pid'],m['start_ticks']) for m in sample['members']]
            assert len(set(ids)) == len(ids)
            assert all(m['pgrp'] == receipt['leader']['pid'] and type(m['rss_bytes']) is int and m['rss_bytes'] >= 0 for m in sample['members'])
            rss = sum(m['rss_bytes'] for m in sample['members'])
            assert rss <= 1024**3 and head >= 7*1024**3
            peak, minimum = max(peak,rss), min(minimum,head)
    assert peak == receipt['sampled_peak_group_rss_bytes']
    assert minimum == receipt['minimum_headroom_bytes']
    assert 0 <= receipt['elapsed_seconds'] <= policy['timeout_seconds']

exports, closed = [],[]
terms = {k:[] for k in ('AXIOM','DEFINITION','REWRITE')}
state = {k:[] for k in ('TYPE','CONSTANT')}
last_line = None
with (Path(result['replay_attempt'])/'command.log').open() as f:
    for raw in f:
        line = raw.rstrip('\n'); last_line = line
        if line.startswith('[NATIVE CHECKED PARTS56 EXPORT] '):
            exports.append(line.removeprefix('[NATIVE CHECKED PARTS56 EXPORT] ').split())
        elif line.startswith('CLOUD_CHECKED_PARTS56_CLOSED\t'):
            closed.append(line.split('\t')[1:])
        elif line.startswith('CLOUD_CHECKED_PARTS56_TERM\t'):
            _,kind,ordinal,hyp,free,encoded = line.split('\t')
            assert kind in terms and int(ordinal) == len(terms[kind]) and hyp == '0' and int(free) >= 0
            terms[kind].append({'conclusion_encoding':bytes.fromhex(encoded).decode(),'free_variables':int(free)})
        else:
            for kind in state:
                if line.startswith('CLOUD_CHECKED_PARTS56_'+kind+'\t'):
                    row = line.split('\t')[1:]; assert int(row[0]) == len(state[kind]); state[kind].append(row)
assert exports == [[r['name'],r['conclusion_hex']] for r in expected]
assert len(exports) == len({r[0] for r in exports}) == 250
assert closed == [[r['name'],'0','0'] for r in expected]
assert terms == ledger['terms']
assert {k:len(v) for k,v in terms.items()} == {'AXIOM':3,'DEFINITION':1521,'REWRITE':34}
assert terms['AXIOM'] == prior['terms']['AXIOM'] and terms['REWRITE'] == prior['terms']['REWRITE']
assert terms['DEFINITION'][91:] == prior['terms']['DEFINITION']
for kind in state:
    assert state[kind] == ledger['state']['CLOUD_CHECKED_PARTS56_'+kind]
    assert {tuple(r[1:]) for r in prior['state']['CLOUD_TABLE21_'+kind]} <= {tuple(r[1:]) for r in state[kind]}
assert len(state['TYPE']) == 57 and len(state['CONSTANT']) == 1629
assert last_line == 'CLOUD_CHECKED_PARTS56_PASS exports=250 axioms=3 definitions=1521 rewrites=34 new_definitions=91'
for p,h in checked.items(): assert sha(p) == h,p
for p,h in anchors.items(): assert sha(p) == h,p
report = {'status':'independent_root_raw_terms_receipts_and_resources_corroborated','script_sha256':sha(__file__),
          'anchors':{str(p):h for p,h in anchors.items()},'commands':62,'samples_checked':samples_count,
          'files_rehashed_twice':len(checked),'exact_closed_exports':250,'axioms':3,'definitions':1521,
          'rewrites':34,'new_definitions':91,'types':57,'constants':1629,
          'runtime_seconds':receipt['elapsed_seconds'],'proof_processes_run':False,
          'scope':'Independent raw-term/resource corroboration of strict receipt-chain audit; fresh mathematical prefix206 only.',
          'proof_acceptance':False,'full_port_complete':False}
out = Path(__file__).with_name('review.json')
with out.open('x') as f: json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({'report':str(out),'sha256':sha(out),'status':report['status'],'samples':samples_count}))
