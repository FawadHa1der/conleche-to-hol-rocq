"""Reconstruct the stopped v7 run with its original source checkout and Linux inputs."""
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import check_hol_knot_replay as check
from linux_job import sha
import hol_evidence
from replay_hol_stage2 import RUNNER_SHA, require

build = Path('/workspace/.proof-native/hol-linux-knot-65-110-v7')
result = json.loads((build / 'knot-result.json').read_bytes())
plan, jobs, files, inputs, aliases, search, linked, loaded, units, prior_log, prefix = check.knot.prepare(build, 110)
files['knot-plan.json'] = (json.dumps(plan, indent=2, sort_keys=True) + '\n').encode()
for name, data in files.items():
    path = build / name
    require(not path.is_symlink() and path.read_bytes() == data, 'wrong staged file ' + name)
    inputs[str(path)] = sha(path)
require(result['status'] == 'incomplete' and len(result['commands']) == len(jobs) == 26, 'wrong result')
require(not result['proof_acceptance'] and not result['full_port_complete'], 'unexpected flags')
check.source_bindings(build, plan)
logs = check.check_commands(build, jobs[:-1], result['commands'][:-1], inputs)
check.check_search(search, aliases, inputs)
require(check.linked_units(logs[-1].read_text()) == linked, 'linked units changed')
job = jobs[-1]
entry = result['commands'][-1]
attempt = Path(entry['attempt'])
receipt = attempt / 'receipt.json'
require(attempt.parent == build / 'evidence' and sha(receipt) == entry['receipt_sha256'], 'receipt')
r = json.loads(receipt.read_bytes())
request = json.loads((attempt / 'request.json').read_bytes())
require(job['command'] == r['command'] == entry['command'] and r['cwd'] == str(build), 'wrong command')
require(r['status'] == 'command_failed' and r['exit_code'] != 0 and r['runner_sha256'] == RUNNER_SHA, 'status')
require(inputs == result['inputs'] == r['inputs'] and hol_evidence.mapping_sha(inputs) == entry['inputs_sha256'], 'inputs')
for key in ('command', 'cwd', 'executable', 'inputs', 'expected_outputs', 'runner_sha256', 'policy'):
    require(request[key] == r[key], 'changed ' + key)
require(sha(r['executable']['path']) == r['executable']['sha256'], 'changed executable')
require({'request.json','admission.json','samples.jsonl','command.log'} <= r['evidence_files'].keys(), 'evidence')
for name, digest in r['evidence_files'].items():
    require(Path(name).name == name and sha(attempt / name) == digest, 'changed evidence ' + name)
log = attempt / 'command.log'
with prior_log.open('rb') as previous, log.open('rb') as actual:
    require(check.knot.s2.prefix_digest(previous) == check.knot.s2.prefix_digest(actual) == prefix, 'changed prefix')
with log.open('rb') as stream:
    loading = [line.split(b'\t')[1].strip().decode() for line in stream if line.startswith(b'KNOT_LOADING\t')]
    stream.seek(-1024, 2)
    last = stream.read().splitlines()[-1].decode()
manual = json.loads((HERE / 'manual-stop.json').read_bytes())['result']
stop = json.loads(manual['output'])
require(manual['exit_code'] == 0 and r['exit_code'] == -15 and stop['signal'] == 'SIGTERM', 'stop')
require(stop['attempt'] == str(attempt) and stop['request_sha256'] == sha(attempt / 'request.json')
        and last == stop['last_search'] and '..3935449..' in last
        and stop['log_sha256'] == sha(log) and stop['log_bytes'] == log.stat().st_size, 'process log')
for key in ('pid','ppid','pgrp','start_ticks'):
    require(stop['member'][key] == r['leader'][key], 'process ' + key)
require(loading[-1] == stop['last_unit'] and stop['elapsed'] <= r['elapsed_seconds'], 'last unit')
require(loading == units[:len(loading)] and loading[-1] == 'Source_cached_memo_wrappers', 'wrong stopping point')
print(json.dumps(dict(status='command_failed', first=65, last=110, command_receipts_verified=len(jobs),
      elapsed_seconds=r['elapsed_seconds'], sampled_peak_group_rss_bytes=r['sampled_peak_group_rss_bytes'],
      exit_code=r['exit_code'], last_receipt_sha256=sha(receipt), prefix=prefix, loading=loading,
      full_port_complete=False, proof_acceptance=False), indent=2))
