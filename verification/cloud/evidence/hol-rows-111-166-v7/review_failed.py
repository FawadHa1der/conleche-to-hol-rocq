"""Reconstruct the failed extension with its original source checkout and Linux inputs."""
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import check_hol_knot_replay as check
from linux_job import sha
import hol_evidence
import hol_knot_extension as ext
from linux_job import GIB
from replay_hol_stage2 import RUNNER_SHA, require

sys.setrecursionlimit(10000)
native = Path('/workspace/.proof-native')
build = native / HERE.name
origin = (native / 'hol-linux-knot-65-110-v9', 'a3eb0eed1d24e52fc251588e99aacf10ea75001143276c0e506bf526ea64efd9')
result = json.loads((build / 'knot-result.json').read_bytes())
plan, jobs, files, inputs, aliases, search, linked, loaded, units, prior_log, prefix = ext.prepare(build, 166, origin)
files['knot-plan.json'] = (json.dumps(plan, indent=2, sort_keys=True) + '\n').encode()
for name, data in files.items():
    path = build / name
    require(not path.is_symlink() and path.read_bytes() == data, 'wrong staged file ' + name)
    inputs[str(path)] = sha(path)
require(result['status'] == 'incomplete' and len(result['commands']) == len(jobs) == 23, 'wrong result')
require(not result['proof_acceptance'] and not result['full_port_complete'], 'unexpected flags')
require(result['first'] == 111 and result['last'] == 166 and
        result['knot110_result_sha256'] == origin[1], 'extension identity')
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
require(hol_evidence.command_record(job['label'], attempt, r) == entry, 'wrong final record')
policy = r['policy']
admission = json.loads((attempt/'admission.json').read_bytes())
require(policy['timeout_seconds'] == job['seconds'] and policy['sampling_seconds'] == 0.1
        and policy['rss_cap_bytes'] == GIB and policy['reserve_bytes'] == 7 * GIB
        and admission['effective_headroom_bytes'] >= 8 * GIB
        and r['sampled_peak_group_rss_bytes'] <= GIB
        and r['minimum_headroom_bytes'] >= 7 * GIB and r['failure'], 'resource policy')
require(r['expected_outputs'] == job['outputs'] and not r.get('outputs') and not r['proof_acceptance']
        and not r['full_port_complete'] and not (build/'knot-audit.json').exists(), 'outputs')
launch = json.loads((HERE/'launch-tool-return.json').read_bytes())
terminal = json.loads((HERE/'terminal-tool-return.json').read_bytes())
require(terminal['arguments']['session_id'] == launch['result']['session_id']
        and terminal['result']['exit_code'] != 0, 'terminal')
with prior_log.open('rb') as previous, log.open('rb') as actual:
    require(ext.s2.prefix_digest(previous) == ext.s2.prefix_digest(actual) == prefix, 'changed prefix')
    expected = previous.read().decode()
    replay, suffix = actual.read().decode().split('\nNEXT_BEGIN\n')
    def protocol(text):
        return [s for s in text.splitlines() if s.startswith(ext.PROTOCOL)]
    require(protocol(replay) == protocol(expected), 'predecessor trace changed')
loading = [line.split('\t')[1] for line in suffix.splitlines() if line.startswith('NEXT_LOADING\t')]
require(loading == units[:len(loading)] and loading, 'wrong loading order')
require(loading == units[:-1] and loading[-1] == 'Native_next_export_audit', 'wrong stopping point')
head = 'Source_cached_iota_inputs.SOURCE_BULK_RESIDUAL_HEAD'
error = 'unexpected conclusion ' + head
require('Fatal error:' in suffix[-2048:] and error in suffix[-2048:], 'wrong diagnostic')
lines = suffix.splitlines()
counts = {k: sum(line.startswith(k + '\t') for line in lines)
          for k in ('NEXT_EXPORT', 'NEXT_DECLARATION', 'NEXT_HEAD', 'NEXT_RENAME', 'NEXT_OPEN_SITE', 'NEXT_UNITS')}
require(counts == dict(NEXT_EXPORT=320, NEXT_DECLARATION=42, NEXT_HEAD=9,
                       NEXT_RENAME=9, NEXT_OPEN_SITE=1, NEXT_UNITS=60) and 'NEXT_END' not in lines, 'unexpected trace')
require(plan['expected_exact_declaration_bindings'][42]['name'] == head, 'unexpected declaration order')
for kind, table, count in [('EXPORT', 'expected_exact_exports', 320),
                           ('DECLARATION', 'expected_exact_declaration_bindings', 42)]:
    actual = [line.split('\t')[:4] for line in lines if line.startswith('NEXT_' + kind + '\t')]
    require(actual == [['NEXT_' + kind, row['name'],'0','0'] for row in plan[table][:count]],
            'changed partial name or status')
i, = [i for i,line in enumerate(lines) if line.startswith('NEXT_OPEN_SITE\t')]
raw, head_line, rename, decl = [s.split('\t') for s in lines[i:i+4]]
name = ext.open_site.NAME
require(raw[:4]==['NEXT_OPEN_SITE',name,'0','1'] and head_line[:3]==['NEXT_HEAD',name,ext.open_site.HEAD]
        and rename[:2]==['NEXT_RENAME',name] and decl[:4]==['NEXT_DECLARATION',name,'0','0']
        and 'NEXT_COMPLETE' not in lines, 'open declaration trace')
require(len(inputs)==3246 and len(jobs)==23, 'unexpected input or command count')
print(json.dumps(dict(status='command_failed', first=111, last=166, command_receipts_verified=len(jobs),
      elapsed_seconds=r['elapsed_seconds'], sampled_peak_group_rss_bytes=r['sampled_peak_group_rss_bytes'],
      exit_code=r['exit_code'], last_receipt_sha256=sha(receipt), inputs=len(inputs), prefix=prefix,
      loading=loading, error=error, partial_events=counts, log_sha256=sha(log), full_port_complete=False, proof_acceptance=False), indent=2))
