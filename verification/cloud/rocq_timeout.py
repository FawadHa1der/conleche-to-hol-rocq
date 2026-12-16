"""Evidence-only test for a supervised, single-process coqc wall timeout.

The caller checks the command, policy, inputs, object and evidence digests.
Both the driver and the inert archive reader pass parsed records, never paths.
"""
import math

EVIDENCE = frozenset({'request.json', 'admission.json', 'samples.jsonl', 'command.log'})


def is_timeout(receipt):
    return (receipt.get('status') == 'resource_stopped'
            and receipt.get('failure') == 'RuntimeError: wall time cap')


def require(condition, message):
    if not condition:
        raise ValueError('unsafe compiler timeout: ' + message)


def oom_counters(memory):
    return [(g['path'], g['events']['oom'], g['events']['oom_kill']) for g in memory['cgroups']]


def verify_timeout(receipt, request, admission, samples):
    """Reject ambiguous stops, including a wall cap masking simultaneous memory pressure."""
    require(is_timeout(receipt) and receipt['schema'] == 1 and receipt['finished_utc']
            and 'emergency_stop' not in receipt and 'outputs' not in receipt
            and set(receipt['evidence_files']) == EVIDENCE,
            'incomplete or unexpected stop record')
    initial = {key: receipt[key] for key in ('schema', 'scope', 'started_utc', 'command', 'cwd', 'policy',
               'executable', 'expected_outputs', 'inputs', 'runner_sha256', 'proof_acceptance', 'full_port_complete')}
    require(request == dict(initial, status='not_started', exit_code=None, failure=None)
            and receipt['scope'] == 'command execution evidence only' and receipt['started_utc'],
            'request mismatch')
    leader = receipt['leader']
    pid, start = leader['pid'], leader['start_ticks']
    require(type(pid) is int and pid > 0 and type(start) is int and start > 0 and leader['pgrp'] == pid,
            'invalid process identity')
    signals = {-15: [15], -9: [15, 9]}.get(receipt['exit_code'])
    require(signals and receipt['stop_action'] ==
            [dict(pid=pid, start_ticks=start, signal=s) for s in signals], 'unconfirmed stop')

    policy = receipt['policy']
    timeout, cap, reserve = (policy[k] for k in ('timeout_seconds', 'rss_cap_bytes', 'reserve_bytes'))
    minimum = admission['effective_headroom_bytes']
    counters = oom_counters(admission)
    require(counters and all(type(n) is int and n > 0 for n in (timeout, cap, reserve))
            and minimum >= cap + reserve, 'admission')
    peak = last = 0
    for sample in samples:
        memory, members = sample['memory'], sample['members']
        require(len(members) == 1 and members[0]['pid'] == members[0]['pgrp'] == pid
                and members[0]['start_ticks'] == start and members[0]['state'] != 'Z',
                'ambiguous process sample')
        rss = members[0]['rss_bytes']
        require(type(rss) is int and rss >= 0 and oom_counters(memory) == counters, 'memory sample')
        peak = max(peak, rss)
        minimum = min(minimum, memory['effective_headroom_bytes'])
        require(last < timeout and last <= sample['elapsed_seconds'], 'inconsistent sample times')
        last = sample['elapsed_seconds']
    elapsed = receipt['elapsed_seconds']
    require(math.isfinite(elapsed) and timeout <= last <= elapsed, 'missing wall cap sample')
    require(peak == receipt['sampled_peak_group_rss_bytes'] <= cap
            and minimum == receipt['minimum_headroom_bytes'] >= reserve, 'memory limits')
