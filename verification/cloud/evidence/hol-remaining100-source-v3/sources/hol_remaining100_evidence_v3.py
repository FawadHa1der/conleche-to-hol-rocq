"""Pure guarded command/resource validation; no producer or subprocess imports.
Resource arithmetic derives from reviewed static32 auditor8633; file access is
routed through one prebyte-guarded Snapshot, including streaming raw samples.
"""
import datetime
import math
from pathlib import Path
from hol_remaining100_contract_v1 import require, mapping_sha, RUNNER_SHA
from hol_remaining100_snapshot_v2 import strict_json_loads, same_json
import hol_remaining100_toolchain_frame_v1 as toolchain

def natural(value, name, positive=False):
    if type(value) is not int or value < (1 if positive else 0):
        raise ValueError('invalid nonnegative resource integer: ' + name)
    return value

def finite_seconds(value):
    if type(value) not in (int, float) or not math.isfinite(value) or value < 0:
        raise ValueError('invalid resource elapsed seconds')
    return value

def memory_headroom(memory, baseline=None):
    """Recompute the runner's visible-cgroup limit, without reclaim assumptions."""
    total = natural(memory['host_total_bytes'], 'host total', positive=True)
    available = natural(memory['host_available_bytes'], 'host available')
    if available > total or memory['scope'] != 'visible cgroup v2 ancestors; host ancestors outside namespace are unobservable':
        raise ValueError('invalid memory observation scope or host availability')
    groups = memory['cgroups']
    if not groups or not isinstance(groups, list):
        raise ValueError('missing visible cgroup ancestry')
    paths = [row['path'] for row in groups]
    if (any(not isinstance(path, str) or not Path(path).is_absolute() for path in paths) or
            len(set(paths)) != len(paths)):
        raise ValueError('invalid or duplicate visible cgroup ancestry')
    if baseline is not None and paths != [row['path'] for row in baseline['cgroups']]:
        raise ValueError('visible cgroup ancestry changed')
    headroom = available
    for index, group in enumerate(groups):
        usage = natural(group['usage_bytes'], 'cgroup usage')
        limits = group['limits_bytes']
        if set(limits) != {'memory.max', 'memory.high'}:
            raise ValueError('missing cgroup memory limit')
        for limit in limits.values():
            if limit is not None:
                headroom = min(headroom, max(0, natural(limit, 'cgroup limit') - usage))
        for value in group['events'].values():
            natural(value, 'cgroup event')
        for counter in ('oom', 'oom_kill'):
            value = natural(group['events'][counter], counter)
            if baseline is not None and value != baseline['cgroups'][index]['events'][counter]:
                raise ValueError('cgroup OOM counter changed')
    if natural(memory['effective_headroom_bytes'], 'effective headroom') != headroom:
        raise ValueError('recorded effective headroom differs from raw memory observations')
    return headroom

def process_identity(member):
    for key in ('pid', 'pgrp', 'start_ticks'):
        natural(member[key], key, positive=True)
    for key in ('ppid', 'rss_bytes'):
        natural(member[key], key)
    if not isinstance(member['state'], str) or len(member['state']) != 1:
        raise ValueError('invalid sampled process state')
    return member['pid'], member['start_ticks']

def verify_resource_evidence(snapshot, attempt, receipt):
    """Check already hash-verified observations, not an unsampled peak claim.

    The final snapshot is checked for OOM/ancestry and arithmetic, but the
    runner's minimum includes admission and live samples only. Whole receipt
    time includes final hashing, so only recorded live times use the job cap.
    """
    for key in ('full_port_complete', 'proof_acceptance'):
        if receipt.get(key) is not False:
            raise ValueError('command receipt falsely claims proof acceptance')
    if receipt.get('scope') != 'command execution evidence only':
        raise ValueError('unexpected command acceptance scope')
    admission = snapshot.json(attempt / 'admission.json')
    final = snapshot.json(attempt / 'final-memory.json')
    minimum = memory_headroom(admission)
    cap, reserve = receipt['policy']['rss_cap_bytes'], receipt['policy']['reserve_bytes']
    if minimum < cap + reserve:
        raise ValueError('command admitted without required headroom')
    leader = receipt['leader']
    leader_identity = process_identity(leader)
    if leader['pgrp'] != leader['pid']:
        raise ValueError('invalid command process-group leader')
    elapsed = finite_seconds(receipt['elapsed_seconds'])
    peak, previous_time, count = 0, 0, 0
    for line in snapshot.lines(attempt / 'samples.jsonl'):
        sample = strict_json_loads(line)
        time = finite_seconds(sample['elapsed_seconds'])
        if time < previous_time or time > receipt['policy']['timeout_seconds'] or time > elapsed:
            raise ValueError('sampled elapsed time out of order or outside command cap')
        previous_time = time
        headroom = memory_headroom(sample['memory'], admission)
        minimum = min(minimum, headroom)
        members = sample['members']
        if not isinstance(members, list):
            raise ValueError('invalid sampled process-group members')
        identities = [process_identity(member) for member in members]
        if len({pid for pid, _ in identities}) != len(identities):
            raise ValueError('duplicate sampled process')
        for member, identity in zip(members, identities):
            if member['pgrp'] != leader['pid'] or (member['pid'] == leader['pid'] and identity != leader_identity):
                raise ValueError('sampled process escaped group or leader identity changed')
        rss = sum(member['rss_bytes'] for member in members)
        if headroom < reserve or rss > cap:
            raise ValueError('raw observation exceeds live resource policy')
        peak = max(peak, rss)
        count += 1
    memory_headroom(final, admission)
    if (natural(receipt['sampled_peak_group_rss_bytes'], 'peak RSS') != peak or
            natural(receipt['minimum_headroom_bytes'], 'minimum headroom') != minimum):
        raise ValueError('resource summary differs from raw observations')
    return count


def check_policy(receipt, seconds=None):
    expected={'timeout_seconds':receipt['policy']['timeout_seconds']if seconds is None else seconds,
              'rss_cap_bytes':2**30,'reserve_bytes':7*2**30,'sampling_seconds':0.1,
              'admission':'headroom >= RSS cap + reserve',
              'live':'headroom >= reserve; summed process-group RSS <= cap',
              'warning':'sampling is not an allocation reservation or hard cgroup limit'}
    for key in ('timeout_seconds','rss_cap_bytes','reserve_bytes'):
        natural(receipt['policy'][key], 'policy '+key, positive=True)
    require(type(receipt['policy']['sampling_seconds']) is float and math.isfinite(receipt['policy']['sampling_seconds']),
            'sampling interval must be a finite JSON float')
    require(same_json(receipt['policy'],expected),'exact resource policy differs')
    require(finite_seconds(expected['timeout_seconds'])>0,'nonpositive command cap')


def verify_command(snapshot,entry,expected=None,growing=None,build=None):
    attempt=Path(entry['attempt'])
    snapshot.tree(attempt)
    receipt=snapshot.json(attempt/'receipt.json',entry['receipt_sha256'])
    require(type(receipt['exit_code']) is int and receipt['exit_code']==0,'successful exit code must be integer zero')
    require(receipt['command'] and receipt['status']=='command_passed_not_proof_accepted' and
            receipt['failure'] is None,'command did not pass')
    for key in ('status','command','cwd','executable','runner_sha256','outputs'):
        require(same_json(entry[key],receipt[key]),'manifest/receipt differs: '+key)
    require(receipt['runner_sha256']==RUNNER_SHA,'changed command runner')
    require(mapping_sha(receipt['inputs'])==entry['inputs_sha256'],'receipt input-map hash differs')
    require(len(set(receipt['expected_outputs']))==len(receipt['expected_outputs']) and
            set(receipt['expected_outputs'])==set(receipt['outputs']) and
            not set(receipt['inputs'])&set(receipt['outputs']),'invalid command input/output partition')
    evidence=receipt['evidence_files']
    require(set(evidence)=={'request.json','admission.json','command.log','samples.jsonl','final-memory.json'},'wrong evidence file set')
    require(set(snapshot.trees[str(attempt)])==set(evidence)|{'receipt.json'},'unexpected evidence directory member')
    for name,digest in evidence.items():
        require(Path(name).name==name,'nonlocal evidence filename');snapshot.file(attempt/name,digest)
    request=snapshot.json(attempt/'request.json')
    keys={'command','cwd','executable','exit_code','expected_outputs','failure','full_port_complete','inputs','policy','proof_acceptance','runner_sha256','schema','scope','started_utc','status'}
    require(set(receipt)==keys|{'outputs','leader','elapsed_seconds','minimum_headroom_bytes','sampled_peak_group_rss_bytes',
        'children_peak_rss_kib','children_peak_scope','finished_utc','evidence_files'},'wrong successful receipt field set')
    require(set(entry)=={'label','attempt','status','receipt_sha256','command','cwd','executable','runner_sha256','inputs_sha256','outputs'},'wrong command manifest field set')
    require(receipt['children_peak_scope']=='Linux cumulative child rusage for this runner process','wrong child rusage scope')
    natural(receipt['children_peak_rss_kib'],'child rusage')
    started=datetime.datetime.fromisoformat(receipt['started_utc']);finished=datetime.datetime.fromisoformat(receipt['finished_utc'])
    require(started.utcoffset()==finished.utcoffset()==datetime.timedelta(0) and finished>=started,'invalid command UTC chronology')
    require(set(request)==keys and request['status']=='not_started' and request['exit_code'] is None and request['failure']is None,'wrong immutable request shape')
    for record in (request,receipt):
        require(type(record['schema']) is int and record['schema']==1,'runner schema must be integer one')
        for flag in ('full_port_complete','proof_acceptance'):
            require(record[flag] is False,'runner proof flags must be JSON false')
        check_policy(record)
    for key in keys-{'status','exit_code','failure'}:
        require(same_json(request[key],receipt[key]),'request/receipt mismatch: '+key)
    snapshot.bind(receipt['cwd']);snapshot.bind(receipt['command'][0])
    require(str(Path(receipt['command'][0]).resolve(strict=True))==receipt['executable']['path'],'wrapper executable identity mismatch')
    for field in ('inputs','outputs'):
        for path,digest in receipt[field].items():
            require(Path(path).is_absolute(),'relative artifact identity');snapshot.file(path,digest)
    snapshot.file(receipt['executable']['path'],receipt['executable']['sha256'])
    if growing is not None:require(receipt['inputs']==growing,'incomplete growing input chain')
    if expected is not None:
        require(entry['label']==expected['label'] and receipt['command']==expected['command'] and
                receipt['cwd']==str(build) and receipt['expected_outputs']==expected['outputs'],'wrong exact command recipe')
        underlying=expected['underlying_executable']
        _,canonical=snapshot.bind(underlying)
        require(str(canonical) in receipt['inputs'],'unbound underlying compiler/runtime executable')
        snapshot.file(underlying,receipt['inputs'][str(canonical)])
        # Exact env -i argv, pinned env/OCaml binaries and pinned compiler's -pp
        # command establish the configured chain; samples are not an exec trace.
        require(receipt['command'][:2]==['/usr/bin/env','-i'],'ambient environment permitted')
        check_policy(receipt,expected['seconds'])
    else:check_policy(receipt)
    count=verify_resource_evidence(snapshot,attempt,receipt)
    return receipt,count


def verify_chain(snapshot,result):
    generated={p for row in result['commands'] for p in row['outputs']}
    growing={p:h for p,h in result['inputs'].items()if p not in generated}
    receipts=[];samples=0
    require(result.get('full_port_complete')is False and result.get('port_proof_acceptance')is False and 'exception'not in result,'invalid accepted predecessor scope')
    for row in result['commands']:
        receipt,n=verify_command(snapshot,row,growing=growing)
        growing.update(receipt['outputs']);receipts.append(receipt);samples+=n
    require(growing==result['inputs'],'final inherited input chain differs')
    return receipts,samples


def predecessor(snapshot,data):
    """Recheck immutable accepted receipts/bytes, without importing old producers.

    Mathematical acceptance and old recipe interpretation are anchored to the
    root-approved actual242 milestone, completed8633 audit and independent raw
    audit. Their exact old result digests bind every old command receipt. This
    verifier independently checks the chain, requests, current input/output
    bytes, observed resources and complete trees; it does not reinterpret old
    producer Python or rerun its acceptance callbacks.
    """
    from hol_remaining100_contract_v1 import check_tool_identities
    check_tool_identities(snapshot,data)
    for path,digest in data['pin_paths'].items():snapshot.file(path,digest)
    static_build=Path(data['static32_build'])
    static=snapshot.json(static_build/'static32-result.json',data['pin_paths'][str(static_build/'static32-result.json')])
    require(static['status']=='fresh_static32_exact137_exports_and_state_extension_passed' and
            static['baseline_project_units_replayed_if_passed']==242,'wrong accepted static32 predecessor')
    require(next(e['command']for e in static['commands']if e['label']=='link')==data['prior_link_command'],'changed accepted prior link prefix')
    from hol_remaining100_contract_v1 import CLOUD
    milestone=snapshot.json(CLOUD/'hol-static32-actual-milestone-v1.json')
    strict=snapshot.json(CLOUD/'evidence/hol-static32-completed-audit-v1/report.json')
    peer=snapshot.json(CLOUD/'evidence/hol-static32-independent-actual-v1/review.json')
    require(milestone['fresh_mathematical_prefix']==242 and milestone['bounded_replay_acceptance']is True and
            milestone['full_port_complete']is False and strict['static32_result_sha256']==data['pin_paths'][str(static_build/'static32-result.json')] and
            strict['static32_ledger_sha256']==static['ledger_sha256'] and peer['blocking_findings']==[],'wrong bounded predecessor review chain')
    accepted=[];samples=0
    for item in data['ancestor_builds']:
        build=Path(item['build']);snapshot.tree(build)
        result=snapshot.json(item['result'],item['result_sha256'])
        ledger=build/(item['ledger_stem']+'-ledger.json')
        snapshot.file(ledger,result['core_ledger_sha256']if item['ledger_stem']=='core'else result['ledger_sha256'])
        receipts,n=verify_chain(snapshot,result);samples+=n
        initial=snapshot.json(build/'inputs.json')
        require(initial['commands']==[] and initial['status']in ('prepared','not_passed') and initial['inputs']==receipts[0]['inputs'],'changed inherited initial boundary')
        for key,value in initial.items():
            if key not in ('commands','status','inputs'):require(same_json(result[key],value),'inherited initial/final metadata differs')
        accepted.append((result,receipts))
    # Reject pre-existing unrecorded files in every compiler include root,
    # not only additions occurring during this observation interval.
    for item in data['ancestor_builds']:
        build=Path(item['build'])
        files={str(Path(p).relative_to(build))for p in static['inputs']if Path(p).is_relative_to(build)}
        files.update(('inputs.json',Path(item['result']).name,item['ledger_stem']+'-ledger.json'))
        members=set(files)
        for path in files:members.update(str(p)for p in Path(path).parents if str(p)!='.')
        require(set(snapshot.trees[str(build)])==members,'unrecorded inherited compiler-include member')
    prefix=Path(data['prefix'])
    # Historical static inputs are selective; a separate frozen complete frame
    # authenticates every current bin/lib path, kind, alias and installed hash.
    toolchain_inputs=toolchain.authenticate(snapshot,data)
    core=accepted[0][0]
    for path in [core['stdlib'],*core['package_dirs'].values()]:
        _,actual=snapshot.bind(path);require(prefix.resolve(strict=True)in actual.parents,'toolchain directory escapes prefix')
    return static,core,{'accepted_command_count':sum(len(x[1])for x in accepted),'resource_samples':samples,
        **toolchain.boundary(),'toolchain_frame_inputs':toolchain_inputs}
