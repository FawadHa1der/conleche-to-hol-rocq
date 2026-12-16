"""Check the exact local read, region and realloc kernel command and original compiler inputs."""
from pathlib import Path
import json
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1]))
from rocq_incremental import Origins, fresh, need, policies, resource_contract, sha, validate_plan
from rocq_plan_delta import unpack
from rocq_reuse_forecast import inventory

native = Path('/workspace/.proof-native')
build = native / here.name
prefix = native / 'opam/conleche-linux'
origin = native / 'x64-main-read-local-v3'


def read(p):
    return json.loads(p.read_bytes())


launch = read(here / 'launch-tool-return.json')
terminal = read(here / 'terminal-tool-return.json')
need(launch['result']['session_id'] == terminal['arguments']['session_id'] and
     terminal['result']['exit_code'] == 0, 'terminal outcome')
plan, pins = unpack((here.parent / 'agua-elf-request-rows-v1/plan.json').read_bytes(),
                    read(here / 'delta.json'))
for n, raw in [('plan', plan), ('pins', pins)]:
    for folder in (build, origin):
        need(raw == (folder / ('source-' + n + '.json')).read_bytes(), 'plan mismatch')
order, modules, targets = validate_plan(json.loads(plan), json.loads(pins))
need(targets == ['X64MainGrowWitness', 'X64MainRegionChain', 'X64MainReadChain']
     and len(order) == 506 and sum(len(m['imports']) for m in modules.values()) == 6788, 'selection')
r = read(build / 'result.json')
identity = read(build / 'identity.json')
need(r['status'] == 'recursive_kernel_checked_not_correspondence_accepted' and
     r['recursive_kernel_checked'] is True and not r['compile_only'] and not r['partial_certificate_issued']
     and not r['failed_modules'] and not r['blocked_modules'] and not r['compiled_modules']
     and sorted(r['reused_modules']) == sorted(order), 'kernel result')
tools, libs, runtime = inventory(prefix)
need(identity['tool_sha256'] == tools and identity['library_sha256'] == libs and
     identity['runtime'] == runtime and identity['profile'] == 'agua' and
     identity['resource_contract'] == resource_contract('agua'), 'environment')
need(identity['origins'] == [{'path': str(origin), 'identity_sha256': sha(origin / 'identity.json')}],
     'different origin')
refs = Origins([origin], tools, libs, runtime)
files = {str(build / n): sha(build / n) for n in ('source-plan.json', 'source-pins.json', 'identity.json')}
files.update(identity['helper_snapshots'])
for name in order:
    src = modules[name]
    marker = read(build / 'compiled' / (name + '.json'))
    initial = refs.module(origin, name)
    need(initial and initial['origin_marker'] == marker['origin_marker'] and
         initial['original_compile_receipt'] == marker['original_compile_receipt'] and
         marker['kind'] == 'reused_successful_linux_compile', 'compiler lineage ' + name)
    need(sha(here.parents[3] / src['path']) == marker['source_sha256'] == src['sha256'], 'source ' + name)
    need(marker['object_sha256'] == initial['object_sha256'], 'object ' + name)
    files[str(build / (name + '.v'))] = src['sha256']
    files[str(build / (name + '.vo'))] = initial['object_sha256']
refs.recheck()
need(len(files) == 1019 and all(sha(p) == h for p,h in files.items()), 'kernel input files')
ref = r['kernel_receipt']
need(len(r['commands']) == 6 and r['commands'][-1] == ref, 'command sequence')
cmd = [str(prefix / 'bin/coqchk'), '-silent', '-o', '-R', '.', 'ConLeche']
cmd.extend('ConLeche.' + t for t in targets)
attempt = fresh.checked_receipt(ref, cmd, build, map(Path, files), [], tools['coqchk'])
receipt = read(attempt / 'receipt.json')
request = read(attempt / 'request.json')
need(receipt['inputs'] == files and all(receipt[k] == v for k,v in request.items()
     if k not in ('status','exit_code')), 'request differs')
fresh.verify_policy(receipt, policies('agua'))
for doc in (receipt, r, identity):
    need(doc['full_port_complete'] is False and doc['proof_acceptance'] is False, 'flags')
log = (attempt / 'command.log').read_text()
need(fresh.kernel_summary(log) == r['assumption_categories'], 'kernel summary')
peak, previous = 0, -1
with (attempt / 'samples.jsonl').open('rb') as stream:
    for count, line in enumerate(stream, 1):
        s = json.loads(line)
        member, = s['members']
        need(all(member[k] == receipt['leader'][k] for k in ('pid','ppid','start_ticks')), 'process')
        peak = max(peak, member['rss_bytes'])
        need(previous < s['elapsed_seconds'], 'clock')
        previous = s['elapsed_seconds']
need(0 < previous <= receipt['elapsed_seconds'] and peak == receipt['sampled_peak_group_rss_bytes'], 'resources')
print(len(order), 'modules,', len(targets), 'targets,', len(files), 'kernel inputs')
print(len(refs.hashes), 'compiler origin files')
print(count, 'samples,', receipt['elapsed_seconds'], 'seconds,', peak, 'peak RSS in bytes')
print('Receipt', sha(attempt / 'receipt.json'))
print(r['assumption_categories'])
print('full_port_complete=false')
