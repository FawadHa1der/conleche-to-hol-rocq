#!/usr/bin/env python3
"""Reproduce the exclusions in AguaLInstallDataFrame.v from the Linux source chunks.

The diagnostic checks literal syntax only. The Rocq proofs of arrayProgramSafeb
and call_array_preserved remain required for memory preservation.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[2]
PLAN = ROOT / 'verification/cloud/evidence/agua-elf-print-request-v1/plan.json'
EXPECTED = ['intern_all_pins','install_decl_step','and_pin_ok','tbl_cnt',
            'flush_caches','scratch_enter','iw_reset']
WRITE = re.compile(r'AguaL\.(?:St64T?|St32T|Copy(?:64|8W) \(AguaL\.(?:Tier|Plain)) (\d+)%nat\b')
OPS = re.compile(r'AguaL\.(?:St64T?|St32T|Copy64|Copy8W)\b')
CALL = re.compile(r'AguaL\.Call \[[^\]]*\] "([^"]+)"')


def check(b, message):
    if not b:
        raise ValueError(message)


def pinned(modules, name):
    row = modules[name]
    data = (ROOT / row['path']).read_bytes()
    check(hashlib.sha256(data).hexdigest() == row['sha256'], 'source hash: ' + name)
    return data.decode()


def footprint(body):
    writes = WRITE.findall(body)
    callees = CALL.findall(body)
    check(len(writes) == len(OPS.findall(body)), 'unparsed store or copy')
    check(len(callees) == len(re.findall(r'AguaL\.Call\b',body)), 'unparsed call')
    return set(map(int,writes)), set(callees)


def graph(modules):
    program = pinned(modules,'AguaCheckerSourceProgram')
    parts = re.findall(r'AguaCheckerSourceChunk(\d+)\b',program)
    check(parts == [f'{i:03d}' for i in range(57)], 'unexpected chunk order')
    calls, writes = {}, {}
    for part in parts:
        text = pinned(modules,'AguaCheckerSourcePart' + part)
        names = re.findall(r'\("([^"]+)",(AguaCheckerSourceFn\d+)\)',text)
        bodies = re.findall(r'Definition (AguaCheckerSourceFn\d+) : (.*?)\.\n',text,re.S)
        check([f for _,f in names] == [f for f,_ in bodies], 'function order: ' + part)
        for (name,_), (_,body) in zip(names,bodies):
            check(name not in calls, 'duplicate: ' + name)
            writes[name], calls[name] = footprint(body)
    check(len(calls)==1819 and set.union(*calls.values()) <= calls.keys(), 'invalid checker graph')
    return writes, calls


def closure(index, writes, calls):
    direct = {n for n,s in writes.items() if index in s}
    excluded = direct.copy()
    while True:
        extra = {n for n,s in calls.items() if excluded & s} - excluded
        if not extra:
            return sorted(direct), sorted(excluded)
        excluded.update(extra)


def check_list(text, pattern, expected):
    found = re.findall(pattern,text,re.S)
    check(len(found)==1 and re.findall(r'"([^"]+)"',found[0]) == expected,
          'exclusion or selection mismatch: ' + pattern)


def inspect(draft):
    modules = json.loads(PLAN.read_bytes())['modules']
    writes,calls = graph(modules)
    report = {'functions':len(calls), 'selected':EXPECTED, 'proof_job_run':False,
              'proof_acceptance':False,'full_port_complete':False}
    text = draft.read_text()
    check_list(text, r'forallb allowed \[([^\]]+)\]', EXPECTED)
    for n,src,name in [(67,pinned(modules,'AguaLInstallationCount'),'writers'),
                       (68,text,'dlpWriters')]:
        direct,excluded = closure(n,writes,calls)
        check_list(src,rf'Definition {name} :=\s*\[([^\]]+)\]',excluded)
        check(set(EXPECTED) <= calls.keys()-set(excluded),'unsafe target')
        report[str(n)]={'direct':direct,'excluded':excluded}
    return report


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--draft',type=Path,default=ROOT/'rocq/AguaLInstallDataFrame.v')
    args=parser.parse_args()
    print(json.dumps(inspect(args.draft),indent=2,sort_keys=True))
