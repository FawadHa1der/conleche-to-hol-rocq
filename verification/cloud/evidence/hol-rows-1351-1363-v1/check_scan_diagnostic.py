"""Reproduce the bounded Scan diagnostic against the independent frontend models.

Usage from the checkout root on an authenticated diagnostic command log:
python3 -B verification/cloud/.../check_scan_diagnostic.py <command.log>
No execution or replay credit.
"""
import hashlib
import json
from pathlib import Path
import sys

CLOUD = Path.cwd()/'verification/cloud'
HERE = Path(__file__).resolve().parent
FOCUS = CLOUD/'evidence/hol-rows-1351-1352-focus-v2'
sys.path[:0] = [str(FOCUS),str(HERE),str(CLOUD)]
import focus_scan as focus
import hol_knot_scan_segment as scan
import hol_knot_scan_value as nested
import hol_knot_tail_sources as tail
from hol_knot_types import _definitions
from hol_stage2_linux_audit_v1 import require

sys.setrecursionlimit(10000)


def check(lines, type_only=False):
    trial = focus.prepare()[2]
    before,after,proofs = focus.check_trace(lines,trial)
    type_summary = scan.types.verify_diagnostic(before,after,proofs,nested.verify_scan_value)
    result = dict(**focus.FLAGS,datatypes=type_summary,scope='diagnostic only')
    if type_only:
        return result
    previous,final,events = focus.check_scan(lines,trial)
    require(previous == after,'different datatype state')
    catalog = scan.semantic.root({})['ordered_units']
    head = catalog[1350]
    data = tail.base.read(tail.base.local(head['host_source']),head['host_source_sha256'],{})
    exports,decls,types = tail.bindings(head,*tail.base.source_text(data,'Scan'))
    require([r['name'] for r in exports] == trial['exports'] and [r['name'] for r in decls] == trial['declarations']
            and {r['name']:r['head'] for r in decls if r['kind']=='new_recursive_definition'} == trial['recursive']
            and [n for row in types for n in row['witnesses']] == trial['witnesses'][:8], 'wrong source plan')
    primitives = final['terms']['DEFINITION'][:134]
    rhs = _definitions(primitives,final['constants'])
    require(list(rhs) == [row['head'] for row in decls[::-1]], 'changed declaration order')
    rows = list(reversed(events))

    def peek():
        return rows[-1][0] if rows else None

    def take(*fields,extra=0):
        row = rows.pop()
        require(row[:len(fields)] == list(fields) and len(row) == len(fields)+extra,
                'unexpected diagnostic event '+str(fields[:2]))
        return row[len(fields):]

    renamings = []
    for key,entries in [('EXPORT',exports),('DECLARATION',decls)]:
        for row in entries:
            _,actual = scan.terms.pair(take,peek,'SCAN_',key,row,final,renamings)
            if key == 'DECLARATION':
                scan.terms.check(row,actual,rhs,final)
    for name in trial['witnesses'][:8]:
        take('SCAN_WITNESS',name,'0','0',proofs[name])
    take('SCAN_COMPLETE')
    require(not rows,'extra diagnostic events')
    result.update(renamings={r['name']:r['mapping'] for r in renamings},closed_exports=len(exports),
                  declarations=len(decls),recursive=len(trial['recursive']),
                  paired=sorted(set(rhs)&scan.terms.PAIRED.keys()))
    return result


if __name__ == '__main__':
    require(len(sys.argv) == 2 or len(sys.argv) == 3 and sys.argv[2] == '--types-only', 'wrong arguments')
    source = Path(sys.argv[1])
    data = source.read_bytes()
    result = check(data.decode().splitlines(),len(sys.argv)==3)
    print(json.dumps(dict(result,log_sha256=hashlib.sha256(data).hexdigest()),indent=2,sort_keys=True))
