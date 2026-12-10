"""Independent finite integer/list checks, never Rocq/AguaL execution."""
from pathlib import Path
import builtins
import contextlib
import hashlib
import io
import json
import os
import socket
import subprocess
import sys
from unittest.mock import patch

R = Path('/workspace/conleche-to-hol-rocq')
HERE = R / 'verification/cloud/evidence/name-promotion-f9-scratch-reset-physical-laws-independent-v1'
AUTHOR = R / 'verification/cloud/evidence/name-promotion-f9-scratch-reset-physical-laws-source-v1'
raw = (AUTHOR / 'pure_fixtures.py').read_bytes()
assert hashlib.sha256(raw).hexdigest() == '3834d35a31c6c52ce850c420523eda9473c9686252ee7192ca21e157a357e553'
expected = json.loads((AUTHOR / 'fixture-results.json').read_bytes())
DENIED, CASES = [], []
active = False

def deny(*args, **kwargs):
    DENIED.append('patched prohibited operation')
    raise AssertionError('Pure fixture attempted I/O or external observation')

def audit(event, args):
    if active and (event == 'open' or event.startswith(('os.', 'subprocess.', 'socket.'))):
        DENIED.append(event)
        raise AssertionError('Pure fixture audit guard: ' + event)

sys.addaudithook(audit)

@contextlib.contextmanager
def pure():
    global active
    with contextlib.ExitStack() as stack:
        for owner, name in [(builtins, 'open'), (io, 'open'), (os, 'getenv'), (os, 'system'),
                            (os, 'listdir'), (os, 'scandir'), (os, 'stat'), (os, 'lstat'),
                            (subprocess, 'Popen'), (socket, 'socket')]:
            stack.enter_context(patch.object(owner, name, deny))
        stack.enter_context(patch.object(os, 'environ', None))
        active = True
        try: yield
        finally: active = False

M, E, L, P = 1 << 64, 1 << 32, 1 << 62, 1 << 40
SLOTS = (3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 26, 28, 30, 32, 34, 36, 38, 40)
COUNTS = (3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 27, 29, 31, 33, 35, 37, 39, 41)
NAMES = {34: (33, 1), 36: (35, 4), 38: (37, 2)}

def check(name, assertion, probes=1, kind='positive'):
    assert assertion, name
    CASES.append({'case': name, 'passed': True, 'finite_probes': probes, 'kind': kind})

def decode(value, base):
    return 0 if value <= base else (value-base) % M

def load(memory, array, index):
    row = memory.get(array, ())
    return row[index % M] if index % M < len(row) else 0

def put(memory, array, index, value):
    out = dict(memory)
    row = list(memory.get(array, ()))
    if index % M < len(row): row[index % M] = value % M
    out[array] = tuple(row)
    return out

def clear(memory, array):
    count = (load(memory, array, 0)+8) % M
    cursor = (load(memory, array, 1)+2) % M
    assert count//4 < 20, 'finite fixture limit, not a theorem hypothesis'
    out = memory
    for block in range(count//4):
        for delta in range(8): out = put(out, array, cursor+8*block+delta, 0)
    return out

def top_memory(memory, flag):
    saved = memory
    old = load(memory, (1, False), 0)
    if old >> 40 == 0: saved = put(saved, (62, False), 0, old)
    return put(saved, (1, False), 0, P if flag else load(saved, (62, False), 0))

def top_checked(memory, flag):
    # Literal checked assignment/store/load order of scratchTop, for fixtures.
    if not memory.get((1, False), ()): return None, 'initial_CTL_load'
    old = load(memory, (1, False), 0)
    out = memory
    if old >> 40 == 0:
        if not out.get((62, False), ()): return None, 'saved_PT0_store'
        out = put(out, (62, False), 0, old)
    if flag == 0 and not out.get((62, False), ()): return None, 'restored_PT0_load'
    value = P if flag else load(out, (62, False), 0)
    if not out.get((1, False), ()): return None, 'final_CTL_store'
    return put(out, (1, False), 0, value), None

def reset(memory, flag):
    out = memory
    if load(out, (1, False), 62) >= L:
        for array in SLOTS: out = clear(out, (array, True))
        out = put(out, (1, False), 62, 0)
    out = put(out, (1, False), 62, load(out, (1, False), 62)+E)
    out = put(out, (1, False), 1, flag)
    for count in COUNTS: out = put(out, (1, False), count, 0)
    return top_memory(out, flag)

def live(top, saved, offset, length):
    return offset+length <= top and (top<P or offset>=P or offset+length<=saved)

def pool_ok(top, saved, low_len, high_len, ctl_len=1):
    capacity = 2*P-1 if low_len<P and high_len<P else M
    pool_length = high_len if (top//P)&1 else low_len
    return (ctl_len>0 and capacity<(1<<63) and top<=capacity and
            (top<P or saved<=low_len) and top%P<=pool_length)

with pure():
    ns = {'__name__': 'independently_reproduced_author_transcription'}
    exec(compile(raw, 'retained author finite fixtures', 'exec'), ns)
    reproduced = ns['run_checks']()
    check('all174_author_transcription_cases_reproduced_exactly', reproduced == expected and reproduced['passed'] == 174, 174)
    for base in (0, 1, E-1, L-E, L-1):
        for cap in (0, 1, 1<<26, 1<<30):
            values = sorted({0, max(0, base-1), base, min(M-1, base+cap), min(M-1, base+cap+1), M-1})
            eligible = [v for v in values if decode(v, base)<=cap]
            check(f'raw_bound_and_ordinary_free:{base}:{cap}',
                  all(v<=base+cap and decode(v,(base+E)%M)==0 for v in eligible), len(eligible))
    check('without_base_limit_word_wrap_breaks_ordinary_rule',
          decode(M-E+1, M-E)==1 and decode(M-E+1, 0)!=0, kind='counterexample')
    check('without_capacity_bound_epoch_does_not_free_all_slots',
          decode(E+1, 0)==E+1 and decode(E+1, E)==1, kind='counterexample')
    check('stale_raw_values_below_base_need_not_be_zero', decode(37,100)==0 and 37!=0)
    for count in (8,16,24):
        for offset in (0,1,7,16):
            start, end = offset+2, offset+2+2*count
            words = (count-8, offset) + tuple(99+i for i in range(end+3-2))
            before = {(34,True):words,(34,False):(5,6),(99,True):(7,)}
            after = clear(before,(34,True))
            expect = tuple(0 if start<=i<end else v for i,v in enumerate(words))
            check(f'one_block_exact_interval:{count}:{offset}', after[(34,True)]==expect and
                  after[(34,False)]==before[(34,False)] and after[(99,True)]==before[(99,True)], len(words))
    bad = {(3,True): ((6-8)%M,0) + (91,)*12}
    after = clear(bad,(3,True))
    check('nonlayout_count6_does_not_justify_full_2count_zero_interval',
          after[(3,True)][2:10]==(0,)*8 and after[(3,True)][10:]==(91,)*4, kind='counterexample')
    for top in (0,1,9,P-1,P,P+1,2*P-1):
        for saved in (0,1,9,P-1):
            low_len = max(9, saved, top if top<P else 0)
            high_len = max(9, top%P)
            if pool_ok(top,saved,low_len,high_len):
                q = top if top<P else saved
                tested = 0
                all_ok = q<=low_len and q<P
                for off in (0,1,8,9,P-1,P):
                    for size in (0,1,9,P-1):
                        if off<P and live(top,saved,off,size):
                            tested += 1
                            all_ok &= off+size<=q and live(q,q,off,size)
                check(f'persistent_frontier_under_full_PoolOK:{top}:{saved}', all_ok, tested)
    witness = {(1,False):(0,), (62,False):(), (0,False):(), (0,True):()}
    check('exact_PoolOK_witness_checks_all_five_clauses', pool_ok(0,0,0,0) and not witness[(62,False)])
    check('PoolOK_witness_is_not_successful_zero_top_execution', top_checked(witness,0)==(None,'saved_PT0_store'), kind='counterexample')
    for ctl_size in (0,1):
        for pt_size in (0,1):
            for top in (0,9,P,P+9):
                memory = {(1,False):(top,)*ctl_size, (62,False):(5,)*pt_size}
                for flag in (0,1,M-1):
                    actual, error = top_checked(memory,flag)
                    check(f'checked_top_PT0_guard:{ctl_size}:{pt_size}:{top}:{flag}',
                          actual is None or (actual==top_memory(memory,flag) and (flag!=0 or pt_size==1)))
    high_without_pt = {(1,False):(P+9,), (62,False):()}
    check('PT0_access_is_not_claimed_for_nonzero_high_top', top_checked(high_without_pt,1)[0] is not None)
    absent_pt = {(1,False):(9,), (62,False):()}
    check('missing_PT0_invalidates_unguarded_pure_restored_frontier',
          load(top_memory(absent_pt,0),(1,False),0)==0 and 0!=9, kind='counterexample')
    check('old_scratch_lifetime_is_not_preserved', live(P+9,5,P,1) and not live(5,5,P,1), kind='counterexample')
    check('persistent_offset_hypothesis_is_essential', live(P+9,5,P,1) and P>=P, kind='counterexample')
    for epoch in (0,L-1,L,L+E-1):
        for top in (9,P+9):
            for flag in (0,1):
                ctl = list(range(63)); ctl[0],ctl[62]=top,epoch
                before = {(1,False):tuple(ctl),(62,False):(5,), (0,False):tuple(range(20)),
                          (0,True):tuple(range(30)), (88,True):(3,4)}
                for array in SLOTS:
                    n = 8 if array in NAMES else (0,4,6,12)[array%4]
                    offset = 5 if array==36 else 0
                    xs = [(n-8)%M,offset]+[17]*(offset+2*n)
                    if array in NAMES:
                        for j in range(n): xs[offset+2+2*j] = epoch+j
                    before[(array,True)] = tuple(xs)
                    before[(array,False)] = (3,4,5)
                for record,width in NAMES.values():
                    for tier in (False,True): before[(record,tier)] = tuple(range(width*4))
                after = reset(before,flag)
                external = [a for a in before if a not in {(1,False),(62,False)} and a not in {(s,True)for s in SLOTS}]
                name_free = all(decode(after[(a,True)][load(after,(a,True),1)+2+2*j], load(after,(1,False),62))==0
                                for a in NAMES for j in range(8))
                check(f'full_transcription_frames_with_other_nonlayouts:{epoch}:{top}:{flag}',
                      all(after[a]==before[a]for a in external) and name_free and
                      all(load(after,(1,False),c)==load(before,(1,False),c)for c in NAMES) and
                      all(load(after,(1,False),c)==0 for c in COUNTS) and
                      all(len(after[a])==len(before[a])for a in before), len(external)+len(COUNTS)+3)
    before = {(1,False):tuple(range(63)),(33,False):(1,2)}
    changed = put(before,(1,False),34,999)
    check('arbitrary_ScratchFrame_cannot_preserve_persistent_CTL_counts',
          len(before[(1,False)])==len(changed[(1,False)]) and before[(33,False)]==changed[(33,False)] and
          load(before,(1,False),34)!=load(changed,(1,False),34), kind='counterexample')
    check('pure_guard_no_prohibited_operations', DENIED==[])

assert (AUTHOR / 'pure_fixtures.py').read_bytes() == raw
with (HERE/'author-fixture-reproduction.json').open('x') as f:
    json.dump(reproduced,f,indent=2,sort_keys=True);f.write('\n')
result = {'schema':'f9_physical_laws_independent_pure_models_v1', 'case_groups':len(CASES),
          'passed_groups':len(CASES), 'counterexample_groups':sum(c['kind']=='counterexample'for c in CASES),
          'cases':CASES, 'guarded_operation_attempts':DENIED,
          'scope':'Finite independent Python integer/list transcriptions only; includes author174 exact reproduction, not Rocq/AguaL interpreter execution.',
          'compiler_kernel_or_original_artifact_access':False, 'execution_authorization':False,
          'proof_acceptance':False, 'full_port_complete':False}
with (HERE/'independent-model-results.json').open('x') as f:
    json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({k:v for k,v in result.items()if k!='cases'},sort_keys=True))
