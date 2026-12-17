#!/usr/bin/env python3
"""Independent component review of the 111-166 production replay.

Run at the source revision of the build, after hol_knot_extension.py --check
has written checked-replay.json. This script never launches a proof command.
It independently compares the source, protocol and receipts, reusing the
typed kernel-term decoder and the registration and finite-set validators.
"""
from collections import Counter, deque
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import tarfile

sys.dont_write_bytecode = True
sys.setrecursionlimit(10000)
HERE = Path(__file__).resolve().parent
CLOUD = (HERE.parents[1] if HERE.parent.name == 'evidence'
         else Path('/workspace/conleche-to-hol-rocq/verification/cloud'))
sys.path.insert(0, str(CLOUD))
import driver_exit
import hol_knot_extension as ext
from replay_hol_knot import terms, final_state, require, rename, recursive_body
from hol_knot_extension import knot, sets

NATIVE = Path('/workspace/.proof-native')
NAME = HERE.name if HERE.parent.name == 'evidence' else 'hol-rows-111-166-v8'
EVIDENCE = CLOUD / 'evidence' / NAME
BUILD = NATIVE / NAME
PRIOR = NATIVE / 'hol-linux-knot-65-110-v9'
OLD = CLOUD / 'evidence' / PRIOR.name / 'component-review.json'
OLD_HASH = 'd775b322fe72868d198c58700c7a61222982f52baf2eb07344ab9caf8e6f1cd1'
OLD_RESULT = 'a3eb0eed1d24e52fc251588e99aacf10ea75001143276c0e506bf526ea64efd9'
# The independently predicted plan is v5 with only the 153 staged digest
# changed to fa92de96... for the two parentheses around the branch tactic.
PLAN_HASH = '489e8ef9109db36edfd5f2140e4e61c1513efd91688bfea9d6e6d8daf9153dfe'
LABEL_HASH = '75c7e5f46eb08abcb942fc09c8764de0eada8fdd5022a9b3131c3608e5a1b808'
DRIVER_HASH = 'd0d3ce20c49fa1c2805443daaaf0118ef6aaf0e8fb86639a822080b11ade0216'
MULTI_HASH = 'd1d301fe68133b031a5d312072d5728108dca04e9ce73909769d652b058162f0'
OPEN_SITE_HASH = 'b401a42ec6831831327c2d13b683951fdc6ffa97ccc7c9d3e5d587ff09870623'
OBSERVER_HASH = '0fb35c187fdb97ae18084044e0ed7455533813dbdf8e9f97ee2252014f7d0b6d'
V7_DIAG = '72b8012600c3555af39c8436b278fcbff85dad3651f4be7bb17051cba10b59cb'
V7_RESULT = '59ef74d1c22128cb544c2eae758c761d96997946e92591d1950f89cf987ad187'
V7_ARCHIVE = '8f240672721ea707f956e069f3bc5f02823054c8df87e22d94836717bbb73ad9'
V7_TRACE = 'a018602b472c34f12aff51873f296839b5c4bed9d266dd8fc6c64fba746717a0'
V7_PAIRS = '73b7f0641e4b39aefeaabbea1e975d091afee7b44f592a695abc3ff204f17d87'
V7_TERMS = 'f0c4104fb5f858d6a6f035e86ab497d30b31748c5c6fed57f2cff8d4da9456bc'
MULTI = {
    43: ('Source_cached_iota_inputs.SOURCE_BULK_RESIDUAL_HEAD','source_bulkResidualHead',3,2),
    106: ('Source_bool_dag_memo.SOURCE_BOOL_MEMO_INSERT','source_boolMemoInsert',5,3),
    113: ('Source_bool_dag_memo.SOURCE_GUARD_SEQUENCE','source_guardSequence',3,2),
}
# Exact hashes of the 320 export and first 16 declaration theorem encodings
# in the closed v6 log, before its first unsupported open declaration.
V6_MATCHES = 'b5ab782021c4dad647b19a5d1a91f8e1b08ca65ed845d03a150e2a62fbfd4a57'
SUPPORT = ['Hol_set_before', 'Hol_knot_sets', 'Hol_set_audit', 'Hol_knot_cache_arithmetic']
AUDITOR, TERMINAL = 'Native_next_export_audit', 'Native_next_end'
COUNTS = {'KNOT': (3,2141,34,79,2293), 'AFTER_SETS': (3,2168,34,79,2320),
          'NEXT': (3,2334,34,82,2492)}
TYPES = dict.fromkeys(['source_cached_whnf_step','source_split_kind','source_split_group'], 0)
QUOTED = knot.sources.QUOTED


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def read(path, expected=None):
    data = path.read_bytes()
    require(not path.is_symlink() and (expected is None or digest(data) == expected),
            'wrong evidence ' + str(path))
    return json.loads(data)


def flags(*records):
    for entry in records:
        require(entry['full_port_complete'] is False and entry['proof_acceptance'] is False,
                'unexpected acceptance or completion')


def proofs(data):
    """Remove exactly the comma-to-closing-parenthesis tactic spans."""
    fixed, spans, pos = [], {}, 0
    for q in QUOTED.finditer(data.decode('ascii')):
        if not q[2].startswith('prove'):
            continue
        a = q.end()
        b = data.index(b';;', a)
        require(a > pos and data[a:a+1] == b',' and data[b-1:b] == b')' and q[1] not in spans,
                'ambiguous proof ' + q[1])
        fixed.append(data[pos:a+1])
        spans[q[1]] = data[a+1:b-1]
        pos = b-1
    return fixed+[data[pos:]], spans


def source_review(plan, read_staged):
    """Reverse only recorded token spaces, then check every changed tactic."""
    rows = plan['ordered_sources']
    require([r['order'] for r in rows] == list(range(111,167)), 'wrong source range')
    sources = [r['unit'] for r in rows]
    require(len(set(sources)) == 56, 'repeated unit')
    totals = Counter()
    for table, key, count, repairs in [('expected_exact_exports','expected_exports',320,7),
                                       ('expected_exact_declaration_bindings','declaration_bindings',154,38)]:
        entries = plan[table]
        roster = [n for r in rows for n in r[key]]
        require(len(entries) == len(set(roster)) == count and [x['name'] for x in entries] == roster,
                'wrong coverage ' + table)
        require(sum('historical_quotation' in x for x in entries) == repairs, 'wrong corrected quotations')
        for item in entries:
            q = item['quotation']
            require(digest(q.encode()) == item['quotation_sha256'], 'changed observer quote')
            if 'historical_quotation' in item:
                old = item['historical_quotation']
                require(digest(old.encode()) == item['historical_quotation_sha256'] and
                        q == old.replace('| _->','| _ ->').replace('| ELam A body,_->','| ELam A body,_ ->')
                                .replace(')->~(',')-> ~(').replace('.~','. ~'), 'unexpected lexer repair')
                totals['observer_spaces'] += len(q)-len(old)
    quotes = {x['name']: x for key in ('expected_exact_exports','expected_exact_declaration_bindings')
              for x in plan[key]}
    for r in rows:
        u, spec = r['unit'], r['source']
        original = knot.sources.local(spec['path']).read_bytes()
        staged = read_staged(u.lower()+'.ml')
        require(digest(original) == spec['historical_sha256'] == spec['sha256']
                and digest(staged) == spec.get('staged_sha256', spec['sha256']), 'wrong source ' + u)
        array, = r['original_export_arrays']
        require(array['textual_name_value_identity'] and [u+'.'+n for n in array['named_exports']]
                == r['expected_exports'], 'wrong export list ' + u)
        expected_types = [t for t in plan['expected_type_bindings'] if t['unit'] == u]
        require(r['type_bindings'] == [t['name'] for t in expected_types]
                and knot.sources.DATATYPE.findall(staged.decode('ascii')) ==
                [(t['name']+'_INDUCT',t['name']+'_RECURSION',t['quotation']) for t in expected_types],
                'wrong datatype quotation ' + u)
        for data, historical in ((original,True),(staged,False)):
            seen = []
            for q in QUOTED.finditer(data.decode('ascii')):
                name = u+'.'+q[1]
                row = quotes[name]
                expected = row.get('historical_quotation', row['quotation']) if historical else row['quotation']
                require(q[3] == expected and q[1] == row['local_name']
                        and (q[2].startswith('prove') if name in r['expected_exports']
                             else q[2].split()[0] == row['kind']), 'wrong quoted binding ' + name)
                seen.append(name)
            require(Counter(seen) == Counter(r['expected_exports'] + r['declaration_bindings']),
                    'missing declaration or proof ' + u)
        # Dot and arrow edits occurred after the wildcard pass. Undo in reverse.
        data = staged
        for field, token in (('dot_insertion',b'.'), ('negation_insertion',b'->')):
            if field in spec:
                i = spec[field]
                require(data[i-len(token):i+2] == token + b' ~', 'wrong negation position')
                data = data[:i]+data[i+1:]
                totals[field] += 1
        for i in reversed(spec.get('wildcard_insertions',[])):
            require(data[i-1:i+3] == b'_ ->', 'wrong wildcard position')
            data = data[:i]+data[i+1:]
            totals['wildcards'] += 1
        if 'tactic_sha256' in spec:
            require(digest(data) == spec['tactic_sha256'], 'wrong pre-lexer source ' + u)
            totals['lexer_files'] += 1
        old, before = proofs(original)
        new, after = proofs(data)
        require(old == new and list(before) == list(after), 'non-tactic source change ' + u)
        totals['changed_proofs'] += sum(before[k] != after[k] for k in before)
        if u in ext.STAGED_TACTICS:
            expected, edits = ext.STAGED_TACTICS[u]
            totals['edited_files'] += 1
            totals['edits'] += len(edits)
            require(digest(data) == expected, 'wrong tactic digest ' + u)
            for changed, archived in reversed(edits):
                require(changed and archived and data.count(changed) == 1, 'non-unique inverse ' + u)
                data = data.replace(changed, archived)
        require(data == original, 'non-reversible source ' + u)
    require(totals == dict(wildcards=61, negation_insertion=1, dot_insertion=6,
                           observer_spaces=66, lexer_files=23, edited_files=45,
                           edits=201, changed_proofs=197), 'wrong source totals ' + str(totals))
    return sources, dict(totals)

def controls(plan, prior, units, build, result):
    """Bind the exact support, bootstrap and both closing initializers."""
    finite = plan['finite_sets']
    bootstrap = ext.BOOT
    first = ext.checked_bytes(PRIOR/bootstrap, prior['inputs'][str(PRIOR/bootstrap)])
    require(digest(ext.multi_types.render(plan)) == OBSERVER_HASH, 'changed polymorphic observer')
    expected = {
        bootstrap: digest(first + ext.continuation(units)),
        'hol_set_before.ml': digest(sets.BEFORE),
        'hol_knot_sets.ml': finite['source_sha256'],
        'hol_set_audit.ml': digest(sets.render(finite)),
        'hol_knot_cache_arithmetic.ml': ext.PINS[ext.CACHE],
        AUDITOR.lower()+'.ml': OBSERVER_HASH,
        TERMINAL.lower()+'.ml': digest(b'let () = print_endline "NEXT_END"\n'),
    }
    for name, h in expected.items():
        require(h == sha(build/name) == result['inputs'][str(build/name)], 'wrong support unit ' + name)
    products = [str(build/(base+suffix)) for base in [Path(bootstrap).stem]+[u.lower() for u in units]
                for suffix in ('.cmi','.cmo')] + [str(build/'stage2-baseline.byte')]
    require(Counter(products) == Counter(p for j in result['commands'] for p in j['outputs']),
            'unexpected compilation or link products')


def evidence():
    previous = read(OLD, OLD_HASH)
    prior = read(PRIOR/'knot-result.json', OLD_RESULT)
    checked_old = read(OLD.with_name('checked-replay.json'), previous['review_sha256'])
    require(previous['component_replay_accepted'] is True and checked_old['audit_reproduced'] is True
            and previous['mathematical_prefix_after'] == 451 and previous['registered_units_after'] == 548
            and previous['result_sha256'] == checked_old['result_sha256'] == OLD_RESULT,
            'wrong reviewed predecessor')
    old_log = Path(prior['commands'][-1]['attempt'])/'command.log'
    require(sha(old_log) == checked_old['runtime_log_sha256'], 'wrong predecessor log')
    checked = read(EVIDENCE/'checked-replay.json')
    require(checked['audit_reproduced'] is True and checked['plan_sha256'] == PLAN_HASH
            and checked['knot110_result_sha256'] == OLD_RESULT, 'wrong independent replay check')
    plan = read(BUILD/'knot-plan.json', PLAN_HASH)
    result = read(BUILD/'knot-result.json', checked['result_sha256'])
    audit = read(BUILD/'knot-audit.json', checked['audit_sha256'])
    flags(previous, prior, checked_old, checked, result, audit, plan, plan['finite_sets'], audit['finite_sets'])
    require(result['status'] == 'knot_mathematical_replay_passed_pending_review'
            and result['audit_sha256'] == checked['audit_sha256']
            and result['stage3_review_sha256'] == prior['stage3_review_sha256']
            and result['knot110_result_sha256'] == OLD_RESULT and 'exception' not in result
            and all((x['first'],x['last']) == (111,166) for x in (checked,result,plan)),
            'wrong extension identity')
    inputs = result['inputs']
    # The sole additional input over the 3246 in v7 is the pinned multi-type observer.
    require(len(inputs) == 3247 and inputs[str(CLOUD/'hol_knot_multi_types.py')] ==
            sha(Path(ext.multi_types.__file__)) == MULTI_HASH and inputs[str(CLOUD/'hol_knot_open_site.py')] ==
            sha(Path(ext.open_site.__file__)) == OPEN_SITE_HASH and inputs[str(BUILD/'knot-plan.json')] == PLAN_HASH
            and inputs[str(PRIOR/'knot-result.json')] == OLD_RESULT
            and inputs[str(PRIOR/'knot-audit.json')] == checked_old['audit_sha256']
            and inputs[str(old_log)] == checked_old['runtime_log_sha256']
            and inputs[str(CLOUD/'hol_knot_extension.py')] == sha(Path(ext.__file__)) == DRIVER_HASH,
            'wrong input inventory')
    for table in (plan['inputs'],plan['finite_sets']['inputs']):
        require(all(inputs[k] == h for k,h in table.items()), 'unbound source digest')
    # The monitor checks the retained launch and waitpid records, and compares
    # the terminal tool record too when the original client returned one.
    start = read(EVIDENCE/'driver-start.json')
    argv = start['argv']
    require(argv[3] == 'verification/cloud/hol_knot_extension.py' and argv[1:3] == ['-B','-u']
            and argv.count('--execute') == 1, 'wrong driver flags')
    opts = [x for x in argv[4:] if x != '--execute']
    opts_dict = dict(zip(opts[::2],opts[1::2],strict=True))
    require(len(opts) == 2 * len(opts_dict) and opts_dict.pop('--last','166') == '166'
            and opts_dict == {'--build':str(BUILD), '--predecessor':str(PRIOR), '--result-sha256':OLD_RESULT},
            'wrong driver selection')
    before = Path.cwd()
    try:
        os.chdir(CLOUD.parents[1])
        end = driver_exit.verify(argv)
    finally:
        os.chdir(before)
    require(end['exit_code'] == end['wait_status'] == 0 and end['signal'] is None
            and end['result_sha256'] == checked['result_sha256'], 'driver did not exit normally')
    commands = result['commands']
    require(len(commands) == checked['commands'] == 23
            and digest('\n'.join(r['label'] for r in commands).encode()) == LABEL_HASH,
            'wrong command schedule')
    receipts, cache = [], {}
    for entry in commands:
        attempt = Path(entry['attempt'])
        require(attempt.parent == BUILD/'evidence' and attempt.resolve() == attempt
                and entry['cwd'] == str(BUILD), 'wrong command root')
        receipt = knot.hol_evidence.verify_command(entry, ext.s2.RUNNER_SHA, cache)
        flags(receipt)
        receipts.append(receipt)
    knot.hol_evidence.verify_input_chain(receipts,inputs)
    log = Path(commands[-1]['attempt'])/'command.log'
    require(receipts[-1]['evidence_files']['command.log'] == checked['runtime_log_sha256'],
            'runtime hash mismatch')
    require(ext.s2.linked_units((Path(commands[-2]['attempt'])/'command.log').read_text())
            == result['baseline_units'] == prior['baseline_units'], 'changed linked units')
    for unit in prior['loaded_units'][-49:]:
        for suffix in ('.cmi','.cmo'):
            name = unit.lower()+suffix
            require(inputs[str(BUILD/name)] == prior['inputs'][str(PRIOR/name)], 'changed prior pair '+unit)
    return checked, prior, result, audit, plan, old_log, log


def protocol(path):
    """Stream protocol records. Do not retain the several-hundred-MiB predecessor trace."""
    prefixes = tuple(s.encode() for s in ext.PROTOCOL)
    with path.open('rb') as stream:
        for line in stream:
            if line.startswith(prefixes):
                require(line.endswith(b'\n'), 'unterminated record')
                yield line[:-1].decode()


def raw_review(old_log, log, prior, units):
    """Match full prefix, ordered load/registry pairs and every monitor boundary."""
    now = protocol(log)
    state_rows, monitor_rows, formulas, support = {}, {}, deque(), []
    phases = []
    def snapshot(phase, raw):
        require(phase in COUNTS, 'wrong state phase ' + phase)
        state_rows.setdefault(phase, []).append(raw)
        if raw.startswith('CLOUD_STAGE2_STATE_END\t'):
            require(raw.split('\t')[2:] == list(map(str,COUNTS[phase])), 'wrong snapshot size ' + phase)
            phases.append(phase)
    for old in protocol(old_log):
        require(next(now) == old, 'changed prior audit stream')
        if old.startswith('CLOUD_STAGE2_STATE_') and old.split('\t',2)[1] == 'KNOT':
            snapshot('KNOT',old)
    require(next(now) == 'NEXT_BEGIN', 'wrong continuation')
    seen = list(prior)
    for i, unit in enumerate(units):
        if i == 4:
            while True:
                line = next(now)
                snapshot('AFTER_SETS',line)
                if line.startswith('CLOUD_STAGE2_STATE_END\t'):
                    break
        require(next(now) == 'NEXT_LOADING\t'+unit, 'unexpected load ' + unit)
        if unit == 'Hol_set_audit':
            require(next(now) == 'HSET_BEGIN', 'missing set monitor')
            for line in now:
                if line == 'HSET_END':
                    break
                fields = line.split('\t')
                if fields[0] in ('HSET_STATE','HSET_STATE_END'):
                    _, phase, *tail = fields
                    target = {'BEFORE':'KNOT','AFTER':'AFTER_SETS'}[phase]
                    kind = tail.pop(0) if fields[0] == 'HSET_STATE' else 'END'
                    monitor_rows.setdefault(target,[]).append(
                        '\t'.join(['CLOUD_STAGE2_STATE_'+kind,target,*tail]))
                else:
                    support.append(fields)
        elif unit == AUDITOR:
            for line in now:
                if line == 'NEXT_COMPLETE':
                    break
                formulas.append(line.split('\t'))
        elif unit == TERMINAL:
            require(next(now) == 'NEXT_END','missing terminal marker')
        seen.append(unit)
        require(next(now).split('\t') == ['NEXT_UNITS', unit, *sorted(seen)], 'bad registry ' + unit)
    for line in now:
        snapshot('NEXT',line)
    require(phases == list(COUNTS) and all(monitor_rows[k] == state_rows[k] for k in ('KNOT','AFTER_SETS')),
            'set monitor differs from bootstrap states')
    monitor_rows.clear()
    states = [final_state(state_rows.pop(k), k) for k in COUNTS]
    return states, support, formulas


def finite_sets(before, middle, plan, recorded, support):
    require(sets.check_delta(before,middle,plan,support) == recorded,
            'finite-set typed registrations differ')
    require(recorded['exports'] == sets.EXPORT_SHA256 and len(recorded['exports']) == 7
            and len(recorded['declarations']) == 26 and len(recorded['infixes']) == 8
            and recorded['witnesses'] == plan['expected_inductive_bindings'][0]['witnesses']
            and len(recorded['witnesses']) == 3 and recorded['new_types'] == []
            and len(recorded['new_constants']) == recorded['new_definitions'] == 27,
            'incomplete finite-set boundary')
    return dict(closed_exports=7,declarations=26,inductive_witnesses=3,
                new_constants=27,new_basic_definitions=27,infixes=8)

def reference_prefix(plan, units, formulas):
    """Bind the exact partial v7 stream to its archived failed run and diagnosis.

    The failed receipt is only a reference for term stability. It cannot
    substitute for any successful v8 evidence.
    """
    base = CLOUD / 'evidence/hol-rows-111-166-v7'
    diag = read(base/'diagnosis.json', V7_DIAG)
    flags(diag)
    require(diag['status'] == 'command_failed' and diag['exit_code'] == 2
            and (diag['first'],diag['last']) == (111,166)
            and (diag['command_receipts_verified'],diag['inputs']) == (23,3246)
            and diag['loading'] == units[:-1]
            and diag['error'] == 'unexpected conclusion ' + MULTI[43][0]
            and diag['partial_events'] == dict(NEXT_EXPORT=320,NEXT_DECLARATION=42,
                NEXT_HEAD=9,NEXT_RENAME=9,NEXT_OPEN_SITE=1,NEXT_UNITS=60),
            'unexpected v7 reference')
    path = base/'build.tar.gz'
    require(sha(path) == V7_ARCHIVE, 'changed v7 archive')
    with tarfile.open(path,'r:gz') as tar:
        entries = {m.name:m for m in tar if m.isfile()}
        require(len(entries) == sum(m.isfile() for m in tar.getmembers()), 'duplicate v7 archive member')
        def record(name, expected):
            data = tar.extractfile(entries[base.name+'/'+name]).read()
            require(digest(data) == expected, 'changed archived ' + name)
            return json.loads(data)
        result = record('knot-result.json', V7_RESULT)
        flags(result)
        require(result['status'] == 'incomplete' and len(result['inputs']) == 3246
                and result['inputs'][str(NATIVE/base.name/'knot-plan.json')] == PLAN_HASH
                and result['commands'][-1]['receipt_sha256'] == diag['last_receipt_sha256'],
                'wrong v7 failed evidence')
        attempt = Path(result['commands'][-1]['attempt'])
        require(attempt.parent == NATIVE/base.name/'evidence','wrong v7 command root')
        root = 'evidence/'+attempt.name+'/'
        receipt = record(root+'receipt.json',diag['last_receipt_sha256'])
        require(receipt['evidence_files']['command.log'] == diag['log_sha256']
                and receipt['status'] == diag['status'] and receipt['exit_code'] == diag['exit_code'],
                'wrong v7 receipt')
        raw = hashlib.sha256()
        events = hashlib.sha256()
        pairs = hashlib.sha256()
        counts = Counter()
        matches = {}
        selected = iter(formulas)
        with tar.extractfile(entries[base.name+'/'+root+'command.log']) as stream:
            for line in stream:
                raw.update(line)
                if not line.startswith(b'NEXT_'):
                    continue
                data = line.decode().rstrip('\n').split('\t')
                label = data[0]
                if label in diag['partial_events']:
                    counts[label] += 1
                if label not in diag['partial_events'] or label == 'NEXT_UNITS':
                    continue
                require(data == next(selected), 'changed v7 observer prefix ' + data[1])
                events.update(line)
                if label in ('NEXT_EXPORT','NEXT_DECLARATION'):
                    require(data[2:4] == ['0','0'] and data[1] not in matches, 'open or duplicate v7 term')
                    matches[data[1]] = digest(terms.unhex(data[5]))
                    pairs.update(line)
    require(raw.hexdigest() == diag['log_sha256'] and counts == diag['partial_events']
            and events.hexdigest() == V7_TRACE and pairs.hexdigest() == V7_PAIRS
            and len(matches) == 362 and list(matches) == [e['name'] for e in
                plan['expected_exact_exports'] + plan['expected_exact_declaration_bindings'][:42]]
            and digest(json.dumps(matches,sort_keys=True,separators=(',',':')).encode()) == V7_TERMS,
            'partial v7 trace or term digests changed')
    return matches


def review_maps(state, plan, audit, records):
    """Infer a reversible map by walking both complete alpha trees in lockstep.

    Unlike the production checker this does not infer the mapping by reading
    variable order from the constant type. The original and target types are
    checked for their source-specific structure independently below.
    """
    from check_hol_stage2_delta import applications
    from hol_stage2_inductives import _fun, _type
    def decode(raw):
        return terms._term(raw,state['types'],state['constants'],0)['alpha']
    def head_type(tree, name, arity):
        for _ in range(arity):
            require(tree[0] == 'a' and tree[1][:2] == ('c','!') and tree[2][0] == 'l',
                    'unexpected polymorphic binder ' + name)
            tree = tree[2][2]
        op, args = applications(tree)
        require(op[:2] == ('c','=') and len(args) == 2, 'bad head equation ' + name)
        head,params = applications(args[0])
        require(head[:2] == ('c',name) and len(params) == arity
                and all(v[0] == 'bound' for v in params)
                and sorted(v[1] for v in params) == list(range(arity)), 'wrong head or arguments ' + name)
        return head[2]
    def expected_schema(index, vars):
        a,b,*rest = vars
        expr,num = _type('kexpr'),_type('num')
        opt = lambda ty: _type('option',ty)
        if index == 43:
            return _fun(_fun(expr,_type('list',a),opt(b)),a,expr,opt(b))
        if index == 106:
            c, = rest
            table = opt(_fun(num,opt(_type('prod',a,_type('prod',b,c)))))
            return _fun(num,a,b,c,table,table)
        require(index == 113, 'unapproved type exception')
        out = _type('prod',terms.BOOL,b)
        return _fun(_fun(a,out),_fun(b,out),a,out)
    def typed_shape(index, ty, count):
        from itertools import permutations
        variables = set()
        def collect(t):
            if t[0] == 'var':
                variables.add(t)
            else:
                for sub in t[2]:
                    collect(sub)
        collect(ty)
        require(len(variables) == count and all(re.fullmatch(r'\?[0-9]+',v[1]) for v in variables)
                and sum(ty == expected_schema(index,vs) for vs in permutations(variables)) == 1,
                'wrong polymorphic source type')
        return {v[1] for v in variables}

    index, ordinary, evidence = 1, deque(), []
    for i, event in enumerate(records):
        if event[0] != 'NEXT_MULTI_PARSE':
            ordinary.append(event)
            index += int(event[0] == 'NEXT_DECLARATION')
            continue
        require(index in MULTI and i+1 < len(records), 'misplaced polymorphic event')
        name,head,arity,width = MULTI[index]
        entry = plan['expected_exact_declaration_bindings'][index-1]
        require((entry['name'],entry['head'],entry['kind']) == (name,head,'new_definition')
                and len(event) == 3 and event[1] == name, 'wrong polymorphic definition ' + name)
        next_row = records[i+1]
        require(len(next_row) == 6 and next_row[:4] == ['NEXT_DECLARATION',name,'0','0'],
                'missing closed declaration ' + name)
        source,lhs,rhs = map(decode,(event[2],next_row[4],next_row[5]))
        require(lhs == rhs, 'typed theorem differs from renamed parse ' + name)
        left = head_type(source,head,arity)
        right = head_type(rhs,head,arity)
        require(state['constants'][head] == right, 'specialized theorem ' + name)
        src = typed_shape(index,left,width)
        dst = typed_shape(index,right,width)
        require(src.isdisjoint(dst), 'expected fresh variables in independent parse ' + name)
        forward,reverse = {},{}
        def walk(x,y):
            if not isinstance(x,tuple):
                require(x == y, 'changed term atom ' + name)
                return
            require(isinstance(y,tuple) and len(x) == len(y), 'changed syntax shape ' + name)
            if x[:1] == ('var',):
                require(y[:1] == ('var',) and x[1] in src and y[1] in dst
                        and forward.setdefault(x[1],y[1]) == y[1]
                        and reverse.setdefault(y[1],x[1]) == x[1], 'non-bijective types ' + name)
                return
            for a,b in zip(x,y,strict=True):
                walk(a,b)
        walk(source,rhs)
        require(set(forward) == src and set(reverse) == dst, 'partial type mapping ' + name)
        evidence.append(dict(name=name, raw=event[2], mapping=forward))
    require(index == 155 and [r['name'] for r in evidence] == [v[0] for v in MULTI.values()]
            and evidence == audit['multi_types'], 'changed generated type audit')
    return ordinary, [dict(name=r['name'], mapping=r['mapping'],
                           raw_sha256=digest(terms.unhex(r['raw']))) for r in evidence]


def site_review(state, plan, audit, checked, records):
    """Independently reconstruct both free terms and both clausewise closures.

    The production check uses hol_knot_open_site.formulas. Here start with
    the raw terms, generalize site with capture-safe alpha conversion, and
    reopen the two clauses before comparing the registered declaration.
    """
    from hol_stage2_inductives import _all, _fun, _join, _type
    from check_hol_stage2_delta import applications
    key = 'Source_cached_comparison_lists.SOURCE_CACHED_LIFT_FUELED'
    head = 'source_cachedLiftFueled'
    targets = [i for i,x in enumerate(records) if x[0] == 'NEXT_OPEN_SITE']
    require(len(targets) == 1, 'expected one open-site marker')
    i, = targets
    require(sum(x[0] == 'NEXT_DECLARATION' for x in list(records)[:i]) == 16
            and sum(x[0] == 'NEXT_EXPORT' for x in list(records)[:i]) == 320,
            'wrong source position for cached lift')
    extra = list(records)[i]
    require(extra[:4] == ['NEXT_OPEN_SITE',key,'0','1'] and len(extra) == 6
            and audit['open_site'] == dict(name=key,parameter='site',opened=extra[4],public=extra[5]),
            'raw evidence does not match the audit')

    def raw_term(encoded, free):
        decoder = terms.Decoder(terms.unhex(encoded),state['types'],state['constants'])
        ty, variables, tree = decoder.term()
        decoder.finish()
        require(ty == terms.BOOL and len(variables) == free, 'wrong open expression')
        return tree, variables

    site_type, cache, error = map(_type, ('source_error_site','source_cached_state','source_error'))
    site = ('v','site',site_type)
    parsed, parse_vars = raw_term(extra[4],2)
    public, public_vars = raw_term(extra[5],1)
    require(public_vars == {site[1:]} and site[1:] in parse_vars, 'unexpected free public parameter')
    (symbol, ty), = parse_vars-public_vars
    require(symbol == head, 'wrong free head')
    event = list(records)[i+1]
    require(len(event) == 4 and event[:3] == ['NEXT_HEAD',key,head], 'no generalized head')
    next_event = list(records)[i+2]
    subst = None
    if next_event[0] == 'NEXT_RENAME':
        require(next_event[1] == key, 'wrong generated variable marker')
        subst = next_event[2:4]
    def retarget(tree):
        return rename(tree,*subst) if subst else tree

    def close(tree):
        op, clauses = applications(tree)
        require(op[:2] == ('c','/\\') and len(clauses) == 2, 'wrong number of lift equations')
        return terms._alpha(_join('/\\', *(_all([site],c) for c in clauses)))

    generalized = close(parsed)
    require(generalized == terms._term(event[3],state['types'],state['constants'],1)['alpha'],
            'free parse not generalized one clause at a time')
    schema = state['constants'][head]
    require(retarget(ty) == schema, 'specialized recursive parameter type')
    element = schema[2][1][2][0][2][0]
    require(element[0] == 'var' and re.fullmatch(r'\?[0-9]+',element[1]) and schema ==
            _fun(site_type, _type('option',element), cache, _type('sum',error,_type('prod',element,cache))),
            'unexpected cached lift scheme')
    require(recursive_body(retarget(generalized),head,schema) == close(public)
            == terms._term(audit['declarations'][16]['actual']['hex'],state['types'],state['constants'],0)['alpha'],
            'public closure differs from the registered declaration')
    # Keep the production typed-source transcription as an additional check.
    ordinary, verified = ext.open_site.verify(list(records),state,plan)
    require(verified == audit['open_site'], 'changed site report')
    return deque(ordinary), dict(name=key,parameter='site',parameter_type='source_error_site',
                                 free_parameters=1,generalized_clauses=2,
                                 open_parse_sha256=digest(bytes.fromhex(extra[4])),
                                 public_theorem_sha256=digest(bytes.fromhex(extra[5])))


def mathematical_review(middle, state, plan, audit, checked, records):
    """Reconcile typed terms directly against the raw matching protocol rows."""
    def take(*expected, extra=0):
        row = records.popleft()
        require(len(row) == len(expected)+extra and row[:len(expected)] == list(expected),
                'unexpected observer record ' + str(expected[:2]))
        return row[len(expected):]

    def decode(raw, free=0):
        return terms._term(raw, state['types'], state['constants'], free)

    binders, fresh, declarations, witnesses = {}, [], {}, {}
    for key, kind, table, count in (('exports','NEXT_EXPORT','expected_exact_exports',320),
                                    ('declarations','NEXT_DECLARATION','expected_exact_declaration_bindings',154)):
        require(len(audit[key]) == len(plan[table]) == checked[key] == count, 'wrong coverage ' + key)
        binders[key] = []
        for binding, row in zip(plan[table],audit[key],strict=True):
            name = binding['name']
            require(name == row['name'] and row['quotation_sha256'] == binding['quotation_sha256'],
                    'wrong proposition identity ' + name)
            opened = None
            if binding.get('kind') == 'new_recursive_definition':
                opened, = take('NEXT_HEAD',name,binding['head'],extra=1)
            generated = None
            if records[0][0] == 'NEXT_RENAME':
                a,b,raw = take('NEXT_RENAME',name,extra=3)
                fresh.append({'name':name,'from':a,'to':b,'raw':raw})
                generated = (a,b)
            left,right = [decode(x) for x in take(kind,name,'0','0',extra=2)]
            require(terms._public_term(left) == row['expected'] and terms._public_term(right) == row['actual'],
                    'audit bytes differ from runtime ' + name)
            terms._same(left,right,'non-alpha-equivalent term ' + name)
            if left['hex'] != right['hex']:
                binders[key].append(name)
            if generated:
                original = decode(raw)['alpha']
                require(rename(original,a,b) == left['alpha'] and rename(left['alpha'],b,a) == original,
                        'generated type substitution is not reversible ' + name)
            if opened is not None:
                head = binding['head']
                tree = decode(opened,1)['alpha']
                if generated:
                    tree = rename(tree,*generated)
                require(recursive_body(tree,head,state['constants'][head]) == right['alpha'],
                        'recursive registration mismatch ' + name)
            if key == 'declarations':
                declarations[name] = right['hex']
    require(fresh == audit['renamings'] and len(fresh) == checked['renamings'], 'fresh type coverage')
    for name in plan['expected_type_witnesses']:
        raw, = take('NEXT_WITNESS',name,'0','0',extra=1)
        witnesses[name] = decode(raw)['hex']
    require(not records and witnesses == audit['witnesses'] and len(witnesses) == checked['type_witnesses'] == 6,
            'witness coverage or trailing records')
    for kind in ('AXIOM','REWRITE'):
        require(middle['terms'][kind] == state['terms'][kind], 'changed ' + kind)
    require(state['terms']['DEFINITION'][166:] == middle['terms']['DEFINITION'],
            'changed pre-existing definition')
    delta = knot.check_delta(middle,state,plan,declarations,witnesses)
    require(delta == audit['registrations'] and delta['full_port_complete'] is False,
            'registration report differs from typed state')
    bodies = Counter(delta['declaration_bodies'].values())
    require(bodies == {'new_definition':121,'new_recursive_definition':33}
            and delta['new_types'] == checked['new_types'] == TYPES
            and len(delta['constructor_links']) == len(delta['bijections']) == len(delta['witnesses']) == 6
            and delta['new_constants'] == checked['new_constants'] == 172
            and delta['new_definitions'] == checked['new_definitions'] == 166,
            'unexpected registration counts')
    return dict(bodies=bodies, alpha_renamed_declarations=len(binders['declarations']),
                alpha_renamed_exports=len(binders['exports']), binder_changes=binders,
                generated_type_renamings=[r['name'] for r in fresh])


def main():
    checked, prior, result, audit, plan, old_log, log = evidence()
    sources, edits = source_review(plan, lambda f:(BUILD/f).read_bytes())
    units = SUPPORT + sources + [AUDITOR,TERMINAL]
    controls(plan,prior,units,BUILD,result)
    earlier = prior['baseline_units'] + prior['loaded_units']
    require(len(earlier) == 548 and len(units) == 62 and checked['sources'] == len(sources) == 56
            and len(set(earlier+units)) == checked['registered_units'] == 610
            and result['loaded_units'] == prior['loaded_units'] + units, 'wrong registered units')
    states, support, formulas = raw_review(old_log,log,earlier,units)
    before,middle,final = states
    extra = finite_sets(before,middle,plan['finite_sets'],audit['finite_sets'],support)
    previous_terms = reference_prefix(plan,units,formulas)
    formulas, site = site_review(final,plan,audit,checked,formulas)
    formulas, multi = review_maps(final,plan,audit,formulas)
    semantic = mathematical_review(middle,final,plan,audit,checked,formulas)
    matched = {e['name']:e['actual']['sha256'] for e in audit['exports'] + audit['declarations'][:16]}
    require(len(matched) == 336 and digest(json.dumps(matched,sort_keys=True,separators=(',',':')).encode())
            == V6_MATCHES, 'pre-existing v6 term encodings differ')
    require(previous_terms == {e['name']:e['actual']['sha256']
                               for e in audit['exports']+audit['declarations'][:42]},
            'v7 actual term digests changed')
    out = dict(component_replay_accepted=True, mathematical_prefix_before=451,
               mathematical_sources_added=56, mathematical_prefix_after=507,
               full_port_complete=False, proof_acceptance=False, closed_exports=320,
               declarations=154, new_type_operators=3, type_witnesses=6,
               registered_units_after=610, registered_units_before=548,
               new_constants=172, new_basic_definitions=166, finite_sets=extra,
               total_new_constants_including_sets=199, total_new_basic_definitions_including_sets=193,
               preserved_axioms=3, preserved_rewrites=34, snapshots=COUNTS,
               source_changes=edits, open_site=site, multi_types=multi,
               matching_v6_terms=336, matching_v7_terms=362, matching_v7_observer_events=381,
               v7_diagnosis_sha256=V7_DIAG, v7_pair_sha256=V7_PAIRS, v7_term_digest_sha256=V7_TERMS,
               commands=23, command_inputs=3247, **semantic,
               previous_review_sha256=OLD_HASH, review_sha256=sha(EVIDENCE/'checked-replay.json'),
               result_sha256=checked['result_sha256'], runtime_log_sha256=checked['runtime_log_sha256'],
               plan_sha256=PLAN_HASH, audit_sha256=checked['audit_sha256'])
    print(json.dumps(out,sort_keys=True,indent=2))


if __name__ == '__main__':
    main()
