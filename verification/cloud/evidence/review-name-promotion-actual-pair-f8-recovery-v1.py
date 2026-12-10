"""Independent repository-only F8 source review after interrupted peer work.

This checker validates finite source/statement/map properties, not Rocq typing.
It never opens actual generated sources or invokes proof/runtime tools.
"""
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import sys

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
OUT = C / 'evidence/name-promotion-actual-pair-f8-independent-recovery-v1'
FLAGS = dict(actual_proof_execution=False, actual_coqdep_compiler_kernel_native_process_or_lock=False,
             execution_authorization=False, proof_acceptance=False, full_port_complete=False)
blocked = []

def guard(event, args):
    if event in ('open', 'os.listdir', 'os.scandir') and isinstance(args[0], (str, bytes, os.PathLike)):
        p = Path(os.fsdecode(args[0]))
        if not p.is_absolute() or not p.is_relative_to(R) or p.suffix in ('.gz', '.tar', '.vo', '.vos', '.vok', '.so', '.a'):
            blocked.append([event, str(p)])
            raise RuntimeError('repository source-only access required')
    if event.startswith(('subprocess.', 'fcntl.', 'socket.')) or event in ('os.system', 'os.fork', 'os.exec', 'os.posix_spawn', 'os.kill', 'os.killpg'):
        blocked.append([event, 'blocked'])
        raise RuntimeError('process, runtime and lock access forbidden')

sys.addaudithook(guard)
OUT.mkdir(exist_ok=False)
checked = {}

def raw(path, expected=None):
    p = Path(path)
    assert p.is_absolute() and p.is_relative_to(R)
    value = p.read_bytes()
    digest = hashlib.sha256(value).hexdigest()
    assert expected is None or digest == expected, str(p)
    checked[str(p)] = digest
    return value

def read(path, expected=None):
    return json.loads(raw(path, expected))

def save(name, value):
    with (OUT / name).open('x') as f:
        json.dump(value, f, sort_keys=True, indent=2)
        f.write('\n')

def clean(text):
    """Offset-preserving nested-comment/string masker for supported sources."""
    out = list(text)
    i = depth = 0
    quoted = False
    while i < len(text):
        pair = text[i:i+2]
        if depth:
            if pair == '(*':
                depth += 1
                out[i:i+2] = [' ', ' ']
                i += 2
            elif pair == '*)':
                depth -= 1
                out[i:i+2] = [' ', ' ']
                i += 2
            else:
                out[i] = '\n' if text[i] == '\n' else ' '
                i += 1
        elif quoted:
            if pair == '""':
                out[i:i+2] = [' ', ' ']
                i += 2
            else:
                if text[i] == '"':
                    quoted = False
                out[i] = '\n' if text[i] == '\n' else ' '
                i += 1
        elif pair == '(*':
            depth = 1
            out[i:i+2] = [' ', ' ']
            i += 2
        elif pair == '*)':
            raise ValueError('unmatched comment close')
        elif text[i] == '"':
            quoted = True
            out[i] = ' '
            i += 1
        else:
            i += 1
    assert depth == 0 and not quoted, 'unfinished comment or string'
    return ''.join(out)

def imports(text):
    stripped = clean(text)
    pattern = r'\bFrom\s+(ConLeche|Stdlib|Coq)\s+Require\s+(?:Import|Export)\s+([\w.\s]+?)\.(?=\s|$)'
    names = []
    for m in re.finditer(pattern, stripped):
        if m[1] == 'ConLeche':
            for name in m[2].split():
                assert '.' not in name, 'qualified local module unsupported'
                names.append(name)
    remaining = re.sub(pattern, '', stripped)
    assert not re.search(r'(?:^|\.(?=\s|$))\s*(?:From\s+\S+\s+)?(?:Require|Load)\s+', remaining)
    return sorted(set(names))

def lexical(text):
    stripped = clean(text)
    assert not re.search(r'\b(?:Admitted|Axiom|Parameter|admit|Abort|functional_extensionality|FunctionalExtensionality)\b', stripped)
    stack = []
    pairs = {')': '(', ']': '[', '}': '{'}
    for ch in stripped:
        if ch in '([{':
            stack.append(ch)
        elif ch in ')]}':
            assert stack and stack.pop() == pairs[ch], 'unbalanced delimiter'
    assert not stack, 'unclosed delimiter'
    return stripped

def graph(plan, pins):
    rows, order = plan['modules'], plan['order']
    assert type(plan['module_count']) is int
    assert len(rows) == len(order) == plan['module_count'] and len(set(order)) == len(order)
    assert set(order) == set(rows) and pins == {n: r['sha256'] for n, r in rows.items()}
    assert len(set(plan['targets'])) == len(plan['targets'])
    seen = set()
    for n in order:
        deps = rows[n]['imports']
        assert deps == sorted(set(deps)) and set(deps) <= seen
        seen.add(n)
    reached, todo = set(), list(plan['targets'])
    while todo:
        n = todo.pop()
        if n in reached:
            continue
        assert n in rows
        reached.add(n)
        todo.extend(rows[n]['imports'])
    assert reached == set(rows)
    assert plan['proof_acceptance'] is False and plan['full_port_complete'] is False

NEW = ['AguaLArenaNamePromotionActual', 'AguaLArenaNamePromotionActualCorollaries']

def extension(before, after):
    assert after['module_count'] == before['module_count'] + 2
    assert after['order'] == before['order'] + NEW
    assert after['targets'] == before['targets'] + NEW
    assert {n: r for n, r in after['modules'].items() if n not in NEW} == before['modules']
    assert set(after['modules']) == set(before['modules']) | set(NEW)
    for k in set(before) | set(after):
        if k not in ('module_count', 'modules', 'order', 'targets'):
            assert before[k] == after[k]

manifest_path = C / 'evidence/name-promotion-actual-pair-f8-source-v1/manifest.json'
manifest = read(manifest_path, '1486d3ab163ad10182a2ef7266ab7694b3509f2be8eb9929ebb5ebd2845951ea')
for p, h in manifest['files'].items():
    raw(p, h)
for kind in ('source', 'controls'):
    a = read(manifest_path.parent / (kind + '-before.json'))
    b = read(manifest_path.parent / (kind + '-after.json'))
    assert a == b
    for p, h in a.items():
        raw(p, h)
base = read(C / 'name-promotion-actual-events-f8-linux-dependencies-v1.json', '8bcd7d9ed92ce12f0814a9b14da15bac0141bb4ee45e99129d2942f2e0b83d85')
plan = read(C / 'name-promotion-actual-pair-f8-linux-dependencies-v1.json', '31e6ebc848a6105fc494597b5ac681a5510bab92f714a41083980a7149b9ceb3')
pins = read(C / 'name-promotion-actual-pair-f8-linux-source-pins-v1.json', '4c2a063958b15464d7778bc7f3cea58471b1d1e4b01d00225365cdf51bfbb27c')
graph(base, read(C / 'name-promotion-actual-events-f8-linux-source-pins-v1.json'))
graph(plan, pins)
extension(base, plan)
assert base['module_count'] == 877 and plan['module_count'] == 879
assert plan['modules']['AguaLArenaTypedNamePersistentOps']['sha256'] == '7c53986f3a8f471ec65aa63705cbcbf99858dfd045bfdc79306bc3c738f44349'
resolved, generated = {}, []
for name, row in plan['modules'].items():
    p = Path(row['path'])
    p = p if p.is_absolute() else R / p
    if not p.is_relative_to(R):
        assert p.parent == Path('/workspace/.proof-native/linux-generated')
        local = C / 'evidence/name-promotion-control-f7-independent-source-v2/generated-source-snapshots' / p.name
        generated.append(dict(original_unopened=str(p), retained_snapshot=str(local), sha256=row['sha256']))
    else:
        local = p
    text = raw(local, row['sha256']).decode()
    assert imports(text) == row['imports'], name
    resolved[name] = dict(path=str(local), sha256=row['sha256'])
assert len(generated) == 4
assert sum(len(r['imports']) for r in plan['modules'].values()) == 8805

spans, definitions, candidate_text = {}, {}, {}
for name, lines, proofs in [(NEW[0], 285, 1), (NEW[1], 124, 7)]:
    p = R / 'rocq' / (name + '.v')
    text = raw(p).decode()
    candidate_text[name] = text
    stripped = lexical(text)
    assert len(text.splitlines()) == lines
    declared = []
    for m in re.finditer(r'(?m)^(Lemma|Theorem)\s+(\w+)\b', stripped):
        proof = stripped.index('Proof.', m.end())
        end = stripped.index('Qed.', proof) + 4
        declared.append(m[2])
        spans[m[2]] = dict(path=str(p), first_line=text.count('\n', 0, m.start()) + 1,
            statement_end_line=text.count('\n', 0, proof) + 1, last_line=text.count('\n', 0, end) + 1,
            statement=text[m.start():proof].strip(), proof=text[proof:end],
            statement_sha256=hashlib.sha256(text[m.start():proof].strip().encode()).hexdigest(),
            proof_sha256=hashlib.sha256(text[proof:end].encode()).hexdigest())
    assert len(declared) == proofs
    assert re.findall(r'(?m)^Print Assumptions ' + name + r'\.(\w+)\.', stripped) == declared
    assert len(re.findall(r'\bProof\.', stripped)) == len(re.findall(r'\bQed\.', stripped)) == proofs
    for m in re.finditer(r'(?m)^Definition (PNOuterCorrect|PNArmCorrect)\b', text):
        end = text.index('\n\n', m.end())
        definitions[m[1]] = text[m.start():end].strip()

for label, model, call in [('PNOuterCorrect', 'nPromoteChecked', 'promote_n'), ('PNArmCorrect', 'nPromoteArmChecked', 'pn_arm')]:
    expected = f'''Definition {label} totalFuel : Prop :=
 forall hashes p growth st rank memo h f state values final,
 PNCode p growth -> PNContext hashes st rank memo(heap state) -> NLive st h ->
 invoke p(exec p totalFuel)"{call}"[f;encode h]state=Ok(values,final) ->
 exists nextMemo result after afterRank,
 {model} hashes(Z.to_nat(U f))memo st h=Some(nextMemo,result,after) /\\
 PNActualPost hashes st rank h state values final nextMemo result after afterRank.'''
    assert definitions[label] == expected

support = {}
support_names = {
 'AguaLArenaNamePromotionActualContext': ['PNContext', 'PNCode', 'PNInternerPost', 'pn_anon_context_success', 'pn_string_context_success', 'pn_number_context_success'],
 'AguaLArenaNamePromotionActualPost': ['PNActualPost', 'PNPhysical', 'pn_actual_context', 'pn_actual_physical', 'pn_actual_from_outer', 'pn_actual_from_arm', 'pn_assigned_put_physical'],
 'AguaLArenaNamePromotionActualEvents': ['pn_arm_typed_path', 'pn_string_typed_calls', 'pn_number_typed_calls'],
 'AguaLArenaNamePromotionActualReads': ['pn_memo_value_expr_read', 'pn_tier_test_persistent', 'pn_put_after_assigned_probe'],
 'AguaLArenaNamePromotionOuterTrace': ['PNOuterPath', 'promote_n_finite_decomposition'],
 'AguaLArenaNamePromotionArmTrace': ['pn_arm_finite_decomposition'],
 'AguaLArenaNamePromotionSavedCalls': ['pn_second_probe_saved_call', 'pn_string_saved_calls', 'pn_number_saved_calls'],
 'AguaLArenaNamePromotionMemoCalls': ['pn_find_actual'],
 'AguaLArenaTypedNamePromotionSuccess': ['NPromotionPost', 'n_promote_checked_success'],
 'AguaLArenaTypedNamePromotionArm': ['nPromoteArmFinish', 'nPromoteArmChecked', 'n_promote_succ_arm', 'n_promote_arm_checked_success'],
 'AguaLArenaNameLiveSliceFrame': ['slkeep_string_query'],
 'AguaLArenaTypedNamePromotionReaders': ['name_arm_string_child', 'name_arm_number_child'],
 'AguaLArenaTypedNameRank': ['n_denote_live'],
}
for module, names in support_names.items():
    p = R / 'rocq' / (module + '.v')
    text = raw(p).decode()
    for name in names:
        m = re.search(r'(?m)^(?:Definition|Record|Theorem|Lemma)\s+' + re.escape(name) + r'\b', text)
        assert m, name
        n = re.search(r'(?m)^(?:Definition|Record|Theorem|Lemma|End|Print Assumptions)\s+', text[m.end():])
        end = m.end() + n.start() if n else len(text)
        excerpt = text[m.start():end].rstrip()
        support[module + '.' + name] = dict(path=str(p), first_line=text.count('\n', 0, m.start()) + 1,
            last_line=text.count('\n', 0, m.start() + len(excerpt)) + 1, sha256=hashlib.sha256(excerpt.encode()).hexdigest(), text=excerpt)

fixtures = []
def reject(label, fn):
    try:
        fn()
    except (AssertionError, ValueError, KeyError):
        fixtures.append(dict(case=label, rejected=True))
        return
    raise AssertionError('negative fixture accepted: ' + label)

for value in ['(* unfinished', '"unfinished', '*)', '([)]', '[[]]]']:
    reject('lexical-' + value, lambda value=value: lexical(value))
lexical('(* nested (* inner *) comment *) ["literal ] and ""quote"""].')
fixtures.append(dict(case='nested-comment-and-doubled-string-quote', accepted=True))
assert imports('From ConLeche Require Import A B. (* Require Import Bad. *) Definition s := "Load Bad.".') == ['A', 'B']
fixtures.append(dict(case='only-supported-real-import-directives', accepted=True))
for label, value in [('bare-require', 'Require Import A.'), ('qualified-local', 'From ConLeche Require Import A.B.'), ('load', 'Load A.')]:
    reject(label, lambda value=value: imports(value))
for token in ['Admitted', 'Axiom', 'Parameter', 'admit', 'Abort', 'functional_extensionality']:
    reject('forbidden-' + token, lambda token=token: lexical(token + '.'))
small = dict(module_count=2, order=['A', 'B'], modules={'A':dict(sha256='a', imports=[]), 'B':dict(sha256='b', imports=['A'])}, targets=['B'], proof_acceptance=False, full_port_complete=False)
graph(small, {'A':'a', 'B':'b'})
fixtures.append(dict(case='complete-two-node-source-DAG', accepted=True))
for label, mutate in [('duplicate-order', lambda p:p['order'].append('A')), ('missing-row', lambda p:p['modules'].pop('A')),
 ('backward-edge', lambda p:p['order'].reverse()), ('duplicate-import', lambda p:p['modules']['B']['imports'].append('A')),
 ('self-edge', lambda p:p['modules']['A']['imports'].append('A')), ('unreachable-node', lambda p:p['targets'].clear()),
 ('unknown-target', lambda p:p['targets'].append('C')), ('duplicate-target', lambda p:p['targets'].append('B')),
 ('proof-acceptance', lambda p:p.update(proof_acceptance=True)), ('full-port-acceptance', lambda p:p.update(full_port_complete=True))]:
    changed = copy.deepcopy(small)
    mutate(changed)
    reject(label, lambda changed=changed: graph(changed, {'A':'a', 'B':'b'}))
reject('wrong-source-pin', lambda:graph(small, {'A':'x', 'B':'b'}))
changed = copy.deepcopy(plan)
changed['modules']['AguaLArenaTypedNamePersistentOps']['sha256'] = '805e-old'
reject('reintroduced-old-PersistentOps', lambda:extension(base, changed))
changed = copy.deepcopy(plan)
changed['targets'] = NEW
reject('old-targets-dropped', lambda:extension(base, changed))
changed = copy.deepcopy(plan)
changed['order'][-2:] = reversed(changed['order'][-2:])
reject('new-dependent-units-reordered', lambda:extension(base, changed))
assert not blocked
for p, h in list(checked.items()):
    raw(p, h)
save('statement-and-proof-spans.json', spans)
save('public-definitions.json', definitions)
save('support-source-spans.json', support)
save('checked-inputs.json', checked)
save('finite-source-checks.json', dict(schema='name_promotion_actual_pair_f8_independent_finite_checks_recovery_v1',
    module_counts=[877,879], edge_counts=[8743,8805], target_count=len(plan['targets']),
    all_previous_rows_order_targets_preserved=True, complete_reachable_DAG=True,
    resolved_source_files=resolved, generated_source_descriptors_unopened=generated,
    source_lines=409, proof_scripts=8, exact_Print_Assumptions_declarations=8,
    exact_initial_only_public_predicates=True, all_checked_sources_rehashed_after=True,
    fixture_results=fixtures, positive=sum(x.get('accepted', False) for x in fixtures),
    negative=sum(x.get('rejected', False) for x in fixtures), prohibited_access_attempts=blocked, **FLAGS))
print(json.dumps(dict(checked_inputs=len(checked), modules=879, edges=8805, targets=len(plan['targets']),
    proofs=len(spans), support_spans=len(support), positive=sum(x.get('accepted',False) for x in fixtures),
    negative=sum(x.get('rejected',False) for x in fixtures), prohibited_access_attempts=len(blocked), **FLAGS)))
