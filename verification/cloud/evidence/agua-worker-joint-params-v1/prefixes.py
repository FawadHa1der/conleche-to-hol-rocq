"""Check the proposed prefixes against a single fresh source traversal.

The planner visits roots in order and recurses through their sorted imports.
A prefix of the roots therefore has exactly the corresponding prefix of the
visit order. Check this and every input explicitly before comparing deltas.
Neither this source check nor the provisional planner invokes Rocq.
"""
from pathlib import Path
import json
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from rocq_dependencies import ROOT, plan, uncomment
from rocq_incremental import closure, need, validate_plan
from rocq_plan_delta import digest, encode, pack, unpack

EVIDENCE = HERE.parent
NATIVE = Path('/workspace/.proof-native')
TARGETS = [
    "X64DriverAnonymousReturn",
    "AguaLPendingAndConflicts",
    "AguaLPendingOrderedEffects",
    "X64DriverRomChild",
    "AguaLPendingOrderedChildren",
    "AguaLPendingMissEffects",
    "AguaLPendingMissOrdered",
    "X64DriverRomParent",
    "AguaLPendingExprOrdered",
    "AguaLPendingChildOrdered",
    "AguaLPendingChildArrayOrdered",
    "X64DriverRomWord",
    "AguaLPendingKeyOrdered",
    "AguaLPendingNameHeaders",
    "AguaLPendingMemoSortFlow",
    "X64DriverRomSpan",
    "AguaLPendingMemoSortValues",
    "AguaLPendingJointOrdered",
    "AguaLPendingParamOrdered",
    "AguaLPendingParamJoint"
]
PLANS = [
    ('agua-ordered-effects-v8', 7, 3927, '3e84aaf49543e7ae4248df93ab461c50c7ca51c3f2f5dd049f4f96af0c9b8a96'),
    ('agua-parent-effects-v1', 10, 3943, '277ac97fca97a4659d66a0d62eed03c886670245032196a3c600bd6f9b801a66'),
    ('agua-parent-arrays-v1', 11, 3949, 'f95ae7b6b742e38b4f5891664b5160f55a8c65c643efbf86d4f1e8f38a89f2fe'),
    ('agua-parent-word-v1', 12, 3953, '51418466bcb4b7f723df229fb0611839b3fde0e68b2144df0865787b83bc7758'),
    ('agua-worker-sort-keys-v1', 15, 3976, '3bbed243a567e6402b644180ed93ab8683440b544b7fc7d52501dc121a6d0e75'),
    ('agua-joint-span-v1', 19, 3995, 'c1ff82b53cdfe47cbc34b1931ddc60a91b7e65ed3eb67822d4d34e5c7ecebe0d'),
    ('agua-worker-joint-params-v1', 20, 4000, '9abbff547f52c59b2a6e86b7bc53fde2d6bd42df0eaffda4d36d4caca9f9439b'),
]


def check():
    extra = [EVIDENCE / 'name-promotion-control-f7-independent-source-v2/generated-source-snapshots',
             NATIVE / 'linux-generated', NATIVE / 'checker-byte-groups-v1', NATIVE / 'checker-link-segments-v3']
    graph = plan(TARGETS, extra_roots=extra)
    pins = {k: v['sha256'] for k, v in graph['modules'].items()}
    order, entries, targets = validate_plan(graph, pins)
    need(len(order) == PLANS[-1][2] and targets == TARGETS, 'different source selection')
    base = (EVIDENCE / 'agua-elf-request-rows-v1/plan.json').read_bytes()
    via = json.loads((EVIDENCE / 'agua-output-report-v1/delta.json').read_bytes())
    shared, _ = unpack(base, via)
    for name, count, size, expected in PLANS:
        roots = targets[:count]
        selected = closure(entries, roots)
        need(selected == set(order[:size]), 'wrong recursive prefix ' + name)
        subset = {k: entries[k] for k in selected}
        prefix = dict(graph, targets=roots, order=order[:size], module_count=size, modules=subset)
        values = {k: pins[k] for k in selected}
        validate_plan(prefix, values)
        pair = encode(prefix), encode(values)
        packed = (EVIDENCE / name / 'delta.json').read_bytes()
        need(digest(pair[0]) == expected and encode(pack(shared, *pair)) == packed and
             unpack(shared, json.loads(packed)) == pair, 'plan or pins mismatch ' + name)
        print(name, len(roots), 'roots', size, 'modules', sum(len(v['imports']) for v in subset.values()), 'imports')
        print('plan', digest(pair[0]), 'pins', digest(pair[1]))
    for key in order[PLANS[0][2]:]:
        need(entries[key]['path'] == 'rocq/' + key + '.v', 'unexpected source path ' + key)
        data = (ROOT / entries[key]['path']).read_bytes()
        need(digest(data) == pins[key], 'source changed ' + key)
        text = uncomment(data.decode())
        need(not re.search(r'\b(Admitted|admit|Axiom|Abort|Parameter|Conjecture)\b|_no_check', text)
             and text.count('Proof.') == text.count('Qed.') + text.count('Defined.'), 'proof marker ' + key)
        stack = []
        for c in text:
            if c in '([{':
                stack.append(c)
            elif c in ')]}':
                need(stack and stack.pop() == '([{'[')]}'.index(c)], 'delimiter ' + key)
        need(not stack, 'delimiter ' + key)
    print(len(order) - PLANS[0][2], 'new sources inspected')
    print('proof_acceptance=false full_port_complete=false')


if __name__ == '__main__':
    check()
