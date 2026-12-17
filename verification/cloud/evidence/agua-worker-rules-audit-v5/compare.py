"""Check the worker retry against the complete original report and source graph.

Run from the repository root. No changes are made to plans or source files.
"""
import json
import re
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
cloud = here.parents[1]
sys.path.insert(0, str(cloud))
from rocq_dependencies import plan, uncomment
from rocq_group_report import report
from rocq_incremental import need
from rocq_plan_delta import digest, encode, pack, unpack

native = Path('/workspace/.proof-native')
evidence = here.parent
original = evidence / 'agua-worker-rules-audit-v4'
cost = evidence / 'agua-worker-import-cost-v1'
base = (evidence / 'agua-elf-request-rows-v1/plan.json').read_bytes()
via = (evidence / 'agua-output-report-v1/delta.json').read_bytes()
need(digest(via) == '5a54cf249d839a99958f0d35098d36e55241fb9f0fe7d6b2ca0140c0f09ddd10', 'via delta')
shared, _ = unpack(base, json.loads(via))
roots = [evidence / 'name-promotion-control-f7-independent-source-v2/generated-source-snapshots',
         native / 'linux-generated', native / 'checker-byte-groups-v1', native / 'checker-link-segments-v3']


def pinned(path, expected):
    data = path.read_bytes()
    need(digest(data) == expected, 'bad digest for ' + path.name)
    return json.loads(data)


QUALIFICATIONS = {
    "AguaLPendingRuleStartPromote": [
        [
            "Writes Levels)",
            "Writes AguaLArenaPromotionList.Levels)"
        ]
    ],
    "AguaLPendingRuleStartSlice": [
        [
            "= Levels.",
            "= AguaLArenaPromotionList.Levels."
        ],
        [
            "sliceBranch Levels)",
            "sliceBranch AguaLArenaPromotionList.Levels)"
        ],
        [
            "list_code Levels)",
            "list_code AguaLArenaPromotionList.Levels)"
        ],
        [
            "promoteList P Levels k",
            "promoteList P AguaLArenaPromotionList.Levels k"
        ]
    ],
    "AguaLPendingRuleStartHighCells": [
        [
            "unfold j in Base. lia.",
            "unfold j in Base |- *. lia."
        ]
    ]
}


def qualify(s, name):
    for a, b in QUALIFICATIONS[name]:
        need(s.count(a) == 1 and (b == a.replace('Levels', 'AguaLArenaPromotionList.Levels') or
                (a, b) == ('unfold j in Base. lia.', 'unfold j in Base |- *. lia.')),
             'unexpected replacement')
        s = s.replace(a, b)
    return s


def review():
    first = pinned(original / 'delta.json', '120957af9eefd78d4c67dfe03f570b99fda9270ab9be97ba7481b9f4070999e5')
    before = json.loads(unpack(shared, first)[0])
    q = pinned(evidence / 'agua-worker-rules-audit-v1/queries.json', 'c4c3c83afee8196ccbc06e75ebb7ab0aff1ae38bf7a56a0063db9ad3fd938c94')
    timing = pinned(cost / 'analysis.json', 'e971a0a71a7e07ab7b16262e021c7b7c16a8b901ca97781a83d2789421288d02')
    raw = (here / 'delta.json').read_bytes()
    delta = json.loads(raw)
    sources = unpack(shared, delta)
    trial = json.loads(sources[0])
    need(before['targets'] == trial['targets'] and len(trial['targets']) == 24, 'roots')
    old, current = before['modules'], trial['modules']
    need(len(current) == 6345 and current.keys() == old.keys(), 'module set')
    need(current[q['report']] == old[q['report']], 'query source')
    generated = report(q['queries'])
    need(digest(generated) == q['report_sha256'] == current[q['report']]['sha256']
         and generated == Path(current[q['report']]['path']).read_bytes(), 'report bytes')
    need(len(q['queries']) == 177 and sum(map(len, q['queries'].values())) == 618, 'coverage')
    changed = sorted(n for n in old if old[n] != current[n])
    need(set(changed) == set(json.loads((here / 'retry-plan.json').read_bytes())['reparsed']), 'edit inventory')
    need(all(current[n]['sha256'] == row['proposed_sha256'] for n, row in timing['candidate'].items()),
         'lost import reduction')
    need(set(changed) == set(QUALIFICATIONS), 'different change set')
    for n in changed:
        a, b = old[n], current[n]
        need(a['path'] == b['path'] == 'rocq/' + n + '.v', 'paths')
        prior = (native / original.name / (n + '.v')).read_bytes()
        edited = Path(b['path']).read_bytes()
        need(digest(prior) == a['sha256'] and digest(edited) == b['sha256'], 'source hashes')
        if n in timing['candidate']:
            candidate = timing['candidate'][n]
            need(b['sha256'] == candidate['proposed_sha256'] and
                 sorted(set(a['imports']) - set(candidate['removed'])) == b['imports'], 'cost edit ' + n)
        else:
            need(a['imports'] == b['imports'] and
                 qualify(prior.decode(), n) == edited.decode(), 'other changes ' + n)
        clean = uncomment(edited.decode())
        need(clean.count('Proof.') == clean.count('Qed.') == uncomment(prior.decode()).count('Proof.')
             and not re.search(r'\b(Admitted|Abort|admit|Axiom|vm_cast_no_check|native_cast_no_check)\b', clean),
             'proof inventory ' + n)
    need(sum(len(r['imports']) for r in current.values()) == 86784, 'import count')
    full = plan(trial['targets'], extra_roots=roots)
    need((encode(full), encode({n: r['sha256'] for n, r in full['modules'].items()})) == sources
         and encode(pack(shared, *sources)) == raw, 'full source plan')
    print(json.dumps(dict(changed=changed, source_hashes=len(current), imports=86784, targets=24,
                          files=177, queries=618, query_sha256=q['report_sha256'],
                          plan_sha256=digest(sources[0]), pins_sha256=digest(sources[1]),
                          proof_acceptance=False, full_port_complete=False), indent=2))


if __name__ == '__main__':
    review()
