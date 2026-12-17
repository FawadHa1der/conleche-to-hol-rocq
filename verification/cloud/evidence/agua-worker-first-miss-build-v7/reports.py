"""Verify the ordered query roster. A successful check covers compiler
reports only. No theorem acceptance or recursive audit is recorded here.
"""
import sys
import json
from pathlib import Path
from hashlib import sha256

here = Path(__file__).resolve().parent.parent / 'agua-worker-first-miss-build-v1'
cloud = here.parents[1]
sys.path.insert(0, str(cloud))
if sha256((cloud/'rocq_report_extension.py').read_bytes()).hexdigest() != 'ed73ee18ea68db37d87a37f3d389b56f13afd1910ccc53261f4606efa427cf88':
    raise RuntimeError('report extension pin')
from rocq_report_extension import verify
from rocq_joint_review import pinned
from rocq_incremental import need

prior = pinned((here.parent/'agua-worker-presize-build-v2/coverage.json').read_bytes(),
               'e53264a9d5e3d839952e8aafb29e518d153a11cc7c28ae765e0e4e538b19a7c5')
queries = pinned((here/'queries.json').read_bytes(),
                 '94ce5ce18723cd7352456f52262839f89c9c6238fd01433f74e3e81bbe08de3f')
builds = {
    "agua-worker-first-miss-build-v1": "dffaaf5d5ececccd34daa1451d93b1aef8bb0fb1a0f729ac81ad22e003442980",
    "agua-worker-first-miss-build-v2": "ab5d2282630e1ee731199f36dbc0fee79f259cfa6ef483e328d85f178f6b6313",
    "agua-worker-first-miss-build-v3": "e7d345d7ad7b22cbb34dcf70946cf8904ec7131162a2af1561f265613c824e32",
    "agua-worker-first-miss-build-v4": "1628310d3742ef928cd8c84487661a8bf8dc0cb0711b8535d261f3b1fd6938ec",
    "agua-worker-first-miss-build-v5": "75f5e060bf1203a31eccc41d9f7c33c94fb14bb0af86874fca4d50a1a4feeb61",
    "agua-worker-first-miss-build-v6": "908a1cbe6137e0003ec8f35c595df9d8d404194f9407c8d41b92382d896717f1",
    "agua-worker-first-miss-build-v7": "e9592d556221a5118aadfc7d70b08236f8651fe6a4eb8ada4f2c5c48e97781d6"
}
original = 'agua-worker-first-miss-build-v1'
catalogue = pinned((here/'comparison.json').read_bytes(), builds[original])
direct = [
    "AguaLPendingRuleDeclKeep",
    "AguaLPendingRuleHeaders",
    "AguaLPendingRulePublish",
    "AguaLPendingRuleBasis",
    "AguaLPendingRuleBasisRom",
    "AguaLPendingRuleRomSpan",
    "AguaLPendingRuleRomCi",
    "AguaLPendingRuleRomRow",
    "AguaLPendingRuleRomResolved"
]
expected = [30,394,2249,"d54e1413bcfd607fcb1988f5313d1403174a79ceec03dd376bc4d8b11f4959aa"]
build = selection = None
if sys.argv[1:] != ['--preview']:
    need(len(sys.argv) == 3 and sys.argv[1] == '--finish' and sys.argv[2] in builds, 'unlisted build')
    build = sys.argv[2]
    selection = build, pinned((here.parent/build/'comparison.json').read_bytes(), builds[build])
result = verify(prior, catalogue, queries, direct, expected, build=build, selection=selection)
print(json.dumps(result, indent=2, sort_keys=True))
