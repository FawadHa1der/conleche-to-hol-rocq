"""Report overlapping recursive inputs for the reader and worker drafts."""
from collections import deque
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from rocq_incremental import closure, validate_plan, need
from rocq_plan_delta import unpack, digest

E = HERE.parent
shared, _ = unpack((E/'agua-elf-request-rows-v1/plan.json').read_bytes(),
                   json.loads((E/'agua-output-report-v1/delta.json').read_bytes()))


def plan(folder):
    packed = json.loads((E / folder / 'delta.json').read_bytes())
    raw, pins = unpack(shared, packed)
    return (*validate_plan(json.loads(raw), json.loads(pins)), digest(raw))


def reach(entries, roots):
    modules = closure(entries, roots)
    groups = ['AguaCheckerInlineBatch', 'AguaCheckerCodeBatch', 'X64CheckerSegment', 'X64Artifact']
    return {'modules': len(modules), 'groups': {
        prefix: sum(m.startswith(prefix) for m in modules) for prefix in groups}}


def path(entries, first, last):
    queue = deque([[first]])
    seen = set()
    while queue:
        steps = queue.popleft()
        node = steps[-1]
        if node == last:
            return steps
        if node not in seen:
            seen.add(node)
            queue.extend(steps + [d] for d in entries[node]['imports'])
    raise ValueError('no path to ' + last)


order, entries, targets, sha = plan(HERE.name)
need(sha == 'f95ae7b6b742e38b4f5891664b5160f55a8c65c643efbf86d4f1e8f38a89f2fe', 'changed plan')
for prior in ['agua-ordered-effects-v8', 'agua-parent-effects-v1']:
    old_order, old, roots, _ = plan(prior)
    need(order[:len(old_order)] == old_order and targets[:len(roots)] == roots, 'changed prefix')
    need(old == {k: entries[k] for k in old} and closure(entries, roots) == old.keys(), 'old sources')

worker = 'AguaLPendingChildArrayOrdered'
reader = 'X64DriverRomParent'
audit_order, audit, audit_targets, _ = plan('agua-effects-audit-v2')
common = set(entries) & set(audit)
need(all(entries[m] == audit[m] for m in common), 'incompatible audit inputs')
combined = audit | entries
need(closure(combined, audit_targets + targets) == combined.keys(), 'missing entries')
print(json.dumps({
    'reader': reach(entries, [reader]), 'worker': reach(entries, [worker]),
    'draft': reach(entries, targets), 'audit': reach(audit, audit_targets),
    'shared': len(common), 'union': reach(combined, audit_targets + targets),
    'paths': [path(entries, worker, name) for name in (
        'AguaCheckerInlineBatch056', 'AguaCheckerCodeBatch056', 'X64CheckerSegment032')],
    'proof_acceptance': False, 'full_port_complete': False,
}, indent=2))
