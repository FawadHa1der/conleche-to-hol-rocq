"""Inspect the pinned concrete Stop and Call nodes. This does not check any proof."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
sys.path.insert(0, str(HERE.parents[1]))
import checker_verdict_data as data


def require(test, explanation):
    if not test:
        raise ValueError(explanation)


def main():
    plan = json.loads((HERE / 'plan.json').read_bytes())['modules']
    names, bodies = {}, {}
    for i in range(57):
        part = plan[f'AguaCheckerSourcePart{i:03}']
        raw = (REPO / part['path']).read_bytes()
        require(sha256(raw).hexdigest() == part['sha256'], part['path'])
        text = raw.decode()
        entries = re.findall(r'\("(\w+)",AguaCheckerSourceFn(\d+)\)', text)
        rows = re.findall(r'Definition AguaCheckerSourceFn(\d+) : [^\n]+\n  (.+)\.', text)
        require(len(rows) == len(entries) == text.count('Definition AguaCheckerSourceFn'),
                'function syntax')
        for (name, idx), (no, body) in zip(entries, rows, strict=True):
            require(no == idx and name not in names and idx not in bodies, 'function order')
            names[name], bodies[idx] = idx, body
    root = REPO.parent / 'upstream-con-agua'
    nv = set(data.names(data.read_pinned(root, data.NAMES)))
    reasons = data.tags(data.read_pinned(root, data.REASONS))
    require(nv <= names.keys(), 'unbound names')
    stops, inside, calls, local = Counter(), Counter(), 0, 0
    for name, idx in names.items():
        body = bodies[idx]
        codes = re.findall(r'AguaL\.Stop \(AguaL\.Const \(W (\d+)%Z\)\)', body)
        callees = re.findall(r'AguaL\.Call \[[^]]*\] "(\w+)"', body)
        require(len(codes) == body.count('AguaL.Stop '), f'nonliteral abort in {name}')
        require(len(callees) == body.count('AguaL.Call '), f'unparsed call in {name}')
        calls += len(callees)
        for code in map(int, codes):
            number, tag = divmod(code, 4)
            require(number < len(reasons) and reasons[number] == tag, f'bad reason in {name}')
            stops[code] += 1
            if name in nv:
                require(tag == 0, f'verdict in {name}')
                inside[code] += 1
        if name in nv:
            require(set(callees) <= nv, f'external call from {name}')
            local += len(callees)
    print('all functions', len(names), 'calls', calls, 'aborts', stops.total(), 'codes', len(stops))
    print('sites for classes 0 through 3',
          [sum(v for k, v in stops.items() if k % 4 == i) for i in range(4)])
    print('no-verdict functions', len(nv), 'internal calls', local, 'class-zero aborts', inside.total())


if __name__ == '__main__':
    main()
