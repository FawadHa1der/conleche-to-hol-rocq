"""Compare pending worker sources against the prior build, without a compiler."""
import hashlib
import json
from pathlib import Path
import re
import sys
import tarfile

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1]))
from rocq_dependencies import uncomment
from rocq_plan_delta import unpack
from rocq_incremental import closure

previous = 'main-stop-install-drain-v1'
race = 'main-stop-race-v2'
base = (here.parent / 'main-stop-selected-v2/plan.json').read_bytes()


def read_plan(folder):
    delta = json.loads((folder / 'delta.json').read_bytes())
    return json.loads(unpack(base, delta)[0])


def sha(data):
    return hashlib.sha256(data).hexdigest()


def archive(folder):
    path = here.parent / folder / 'build.tar.gz'
    assert sha(path.read_bytes()) == path.with_suffix('.gz.sha256').read_text().split()[0]
    return tarfile.open(path)


def markers(ar, name):
    return {Path(m.name).stem for m in ar if m.name.startswith(name + '/compiled/') and m.isfile()}


def expand(text, deps):
    # In this selection every alias occupies a single line. Mask comments
    # and strings before matching, then transform only those exact ranges.
    # These files have no nested comments or delimiters inside quotes.
    clean, n = re.subn(r'\(\*.*?\*\)', lambda m: ' ' * len(m.group()), text, flags=re.S)
    assert n == text.count('(*') == text.count('*)')
    clean = uncomment(clean)
    assert clean.isascii() and len(clean) == len(text)
    table = {}
    edits = []
    for m in re.finditer(r'^Module (\w+)\s*:=\s*(\w+)\.\n', clean, re.M):
        alias, target = m.groups()
        assert alias not in table and target in deps and m.group() == text[m.start():m.end()]
        table[alias] = target
        edits.append((m.start(), m.end(), ''))
    assert len(table) and len(re.findall(r'^Module ', clean, re.M)) == len(table) + 1
    for m in re.finditer(r"(?<![\w.'])(\w+)(?=\.[a-zA-Z_])", clean):
        if m.group() in table:
            assert m.start() > edits[len(table) - 1][1]
            edits.append((m.start(), m.end(), table[m.group()]))
    for start, end, value in reversed(edits):
        text = text[:start] + value + text[end:]
    return text, len(table), len(edits) - len(table)


old = read_plan(here.parent / previous)
new = read_plan(here)
assert new['targets'] == old['targets'][-2:] + old['targets'][:-2]
entries = new['modules']
assert entries.keys() == old['modules'].keys()
with archive(previous) as ar, archive(race) as prior:
    ready = markers(ar, previous) | markers(prior, race)
    assert closure(entries, ready) == ready and len(ready) == 1762
    count = aliases = references = 0
    for name, row in sorted(entries.items()):
        before = old['modules'][name]
        assert dict(row, sha256=before['sha256']) == before
        if before == row:
            continue
        assert name not in ready and row['path'] == f'rocq/{name}.v'
        data = ar.extractfile(f'{previous}/{name}.v').read()
        assert sha(data) == before['sha256']
        result, a, r = expand(data.decode(), row['imports'])
        assert sha(result.encode()) == row['sha256'], name
        count += 1
        aliases += a
        references += r
assert (count, aliases, references) == (20, 274, 1670)
print(len(entries), 'modules,', sum(len(v['imports']) for v in entries.values()), 'imports')
print(len(ready), 'prior markers,', len(entries) - len(ready), 'pending')
print(count, 'source changes reproduced,', aliases, 'aliases,', references, 'references')
print('Static comparison only. full_port_complete=false')
