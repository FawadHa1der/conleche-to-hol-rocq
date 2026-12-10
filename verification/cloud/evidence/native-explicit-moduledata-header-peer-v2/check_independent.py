"""Independent finite fictional-data and source checks; no Lean execution."""
from pathlib import Path
import hashlib
import itertools
import json
import re
import runpy

HERE = Path(__file__).resolve().parent
CLOUD = HERE.parents[1]
AUTHOR = CLOUD / 'evidence/native-explicit-moduledata-header-source-v2'
PROVIDER = CLOUD / 'evidence/native-explicit-e7-provider-plan-source-v2/provider_plan.py'
assert hashlib.sha256(PROVIDER.read_bytes()).hexdigest() == 'd83988cf29e75f08e0b701e4b43ce39832148e4e0d49996c729903f39a552ed2'
validator = runpy.run_path(str(PROVIDER))
checks = []

def checked(label, condition):
    assert condition, label
    checks.append(label)

def admitted_components(parts):
    # Separately authored direct specification, independent of the author's
    # iterative Name mirror. Python strings here stand for valid Lean strings.
    return (1 <= len(parts) <= 128 and all(
        1 <= len(part.encode('utf-8')) <= 255 and
        all(ord(ch) not in {0, 46, 47, 92} for ch in part)
        for part in parts))

def provider_accepts(parts):
    try:
        validator['module_name'](parts, 'owned fictional peer value')
        return True
    except validator['PlanError']:
        return False

component_cases = [
    '', '.', '..', 'a.b', 'a/b', 'a\\b', '\x00', 'a\x00b',
    'x', ' ', '\n', ':', 'é', '😀', 'é' * 127 + 'x',
    'é' * 128, '😀' * 63 + 'xyz', '😀' * 64,
    'a' * 255, 'a' * 256,
]
for i, component in enumerate(component_cases):
    checked('component agreement ' + str(i),
            admitted_components([component]) == provider_accepts([component]))
for count in (0, 1, 2, 127, 128, 129):
    parts = ['Part'] * count
    checked('component-count agreement ' + str(count),
            admitted_components(parts) == provider_accepts(parts))

valid_parts = [['é', '😀'], ['A', 'B', 'A'], [' ', ':', '\n']]
for i, parts in enumerate(valid_parts):
    joined = validator['module_name'](parts, 'fictional structural components')
    checked('order/duplicate/separator roundtrip ' + str(i), joined.split('.') == parts)

rows = []
for import_all, exported, meta in itertools.product((False, True), repeat=3):
    rows.append({'module': ['A', 'B'], 'importAll': import_all,
                 'isExported': exported, 'isMeta': meta})
status, returned = validator['header']({'isModule': False, 'imports': rows + rows[:1]}, 'fictional flags')
checked('all flags/order/duplicate occurrences', status is False and returned == [
    ('A.B', row['isExported'], row['isMeta'], row['importAll']) for row in rows + rows[:1]])
for key in ('module', 'importAll', 'isExported', 'isMeta'):
    incomplete = dict(rows[0]); incomplete.pop(key)
    try:
        validator['header']({'isModule': True, 'imports': [incomplete]}, 'missing key')
    except validator['PlanError']:
        checked('missing import key rejected ' + key, True)
    else:
        raise AssertionError('missing key accepted: ' + key)

source = (AUTHOR / 'ModuleDataHeader.lean').read_text()
old = (CLOUD / 'evidence/native-explicit-moduledata-header-peer-v1/reviewed-ModuleDataHeader.lean').read_text()
strip_comments = lambda text: re.sub(r'/\-.*?\-/', '', text, flags=re.S)
expected = strip_comments(old).replace('open Lean\n', '')
for name in ('Name', 'Import', 'ModuleData', 'Json'):
    expected = re.sub(r'\b' + name + r'\b', '_root_.Lean.' + name, expected)
checked('only qualification/removal/comment changes to reviewed Lean algorithm',
        expected.split() == strip_comments(source).split())
checked('namespace ambiguity removed',
        not re.search(r'(?<![\w.])(Name|Import|ModuleData|Json)\b', strip_comments(source)))
checked('all twenty theorem names conserved',
        re.findall(r'^theorem (\w+)', source, re.M) == re.findall(r'^theorem (\w+)', old, re.M))
checked('no open Lean in successor', 'open Lean' not in strip_comments(source))
checked('typed value caller construction documented',
        'caller-constructed' in source and 'unsatisfied authentication obligation' in source)

record = {'schema': 'native_explicit_moduledata_header_independent_checks_v2',
          'checks': checks, 'check_count': len(checks),
          'source_sha256': hashlib.sha256(source.encode()).hexdigest(),
          'provider_sha256': hashlib.sha256(PROVIDER.read_bytes()).hexdigest(),
          'scope': 'Independent finite source conservation and fictional Python data checks only; no Lean semantic execution or formal JSON correspondence',
          'elaboration_tested': False, 'actual_provider_authenticated': False,
          'proof_complete': False, 'native_correspondence_complete': False,
          'full_port_complete': False}
with (HERE / 'independent-checks.json').open('x') as output:
    json.dump(record, output, indent=2, sort_keys=True); output.write('\n')
print(json.dumps({'check_count': len(checks), 'source_sha256': record['source_sha256'],
                  'elaboration_tested': False, 'full_port_complete': False}, sort_keys=True))
