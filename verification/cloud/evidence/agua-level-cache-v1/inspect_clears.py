"""Inspect the generated call order and counters used by the worker entry proof."""
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError('Enable assertions')

rocq = Path(__file__).resolve().parents[4] / 'rocq'
gen = Path('/workspace/.proof-native/linux-generated')
source = {}
for path in sorted(gen.glob('AguaCheckerSourcePart*.v')):
    part = path.read_text()
    for name, number in re.findall(r'\("([\w]+)",AguaCheckerSourceFn(\d+)\)', part):
        assert name not in source
        fragment = part.split('Definition AguaCheckerSourceFn' + number + ' ', 1)[1].splitlines()[1]
        source[name] = (number, fragment)
assert len(source) == 1819, len(source)


def calls(name):
    return re.findall(r'AguaL\.Call \[[^\]]*\] "([\w]+)"', source[name][1])


reset = (rocq / 'AguaLPendingLqReset.v').read_text()
lookups = re.findall(r'lookup AguaCheckerSourceProgram "([\w]+)" = Some AguaCheckerSourceFn(\d+)', reset)
assert lookups
for name, number in lookups:
    assert source[name][0] == number

clears = [('lq_clear', '116')]
for label, body in [('clearsBefore', calls('flush_caches')[:9]),
                    ('clearsAfter', calls('flush_caches')[10:]),
                    ('clearsEnter', calls('scratch_enter')[1:])]:
    definition = reset.split('Definition ' + label, 1)[1].split('].', 1)[0]
    items = re.findall(r'\("([\w]+)",(\d+)\)', definition)
    assert body == [name for name, value in items]
    clears.extend(items)

assert len(clears) == 15
for name, value in clears:
    seq = re.findall(r'\(W (\d+)%Z', source[name][1])
    assert seq == [value, '2', '0', '0', value, value, '1', str(int(value)+1), '0', '0'], (name, seq)
assert calls('flush_caches')[9] == 'lq_clear' and calls('scratch_enter')[0] == 'scratch_reset'
assert calls('scratch_drop') == ['flush_caches','scratch_reset']
assert calls('is_none') == ['tbl_grown','promote_new','scratch_drop'] and source['is_none'][0] == '0861'
assert calls('is_some')[-1] == 'scratch_drop' and calls('check_pending')[-1] == 'scratch_drop'
assert calls('par_compact') == ['fz_' + str(i) for i in range(61)]
for name in ['par_compact'] + calls('par_compact'):
    arrays = re.findall(r'AguaL\.(?:St64T?|St32T|Copy64|Copy8W) (?:\(AguaL\.(?:Plain|Tier) )?(\d+)%nat',
                        source[name][1])
    assert set(arrays) <= {'240'}
print('Checked', len(source), 'generated functions,', len(lookups), 'lookups and', len(clears), 'clear calls.')
print('Compaction, drop and reset order matched. Static only. full_port_complete=false')
