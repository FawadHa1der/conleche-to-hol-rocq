"""Compare the draft's two literals and branch offsets with the recorded PIE text."""
from hashlib import sha256
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROC = HERE.parents[3] / 'rocq'
TABLE = HERE.parent / 'x64-whole-layout-v1/layout.json'
ARTIFACT = Path('/workspace/.proof-native/x64-whole-layout-v1')


def need(condition, what):
    if not condition:
        raise ValueError(what)


def check():
    raw = TABLE.read_bytes()
    need(sha256(raw).hexdigest() == '46e6a472d87d75571260418841faae783fdea9d8ab85101c6ba00c7346cf2314',
         'wrong external inspection')
    layout = json.loads(raw)
    code = (ARTIFACT / 'text.bin').read_bytes()
    need(sha256(code).hexdigest() == layout['tables_sha256']['text.bin'], 'wrong text')
    start = 2249832
    error = 1763547
    for module, name, addr in [('X64InternNanonBytes', 'nanonPushPC', start),
                               ('X64CheckAPinBytes', 'pinErrorPC', error)]:
        need(f'Definition {name} b := W (b + {addr}).' in (ROC / (module+'.v')).read_text(), name)
    offset = start - layout['text_virtual_address']
    src = (ROC / 'X64NanonPushBytes.v').read_text()
    for key, pos, length in [('front', 0, 363), ('tail', 2871, 22)]:
        data, = re.findall(r'Definition '+key+r' : list Z := \[([\s\d;]+)\]\.', src)
        literal = bytes(map(int, data.split(';')))
        need(len(literal) == length and literal == code[offset+pos:offset+pos+length], key)
        print(key, start+pos, length, sha256(literal).hexdigest())
    rows = re.findall(r'^Lemma op_(\d+) b : Row b (\d+) (\d+) (.+)\.$', src, re.M)
    used = [int(i) for unit in ['Head','Insert','Return'] for i in
            re.findall(r'\(op_(\d+) b\)', (ROC / f'X64NanonPush{unit}.v').read_text())]
    need(len(rows) == 68 and used == [int(r[0]) for r in rows], 'step sequence')
    branches = []
    cursor = 0
    for name, here, width, op in rows:
        size = int(width)
        need(name == here and int(here) == cursor and 0 < size <= 15, name)
        piece = code[offset+cursor:offset+cursor+size]
        after = cursor + size
        if 'Jump' in op:
            relative = int.from_bytes(piece[2 if piece[0] == 15 else 1:], 'little', signed=True)
            target = after + relative
            prefix = '(pinErrorPC b)' if start+target == error else f'(pushPC b {target})'
            need(op.startswith(prefix+' '), 'branch target '+name)
            branches.append((cursor,target))
            if start+target != error:
                after = target
        cursor = after
    need(cursor == 2893 and rows[-1][3].endswith(' Ret') and len(branches) == 8, 'return')
    print(len(rows), 'selected instruction rows and', len(branches), 'branch destinations')
    print('Source comparison only. proof_acceptance=false full_port_complete=false')


if __name__ == '__main__':
    check()
