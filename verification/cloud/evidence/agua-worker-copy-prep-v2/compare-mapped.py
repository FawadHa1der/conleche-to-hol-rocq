"""Check the new reader segment against linked block 362 and the prior PIE comparison digest."""
from pathlib import Path
import hashlib
import json
import re

NATIVE = Path('/workspace/.proof-native')


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    pins = json.loads((NATIVE / 'agua-worker-reader-joined-v1/source-pins.json').read_bytes())

    def previous(name, group=False):
        base = 'checker-byte-groups-v1' if group else 'checker-link-segments-v3'
        data = (NATIVE / base / (name + '.v')).read_bytes()
        check(sha(data) == pins[name], 'changed source ' + name)
        return data.decode()

    link = previous('X64CheckerLink')
    program = link.split('Definition checkerBlocks : list block :=',1)[1].split('.',1)[0]
    check(re.sub(r'\s+', '', program) == '++'.join(f'blocks{i:03d}' for i in range(46)),
          'unexpected checker block order')
    current = 1500476
    for i in range(37):
        proof = previous(f'X64CheckerSegment{i:03d}')
        first, last = re.findall(
            rf'Theorem group{i:03d} : Segment 1500476 (\d+) (\d+)\s+blocks{i:03d} ', proof)[0]
        check(int(first) == current < int(last), 'nonconsecutive group')
        if i < 36:
            current = int(last)

    group = previous('X64CheckerGroup036', True)
    names = re.findall(r'X64CheckerBytes(\d+)\.linkedBlock',group.split('Definition blocks036 :')[1])
    check(names == [f'{i:04d}' for i in range(360,370)], 'group ordering')
    for n in ('0360','0361','0362'):
        first, last = re.findall(
            rf'Lemma one{n} : Segment 1500476 (\d+) (\d+) \[X64CheckerBytes{n}\.linkedBlock\]',proof)[0]
        check(int(first) == current < int(last), 'nonconsecutive block')
        current = int(last)
    check((first,last) == ('2436435','2438512'), 'block interval')

    row = group.split('Module X64CheckerBytes0362.')[1].split('End X64CheckerBytes0362.')[0]
    check('Definition startAddress : Z := 2436435.' in row and
          'Definition linkedBlock := X64LinkedBlocks.Block chunk0362 targets rows.' in row,
          'linked block')
    raw = row.split('Definition rows : list (list byte) := List.concat [',1)[1].split('].',1)[0]
    pieces = re.findall(r'map B \[([\d; ]+)\]', raw)
    check(len(pieces) == raw.count('map B'), 'undecoded row')
    chunk = b''.join(bytes(map(int,x.split(';'))) for x in pieces)
    check(len(chunk)==2077, 'chunk length')
    print('group 36, chunk 362,',len(chunk),'bytes',sha(chunk))
    segment = chunk[319:747]
    check(sha(segment) == 'c8b23cdabea01bab86aa757d5328b524d8f791f54d3cc74737f6389489b5ce9e',
          'different reader segment')
    print('reader segment',2436435+319,2436435+747,len(segment),'bytes',sha(segment))
    print('Source comparison only. proof_acceptance=false full_port_complete=false')


if __name__ == '__main__':
    main()
