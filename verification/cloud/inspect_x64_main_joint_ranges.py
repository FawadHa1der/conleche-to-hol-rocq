"""Independently check the fallback witness and the combined overlay, without execution."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import json
import re

import inspect_x64_request_image as request
from inspect_x64_main_setup import ELF_SHA, meta, one, require, sha


INPUTS = (
    'AguaLELFCallerStack X64ELFSparse X64CallerBytes X64ELFMainCall X64OutputBytes '
    'X64MainReadFallback X64MainReadSize X64MainReadStart X64MainReadRequest '
    'X64MainMapReturn X64MainReadNop X64MainReadEOF X64MainGrowCode X64MainReadBack '
    'X64MainRegionSetup X64MainRegionReturn X64MainLoop X64MainLoopEntry X64MainAdvance '
    'X64MainAdvise X64MainReadChain X64MainReadStep X64MainGrowCall X64MainLoopChain '
    'X64MainRegionDispatch X64MainRegionInput X64MainJointWitness'
).split()
WORD = r'AguaLELFCallerStack\.savedWord \(W (\w+)\)'
ITEM = r'(?:\w+|\(' + WORD.replace(r'(\w+)', r'\w+') + r'\))'


def sources(folder, root=meta.SOURCE.parent):
    def read(dirpath, name):
        return request.compact((dirpath / (name+'.v')).read_text('ascii'))
    src = ' '.join(read(root, name) for name in INPUTS)
    return src, read(folder, 'X64MainJointRanges'), read(folder, 'X64MainJointRequest')


def evaluate(src, item):
    """Only accept the list constructors actually used by these literal modules."""
    word = re.fullmatch(WORD, item)
    if word:
        name = word[1]
        if name == 'regionSize':
            name = one(r'Definition regionSize : Z := (\d+)\.', src)
        return int(name).to_bytes(8, 'little')
    require(re.fullmatch(r'\w+', item), 'bad reference ' + item)
    body = one(r'Definition ' + item + r' := ([^.]+)\.', src)
    if re.fullmatch(r'\[B \d+(?:; *B \d+)*\]', body):
        return bytes(map(int, re.findall(r'B (\d+)', body)))
    out = bytearray()
    for arg in body.split(' ++ '):
        arg = arg.removeprefix('(').removesuffix(')')
        parts = arg.split(' :: ')
        for term in parts[:-1]:
            require(re.fullmatch(r'B \d+', term), 'bad byte ' + term)
            out.append(int(term[2:]))
        out.extend(evaluate(src, parts[-1]))
    return bytes(out)


def requirements(src, name='FileRanges'):
    body = one(r'Definition ' + name + r' f := (.+?)\. ', src)
    rows = []
    for clause in body.split(' /\\ '):
        if clause.startswith('FileAt '):
            match = re.fullmatch(r'FileAt f (\d+) (' + ITEM + ')', clause)
            require(match, 'unexpected range ' + clause)
            rows.append((int(match[1]), match[2][1:-1] if match[2].startswith('(') else match[2]))
        else:
            require(re.fullmatch(r'\w+ f', clause), 'unexpected predicate ' + clause)
            rows.extend(requirements(src, clause[:-2]))
    return rows


def pieces(ranges, group):
    body = one(r'Definition ' + group + r' : list piece := \[(.+?)\]\.', ranges)
    rows = []
    for field in body.split('; '):
        match = re.fullmatch(r'\((\d+),(' + WORD.replace(r'(\w+)', r'\w+') + r'|\w+)\)', field)
        require(match, 'unexpected slice ' + field)
        rows.append((int(match[1]), match[2]))
    return rows


def compare(elf, rows):
    loads = meta.check_header(elf[:680])
    cursor = 0
    restored = bytearray(elf)
    for a, name, payload in rows:
        end = a+len(payload)
        require(cursor <= a < end, 'overlap or empty ' + name)
        require(any(lo <= a and end <= hi for lo, hi in request.ROOM), 'reserved ' + name)
        if 1493438 <= a < 1494775 or name in ('returnAccept', 'selectText', 'phaseAText', 'serialText', 'mainCall'):
            data = a < 1493968
            offset = meta.file_offset(loads, a if data else a+4096, len(payload), 4 if data else 5)
            require(offset == a, 'segment offset ' + name)
        require(elf[a:end] == payload, 'bytes ' + name)
        restored[a:end] = payload
        cursor = end
    require(restored == elf, 'overlay changed ELF')


def inspect(elf, src, ranges, merged):
    require('Definition savedWord v := map (fun i => byteAt i (U v)) (seq 0 8).' in src, 'word layout')
    require('| (a,bs) :: rest => putSlice a bs (overlay rest other)' in src, 'putSlice')
    for expression in ('mainPieces := setupPieces ++ dispatchPieces',
                       'withMain other := File 2711704 (overlay mainPieces other)',
                       'demoFile := withMain (fun _ => B 0)'):
        require('Definition ' + expression + '.' in ranges, 'assembly ' + expression)
    require('Definition combined := setupPieces ++ X64ELFRequestPieces.pieces.' in merged and
            'Definition requestFile other text := rebuild combined other text.' in merged, 'combined assembly')
    prefix = pieces(ranges, 'setupPieces')
    dispatch = pieces(ranges, 'dispatchPieces')
    actual = prefix+dispatch
    expected = Counter(requirements(src))
    require(len(prefix) == 18 and len(dispatch) == 5 and len(set(actual)) == 23, 'piece count')
    require(expected == Counter(actual) + Counter([(1494496, 'readText')]), 'FileRanges mismatch')
    records = [(pos, name, evaluate(src, name)) for pos, name in actual]
    compare(elf, records)
    hint = records[17]
    require(hint[:2] == (1494731, 'hintText') and len(hint[2]) == 44 and hint[2][-2:] == bytes.fromhex('ebc9')
            and dispatch[0][0] == 1494775, 'resume and select boundary')
    require(records[-1] == (1495782, 'returnAccept', b'\xc3') and
            evaluate(src, 'outputText')[51:52] == records[-1][2], 'embedded RET')
    require(sha(elf) == ELF_SHA, 'ELF digest')
    return records


def check(elf, folder, upstream):
    source = sources(folder)
    rows = inspect(elf, *source)
    old = request.collect(elf, upstream, request.PIECES.read_text('ascii'))
    require(len(old) == 345, 'request count')
    joint = sorted(rows[:18] + old)
    compare(elf, joint)
    for pos, name, data in rows[18:]:
        owners = [(a, label, payload) for a, label, payload in old if a <= pos and pos+len(data) <= a+len(payload)]
        require(len(owners) == 1, 'shared range ' + name)
        a, label, payload = owners[0]
        require(label == ('outputText' if name == 'returnAccept' else name)
                and payload[pos-a:pos-a+len(data)] == data, 'shared bytes ' + name)
    return dict(scope='static_x64_joint_ranges', proof_acceptance=False, full_port_complete=False,
                elf_sha256=sha(elf), ranges_source_sha256=sha((folder/'X64MainJointRanges.v').read_bytes()),
                request_source_sha256=sha((folder/'X64MainJointRequest.v').read_bytes()),
                requirements=24, unique_slices=len(rows), unique_bytes=sum(len(data) for _, _, data in rows),
                merged_slices=len(joint), merged_bytes=sum(len(data) for _, _, data in joint),
                slices=[dict(offset=a, literal=name, size=len(data)) for a, name, data in rows])


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--elf', required=True, type=Path)
    parser.add_argument('--upstream', required=True, type=Path)
    parser.add_argument('--folder', type=Path, default=meta.SOURCE.parent)
    args = parser.parse_args()
    print(json.dumps(check(args.elf.read_bytes(), args.folder, args.upstream), indent=2))
