"""Recheck cumulative progress chunks, offline or against the original attempt."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ATTEMPT = '20261217T011415-2868830e4abb45f889aa6b240ae83199'
REQUEST = '4f0ad972a98258164c68bd38331824498dfb195bed0af5a3341dd57264f74918'
STREAMS = ('request.json', 'admission.json', 'command.log', 'samples.jsonl')


def need(ok, error):
    if not ok:
        raise ValueError(error)


def check(folder, attempt=None):
    rows = [json.loads(line) for line in (folder / 'index.jsonl').read_bytes().splitlines()]
    need(rows, 'empty progress index')
    state = {name: hashlib.sha256() for name in STREAMS}
    sizes = dict.fromkeys(STREAMS, 0)
    chunks = set()
    modules = set()
    samples, elapsed, peak, low, leader = 0, -1, 0, None, None
    last = utc = None
    if attempt:
        need(attempt.name == ATTEMPT, 'wrong attempt')
    for number, row in enumerate(rows):
        need(row['attempt'] == ATTEMPT and row['full_port_complete'] is False and
             row['recursive_kernel_checked'] is False, 'attempt or status')
        need(set(row['files']) == set(STREAMS), 'wrong streams')
        for name in STREAMS:
            entry = row['files'][name]
            if 'new_chunk' in entry:
                path = folder / f'{number:03d}-{name}.gz'
                need(entry['new_chunk'] == path.name, 'unexpected chunk name')
                chunks.add(path.name)
                data = gzip.decompress(path.read_bytes())
                need(data and (not number or name in ('command.log', 'samples.jsonl')), 'bad append')
                if attempt:
                    with (attempt / name).open('rb') as stream:
                        stream.seek(sizes[name])
                        need(stream.read(len(data)) == data, 'different live prefix ' + name)
                        if name.endswith('.json'):
                            need(not stream.read(1), 'longer immutable input')
                sizes[name] += len(data)
                state[name].update(data)
                if name in ('command.log', 'samples.jsonl'):
                    need(data.endswith(b'\n'), 'partial line')
                if name == 'command.log':
                    for start in re.findall(rb'^Checking library: ConLeche\.([A-Za-z0-9_]+)$', data, re.M):
                        last = start.decode()
                        need(last not in modules, 'repeated library')
                        modules.add(last)
                if name == 'samples.jsonl':
                    for line in data.splitlines():
                        sample = json.loads(line)
                        member, = sample['members']
                        key = tuple(member[k] for k in ('pid', 'ppid', 'pgrp', 'start_ticks'))
                        if leader is None:
                            leader = key
                        need(key == leader and sample['elapsed_seconds'] > elapsed, 'sample order or process')
                        samples += 1
                        elapsed = sample['elapsed_seconds']
                        utc = sample['memory']['utc']
                        peak = max(peak, member['rss_bytes'])
                        headroom = sample['memory']['effective_headroom_bytes']
                        low = headroom if low is None else min(low, headroom)
            need(0 < sizes[name] == entry['bytes'] and state[name].hexdigest() == entry['sha256'],
                 f'bad prefix {number} {name}')
        need(state['request.json'].hexdigest() == REQUEST, 'different checker request')
        need(0 < len(modules) <= 7117 and last == row['last_started'] and
             len(modules) == row['started'], 'module counts')
        actual = samples, elapsed, utc, peak, low
        need(samples > 0 and actual == (row['samples'], row['elapsed'], row['utc'], row['peak_rss'],
                                       row['low_headroom']), 'sample summary')
    need(chunks == {p.name for p in folder.glob('*.gz')}, 'unindexed chunk')
    print(len(rows), 'snapshots,', samples, 'samples,', len(modules), 'libraries started')
    print('Original attempt compared' if attempt else 'Offline checks only')
    print('Progress only. recursive_kernel_checked=false full_port_complete=false')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--attempt', type=Path)
    check(HERE, parser.parse_args().attempt)
