"""Append compressed progress to a reviewed request. No kernel verdict here."""
from contextlib import ExitStack
import fcntl
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile

STREAMS = ('request.json', 'admission.json', 'command.log', 'samples.jsonl')
LINE_LIMIT = 1 << 20
BLOCK = 1 << 16
LIBRARY = re.compile(rb'Checking library: ConLeche\.([A-Za-z0-9_]+)\n')


def need(ok, message):
    if not ok:
        raise ValueError(message)


def records(stream, remaining):
    """Read only newline-terminated records in the initial byte range."""
    while remaining:
        line = stream.readline(min(remaining, LINE_LIMIT + 1))
        need(0 < len(line) <= LINE_LIMIT, 'short read or excessive line')
        remaining -= len(line)
        if not line.endswith(b'\n'):
            need(not remaining, 'short record')
            break
        yield line


def compare(stream, chunk, digest):
    """Reconstruct each recorded byte, checking it against the live prefix."""
    with gzip.open(chunk, 'rb') as unpacked:
        while data := unpacked.read(BLOCK):
            need(stream.read(len(data)) == data, 'different live prefix')
            digest.update(data)


def append(folder, attempt, request, modules):
    """Require one existing independently reviewed snapshot as the anchor."""
    index = folder / 'index.jsonl'
    with index.open('r+b') as journal, tempfile.TemporaryDirectory(dir=folder) as tmp:
        fcntl.flock(journal, fcntl.LOCK_EX | fcntl.LOCK_NB)
        rows = [json.loads(line) for line in journal]
        need(rows and not (attempt / 'receipt.json').exists(), 'unanchored or completed')
        need(all(r['attempt'] == attempt.name and set(r['files']) == set(STREAMS)
                 and r['recursive_kernel_checked'] is False and r['full_port_complete'] is False
                 for r in rows), 'wrong attempt or status')
        row = dict(attempt=attempt.name, files={}, recursive_kernel_checked=False,
                   full_port_complete=False)
        additions = []
        used = set()
        seen = set()
        count, peak, low, elapsed, identity = 0, 0, None, -1, None
        for name in STREAMS:
            digest = hashlib.sha256()
            with (attempt / name).open('rb') as live:
                size = os.fstat(live.fileno()).st_size
                for i, earlier in enumerate(rows):
                    entry = earlier['files'][name]
                    if 'new_chunk' in entry:
                        leaf = f'{i:03d}-{name}.gz'
                        need(entry['new_chunk'] == leaf and (not i or not name.endswith('.json')),
                             'unexpected chunk')
                        compare(live, folder / leaf, digest)
                        used.add(leaf)
                    need(live.tell() == entry['bytes'] and digest.hexdigest() == entry['sha256'],
                         'invalid prior digest')
                start = live.tell()
                need(start <= size, 'live file shrank')
                if name.endswith('.json'):
                    need(start == size, 'immutable input grew')
                    if name == 'request.json':
                        need(digest.hexdigest() == request, 'different kernel request')
                    row['files'][name] = dict(bytes=start, sha256=digest.hexdigest())
                    continue
                live.seek(0)
                leaf = f'{len(rows):03d}-{name}.gz'
                dest = Path(tmp) / leaf
                prefix = hashlib.sha256()
                end = 0
                with ExitStack() as stack:
                    raw = stack.enter_context(dest.open('xb'))
                    packed = stack.enter_context(gzip.GzipFile(filename='', fileobj=raw, mode='wb',
                                                              compresslevel=6, mtime=0))
                    for line in records(live, size):
                        if end < start:
                            need(end + len(line) <= start, 'prior prefix ends mid-record')
                            prefix.update(line)
                        else:
                            packed.write(line)
                        end += len(line)
                        if name == 'command.log':
                            match = LIBRARY.fullmatch(line)
                            if match:
                                library = match[1].decode()
                                need(library in modules and library not in seen, 'unknown or repeated module')
                                seen.add(library)
                                row['last_started'] = library
                        else:
                            sample = json.loads(line)
                            member, = sample['members']
                            key = tuple(member[k] for k in ('pid', 'ppid', 'pgrp', 'start_ticks'))
                            if identity is None:
                                identity = key
                            need(identity == key and sample['elapsed_seconds'] > elapsed,
                                 'sample identity or order')
                            count += 1
                            elapsed = sample['elapsed_seconds']
                            utc = sample['memory']['utc']
                            peak = max(peak, member['rss_bytes'])
                            available = sample['memory']['effective_headroom_bytes']
                            low = available if low is None else min(low, available)
                need(end >= start and prefix.digest() == digest.digest(), 'changed prior prefix')
                row['files'][name] = entry = dict(bytes=end)
                if end > start:
                    live.seek(start)
                    compare(live, dest, digest)
                    need(live.tell() == end, 'appended size')
                    entry['new_chunk'] = leaf
                    additions.append(dest)
                entry['sha256'] = digest.hexdigest()
        need(used == {p.name for p in folder.glob('*.gz')}, 'unindexed chunks')
        need(count > rows[-1]['samples'] and seen, 'no new complete sample or no project library')
        row.update(started=len(seen), samples=count, elapsed=elapsed, utc=utc,
                   peak_rss=peak, low_headroom=low)
        need(not (attempt / 'receipt.json').exists(), 'finished while reading')
        for dest in additions:
            os.link(dest, folder / dest.name)
        journal.write((json.dumps(row, sort_keys=True) + '\n').encode())
        journal.flush()
        os.fsync(journal.fileno())
        return row

def main():
    import check
    from resource import getrusage, RUSAGE_SELF
    folder = Path(__file__).resolve().parent
    build = Path('/workspace/.proof-native') / folder.parent.name
    attempt = build / 'evidence' / check.ATTEMPT
    review = (folder.parent / 'inspect-start.log').read_text().splitlines()
    need('Request SHA256 ' + check.REQUEST in review, 'missing verified request')
    spec = (folder.parent / 'origins.json').read_bytes()
    need(hashlib.sha256(spec).hexdigest() == '44545982250a52006e951a21c6fb17b187cd6522861eda88f27b251af8cc281c', 'selection digest')
    data = (build / 'source-pins.json').read_bytes()
    need(hashlib.sha256(data).hexdigest() == json.loads(spec)['source_pins_sha256'], 'wrong pins')
    modules = set(json.loads(data))
    need(len(modules) == 7721, 'inventory')
    row = append(folder, attempt, check.REQUEST, modules)
    print({k: v for k, v in row.items() if k != 'files'})
    print('Recorder maximum RSS KiB', getrusage(RUSAGE_SELF).ru_maxrss)


if __name__ == '__main__':
    main()
