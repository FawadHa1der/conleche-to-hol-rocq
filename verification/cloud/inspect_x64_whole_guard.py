"""Compare GuardFile's literals, derived regions and loaded intervals to the archived ELF.

This is an external identity check. It never executes the archive, invokes
the compiler, or substitutes for a kernel receipt.
"""
import argparse
import json
from pathlib import Path
from struct import iter_unpack

import check_checker_elf_content as content
import inspect_x64_main_call as call
import inspect_x64_main_tail as tail
import inspect_x64_print_guard as guard
from checker_elf_metadata import check_header, extract, file_offset
from inspect_x64_decline_image import require, sha


def check(elf, groups, upstream, module):
    raw = elf.read_bytes()
    loads = check_header(extract(raw)['header'])
    root = content.LITERALS.parent
    src = module.read_text(encoding='ascii')
    for phrase in (
        'Definition filePins f := slice f 12400 1441908.',
        'Definition fileGap f := slice f 1494981 731.',
        'Definition slice f pos width := region f pos (Z.to_nat width).',
        'checker_slices_at : CheckerFile f text;',
        'caller_at : FileAt f 1494948 mainCall;',
        'continuation_at : FileAt f 1494953 continuation;',
        'guard_at : FileAt f 1495712 guard',
    ):
        require(src.count(phrase) == 1, 'missing or ambiguous ' + phrase)

    plan = json.loads(content.pinned(content.PLAN, content.PLAN_SHA))
    literals = dict(content.read_metadata(), text=content.read_text(groups, plan))
    content.compare(raw, literals)
    pins = (upstream / 'pins.bin').read_bytes()
    sources = {name: (root / (name + '.v')).read_text(encoding='ascii')
               for name in ('X64ELFMainCall', 'X64MainMoves', 'X64MainTail', 'X64PrintGuard')}
    caller = call.inspect(raw, loads, pins, call.read_pinned(upstream, call.REASONS),
                          (upstream / 'main.c').read_bytes(), sources['X64ELFMainCall'])
    cont = tail.inspect(raw, loads, sources['X64MainMoves'], sources['X64MainTail'])
    test = guard.inspect(raw, loads, sources['X64PrintGuard'])
    gap = raw[1494981:1495712]
    require(len(gap) == 731 and sha(gap) == test['gap_sha256'], 'gap identity')
    window = bytes.fromhex(cont['continuation']) + gap + bytes.fromhex(test['guard'])
    require(len(window) == 778 and sha(window) == test['window_sha256'], 'guard window')
    require('Definition entryWindow gap := continuation ++ gap ++ guard.'
            in sources['X64PrintGuard'], 'Rocq window order')
    # All four views must lie in the exact PT_LOAD
    # with the expected permissions and must avoid all relocation stores.
    sites = [(slot, slot + 8) for slot, _, _ in iter_unpack('<QQq', literals['relas'])]
    views = {}
    for name, pos, va, flags, data in (
            ('pins', 12400, 12400, 4, pins),
            ('call', 1494948, 1499044, 5, call.call_bytes(sources['X64ELFMainCall'])),
            ('window', 1494953, 1499049, 5, window),
            ('text', 1496380, 1500476, 5, literals['text'])):
        require(file_offset(loads, va, len(data), flags) == pos, name + ' offset')
        require(all(hi <= va or va + len(data) <= lo for lo, hi in sites), name + ' relocation')
        require(raw[pos:pos + len(data)] == data, name + ' literal mismatch')
        views[name] = dict(file_offset=pos, virtual_address=va, loaded_at=4194304 + va,
                           flags=flags, size=len(data), sha256=sha(data))

    rebuilt = bytearray(raw)
    for pos, data in [(1494953, window), (12400, pins), (1494948, bytes.fromhex(caller['call_bytes']))]:
        rebuilt[pos:pos + len(data)] = data
    for name in ('header', 'relas', 'text', 'dynamic'):
        pos = content.OFFSET[name]
        rebuilt[pos:pos + len(literals[name])] = literals[name]
    require(raw == rebuilt, 'guard overlay changed the file')
    return dict(scope='static_whole_guard_file', file_bytes=len(raw), elf_sha256=sha(raw),
                rebuilt_sha256=sha(rebuilt), gap_sha256=sha(gap), gap_bytes=len(gap),
                manifest_sha256=content.PLAN_SHA, module_sha256=sha(module.read_bytes()),
                relocation_stores=len(sites), loaded_views=views, load_bias=4194304,
                proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--elf', type=Path, required=True)
    p.add_argument('--groups', type=Path, required=True)
    p.add_argument('--con-agua', type=Path, default=Path('/workspace/upstream-con-agua'))
    p.add_argument('--module', type=Path, default=content.LITERALS.with_name('AguaLELFWholeImage.v'))
    args = p.parse_args()
    print(json.dumps(check(args.elf, args.groups, args.con_agua, args.module), indent=2, sort_keys=True))
