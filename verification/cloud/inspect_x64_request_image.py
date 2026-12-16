"""Verify reconstruction of the pinned ELF from the 345 sparse pieces and checker.

This is a static byte comparison. It grants no compiler or kernel credit.
"""
import argparse
import json
from pathlib import Path
import re
from struct import pack

import check_checker_elf_content as content
import inspect_x64_caller as caller
import inspect_x64_main_call as call
import inspect_x64_main_tail as tail
import inspect_x64_plt as plt
import inspect_x64_print_guard as guard
import x64_output_literals as output
from inspect_x64_main_tail import literal, meta, one, require, sha
from rocq_dependencies import uncomment

PIECES = content.LITERALS.with_name('X64ELFRequestPieces.v')
ROOM = ((680, 1984), (2824, 12400), (1454308, 1496380), (2629074, 2629568))


def compact(source):
    return ' '.join(uncomment(source).split())


def verify_overlay(sparse, linked):
    room = ' || '.join(f'(({a} <=? fst x) && (limit x <=? {b}))' for a, b in ROOM)
    code = compact(sparse)
    for fragment in (
            'Definition room (x : piece) := ' + room + '.',
            'Definition checked xs := checkFrom 0 (ByOffset.sort xs).',
            '| (a,bs) :: rest => putSlice a bs (overlay rest other)',
            'Definition rebuild xs other text := checkerFileBytes (overlay (ByOffset.sort xs) other) text.'):
        require(code.count(fragment) == 1, 'overlay shape')
    require(compact(linked).count(
        'Definition linked (other : Z -> byte) := rebuild pieces other checkerText.') == 1,
        'linked file definition')
    content_code = compact(content.LITERALS.with_name('X64ELFContent.v').read_text())
    require(content_code.count('File 2711704 (putSlice 2629568 dynamic (putSlice 1496380 text '
                               '(putSlice 1984 relas (putSlice 0 header other))))') == 1, 'fixed overlay')


def verify_text_order(groups, plan, link):
    root = content.LITERALS.parent
    require('Definition checkerText := imageBytes checkerBlocks.' in
            compact((root / 'AguaLCheckerImage.v').read_text()), 'checker text definition')
    linked = compact((root / 'X64LinkedBlocks.v').read_text())
    require('Definition blockBytes b := List.concat (encodings b).' in linked and
            'match bs with [] => [] | b::rest => blockBytes b ++ imageBytes rest end.' in linked,
            'checker byte concatenation')
    names = []
    for i, group in enumerate(plan['modules']):
        name = f'blocks{i:03d}'
        names.append(name)
        # Check the order actually used by checkerBlocks, in addition to
        # the source order read by check_checker_elf_content.read_text.
        src = content.pinned(groups / group['file'], group['sha256']).decode('ascii')
        body = one(r'Definition ' + name + r' : list X64LinkedBlocks.block := \[([\w.\s;]+)\]\.', src)
        require([item.strip() for item in body.split(';')] ==
                [member+'.linkedBlock' for member in group['members']], 'block order ' + name)
    blocks = one(r'Definition checkerBlocks : list block := ([\w +]+)\.', compact(link))
    require(blocks.split(' ++ ') == names, 'checker group order')


def definitions(source, group):
    body = one(r'Definition ' + group + r'Pieces : list piece := \[(.*?)\]\.', source)
    result = []
    for entry in body.split('; '):
        match = re.fullmatch(r'\((\d+),(terminated )?(\w+)\)', entry)
        require(match and bool(match[2]) == (group == 'format'), 'unexpected piece ' + entry)
        result.append((int(match[1]), match[3]))
    return result


def collect(raw, upstream, src):
    """Read the actual positions and names from the three lists in the Rocq source."""
    root = content.LITERALS.parent

    def source(name):
        return (root / ('X64' + name + '.v')).read_text(encoding='ascii')

    src = compact(src)
    require(src.count('Definition pieces := codePieces ++ importPieces ++ formatPieces ++ rowPieces 0 rows.') == 1,
            'piece sequence')
    require(src.count('Fixpoint rowPieces (i : nat) (rs : list reasonRow) : list piece := '
                      'match rs with | [] => [] | r :: tail => (1454308 + 4 * Z.of_nat i, dispBytes r) :: '
                      '(position r, terminated (message r)) :: rowPieces (Datatypes.S i) tail end.') == 1,
            'reason indexing')
    data = compact(source('OutputData'))
    for fragment in ('Definition terminated (xs : list Z) := map B xs ++ [B 0].',
                     'Definition delta row := position row - 1454308.',
                     'Definition dispBytes row := map (fun i => byteAt i (delta row)) (seq 0 4).'):
        require(data.count(fragment) == 1, 'changed data definition')
    loads = meta.check_header(meta.extract(raw)['header'])
    main = (upstream / 'main.c').read_bytes()
    pins = content.pinned(upstream / 'pins.bin', call.PIN_SHA)
    reasons = call.read_pinned(upstream, call.REASONS)
    call.inspect(raw, loads, pins, reasons, main, source('ELFMainCall'))
    caller.inspect(raw, loads, source('CallerBytes'), source('ELFMainCall'), main)
    cont = tail.inspect(raw, loads, source('MainMoves'), source('MainTail'))
    test = guard.inspect(raw, loads, source('PrintGuard'))
    plt.inspect(raw, loads, source('PLTImage'), source('PLTSymbols'))
    literals = source('OutputLiterals')
    require(output.render(raw, main, reasons) == literals.encode('ascii'), 'literal regeneration')

    def sequence(module, label):
        text = source(module)
        body = one(r'Definition ' + label + r' :=([\s\w+]+)\.', text)
        return b''.join(literal(text, item.strip()) for item in body.split('++'))

    code = dict(mainCall=call.call_bytes(source('ELFMainCall')),
                continuation=bytes.fromhex(cont['continuation']), guard=bytes.fromhex(test['guard']),
                outputText=sequence('OutputBytes', 'outputText'))
    code.update({name: sequence('CallerBytes', name) for _, name, *_ in caller.WINDOWS})
    imports = compact(source('PLTImage') + '\n' + source('PLTSymbols'))
    records = []
    code_list = definitions(src, 'code')
    require(sorted(code) == sorted(name for _, name in code_list), 'missing or repeated code')
    for pos, name in code_list:
        records.append((pos, name, code[name]))
    import_list = definitions(src, 'import')
    require(import_list == [(int(off), label) for off, label in
                            re.findall(r'FileAt f (\d+) (\w+)\b', imports)], 'import offsets')
    for pos, name in import_list:
        records.append((pos, name, literal(imports, name)))
    format_list = definitions(src, 'format')
    require(format_list == [(p, n) for p, n in output.FORM.items() if n != 'emptyText'], 'formats')
    for pos, name in format_list:
        body = one(r'Definition ' + name + r' : list Z := \[([\d; ]+)\]\.', literals)
        records.append((pos, name, bytes(map(int, body.split('; '))) + b'\0'))
    rows = re.findall(r'Row (\d+) \d+ \[([\d; ]*)\]', literals)
    require(len(rows) == 160 and rows[0] == ('4286', ''), 'empty string alias or reason count')
    for i, (position, octets) in enumerate(rows):
        pos = int(position)
        message = bytes(map(int, octets.split('; '))) if octets else b''
        records.append((1454308 + 4*i, f'displacement{i}', pack('<i', pos-1454308)))
        records.append((pos, f'message{i}', message + b'\0'))
    return records


def rebuild(raw, records, fixed):
    content.compare(raw, fixed)
    require(len(records) == 345, 'sparse piece count')
    out = bytearray(raw)
    cursor = 0
    for pos, name, payload in sorted(records):
        end = pos + len(payload)
        require(cursor <= pos < end, 'overlap or empty piece ' + name)
        require(any(lo <= pos and end <= hi for lo, hi in ROOM), 'reserved area ' + name)
        require(raw[pos:end] == payload, 'byte mismatch ' + name)
        out[pos:end] = payload
        cursor = end
    for name, pos in content.OFFSET.items():
        out[pos:pos+len(fixed[name])] = fixed[name]
    require(out == raw and sha(out[12400:1454308]) == call.PIN_SHA, 'file or pin identity')
    return bytes(out)


def check(elf, groups, upstream, pieces):
    plan = json.loads(content.pinned(content.PLAN, content.PLAN_SHA))
    raw = content.pinned(elf, plan['elf_sha256'])
    link = (groups / 'X64CheckerLink.v').read_bytes()
    verify_text_order(groups, plan, link.decode('ascii'))
    fixed = dict(content.read_metadata(), text=content.read_text(groups, plan))
    source = pieces.read_bytes()
    sparse = pieces.with_name('X64ELFSparse.v').read_bytes()
    linked = pieces.with_name('AguaLELFRequestImage.v').read_bytes()
    verify_overlay(sparse.decode('ascii'), linked.decode('ascii'))
    records = collect(raw, upstream, source.decode('ascii'))
    result = rebuild(raw, records, fixed)
    count = sum(len(data) for _, _, data in records)
    return dict(scope='static_sparse_request_image', elf_sha256=sha(raw), rebuilt_sha256=sha(result),
                overlay_source_sha256=sha(sparse), linked_source_sha256=sha(linked),
                pieces_source_sha256=sha(source), manifest_sha256=content.PLAN_SHA,
                link_sha256=sha(link),
                checker_text_sha256=sha(fixed['text']), checker_text_bytes=len(fixed['text']),
                file_bytes=len(raw), pins_sha256=sha(result[12400:1454308]), pin_bytes=1441908,
                sparse_pieces=len(records), sparse_bytes=count, fixed_bytes=sum(content.LENGTH.values()),
                unchanged_background_bytes=len(raw)-count-sum(content.LENGTH.values()),
                proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--elf', type=Path, required=True)
    p.add_argument('--groups', type=Path, required=True)
    p.add_argument('--upstream', type=Path, default=Path('/workspace/upstream-con-agua'))
    p.add_argument('--pieces', type=Path, default=PIECES)
    print(json.dumps(check(**vars(p.parse_args())), indent=2, sort_keys=True))
