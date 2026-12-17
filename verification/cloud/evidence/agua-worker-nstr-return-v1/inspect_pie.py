"""Independent consistency check on the pinned PIE and first string arguments."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import re
from struct import unpack

ROOT = Path(__file__).resolve().parents[4]
NATIVE = Path('/workspace/.proof-native')
LAYOUT = '46e6a472d87d75571260418841faae783fdea9d8ab85101c6ba00c7346cf2314'
ELF = '1f435d5f40e0648523c830f0c00c7e3c788df4f9b315cf17f76f24965f1fa9a6'


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def read(path, expected):
    data = path.read_bytes()
    need(sha256(data).hexdigest() == expected, 'digest mismatch ' + str(path))
    return data


def relative_target(pc, data, kind):
    opcodes = {'call': ['e8'], 'jmp': ['eb', 'e9'], 'jb': ['72', '0f82'],
               'jae': ['73', '0f83'], 'je': ['74', '0f84']}
    for op in opcodes[kind]:
        code = bytes.fromhex(op)
        width = 1 if op in ('eb', '72', '73', '74') else 4
        if data.startswith(code) and len(data) == len(code) + width:
            return pc + len(data) + int.from_bytes(data[-width:], 'little', signed=True)
    raise ValueError('wrong transfer encoding')


def main():
    layout = json.loads(read(ROOT / 'verification/cloud/evidence/x64-whole-layout-v1/layout.json', LAYOUT))
    need(layout['elf_sha256'] == ELF, 'wrong checker')
    binary = read(NATIVE / 'recovery/archived-checker-v2.elf', ELF)
    base = layout['text_virtual_address']
    start = layout['text_file_offset']
    text = binary[start:start+layout['text_bytes']]
    tables = layout['tables_sha256']
    need(base == 1500476 and sha256(text).hexdigest() == tables['text.bin'], 'text mismatch')

    def table(name):
        return read(NATIVE / 'x64-whole-layout-v1' / name, tables[name])

    widths = table('widths.u8')
    offsets = unpack(f'<{len(widths)+1}I', table('offsets.u32le'))
    labels = {}
    for row in table('labels.tsv').decode().splitlines()[1:]:
        k, _, _, at, label = row.split('\t')
        need(label not in labels and widths[int(k)] == 0 and offsets[int(k)] == int(at), 'label')
        labels[label] = int(at)
    image = (ROOT / 'rocq/X64InternalImage.v').read_text()
    declared = re.findall(r'checkerLabel b "(\w+)" = W \(b \+ (\d+)\)\.', image)
    need(len(declared) == 4 and {name for name, _ in declared} ==
         {'ca_error', 'ca_exhausted', 'ca_abort', 'ca_f_intern_nstr'}, 'unexpected checker labels')
    for name, value in declared:
        need(base + labels[name] == int(value), 'incorrect exit or entry ' + name)
    lo, hi = labels['ca_f_intern_nstr'], labels['ca_f_intern_param']
    entry = labels['ca_f_rom_name'] + 806
    need(relative_target(entry-5, text[entry-5:entry], 'call') == lo
         and base+entry == 2437281, 'reader return address')
    body = text[lo:hi]
    need(len(body) == 655 and body[:19].hex() == '4889e0492b4708483d980100000f820c82faff'
         and body[19:26].hex() == '4881ec80000000' and body[-8:].hex() == '4881c480000000c3',
         'entry guard or stack adjustment')
    sites = {at: text[at:at+n] for at, n in zip(offsets[:-1], widths, strict=True) if lo <= at < hi and n}
    need(len(sites) == 126 and b''.join(sites.values()) == body, 'instruction coverage')
    edges, calls = [], []
    for row in table('transfers.tsv').decode().splitlines()[1:]:
        k, at, kind, name, disp, dest, instruction, expected = row.split('\t')
        pc = int(at)
        if not lo <= pc < hi:
            continue
        goal = relative_target(pc, sites[pc], kind)
        need(offsets[int(k)] == pc and offsets[int(dest)] == offsets[int(instruction)] == goal
             and widths[int(instruction)] and labels[name] == goal == int(expected)
             and goal == pc + len(sites[pc]) + int(disp), 'wrong transfer at ' + at)
        edges.append((pc, kind, name))
        if kind == 'call':
            calls.append((base+pc, name, base+goal))
    need(len(edges) == 26 and len(set(e[0] for e in edges)) == 26, 'transfer count')
    need([n for _, n, _ in calls] == ['ca_f_nstr_find']*2 + ['ca_f_nstr_push']*2, 'unexpected callees')
    need({n for _, _, n in edges if n.startswith('ca_') and not n.startswith('ca_f_')} ==
         {'ca_error','ca_exhausted','ca_abort'}, 'missing exceptional transfer')
    seed = 14695981039346656037
    prime = 1099511628211
    need(list(sites.values()).count(b'\x48\xb8' + seed.to_bytes(8, 'little')) == 1
         and list(sites.values()).count(b'\x48\xb9' + prime.to_bytes(8, 'little')) == 2,
         'inline hash constants')
    need(sites[623593] == bytes.fromhex('48c7c000000004'), 'handle constant')
    literal = seed
    for word in b'Eq':
        literal = (literal ^ word)*prime % 2**64
    value = (literal ^ 0)*prime % 2**64
    mixed = value * 11400714819323198485 % 2**64
    slot = ((mixed ^ (mixed >> 32))*8) >> 64
    need(f'litEq = W {literal} /\\ nstrEq = W {value}.' in (ROOT / 'rocq/X64NstrHash.v').read_text()
         and f'home nstrEq (W 8) = W {slot}.' in (ROOT / 'rocq/X64NstrFind.v').read_text(),
         'mismatched source hash calculation')
    print(json.dumps(dict(elf_sha256=ELF, entry=base+lo, saved_return=base+entry,
                          bytes=len(body), body_sha256=sha256(body).hexdigest(), instructions=len(sites),
                          transfers=dict(Counter(k for _, k, _ in edges)), call_sites=calls,
                          literal_hash=literal, combined_hash=value, first_slot=slot,
                          checked_execution=False, proof_acceptance=False, full_port_complete=False),
                     sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
