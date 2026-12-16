"""Match both Rocq PLT jumps, dynamic imports and version requests against the ELF."""
from argparse import ArgumentParser
import json
from pathlib import Path
from struct import unpack

from inspect_x64_main_tail import literal, meta, one, require, sha

# PLT VA, GOT VA, .rela.plt row, .dynsym index, .dynstr name offset.
ENTRIES = {'printf': (2633456, 2642472, 14, 17, 186), 'puts': (2633632, 2642560, 25, 29, 285)}


def inspect(binary, loads, image, symbols):
    def read(va, length, flags=4):
        offset = meta.file_offset(loads, va, length, flags)
        return binary[offset:offset+length]

    def match(src, label, va, size, flags=4):
        offset = meta.file_offset(loads, va, size, flags)
        data = read(va, size, flags)
        require(literal(' '.join(src.split()), label) == data, 'literal mismatch ' + label)
        if label == 'versionIndex':
            require(f'FileAt f {offset} {label}' in src, 'version offset')
        else:
            pos = int(one(r'FileAt f (\d+) ' + label + r'\b', src))
            require(pos == offset, 'file offset ' + label)
        return data

    tags = meta.check_dynamic(read(0x283fc0, 416, 6))
    meta.check_relas(read(tags[7], tags[8]+tags[2]), tags, loads)
    require((tags[1],tags[5],tags[10],tags[0x6ffffffe],tags[0x6fffffff]) ==
            (290,1636,345,1524,1), 'dynamic table locations')
    need = match(symbols, 'needRecord', tags[0x6ffffffe], 32)
    require(unpack('<HHIII', need[:16]) == (1,4,290,16,0), 'GNU version need')
    require(unpack('<IHHII', need[16:]) == (0x09691a75,0,3,300,16), 'GNU version auxiliary')
    require(match(symbols, 'libcName', tags[5]+290, 10) == b'libc.so.6\0', 'needed library')
    require(match(symbols, 'glibc225', tags[5]+300, 12) == b'GLIBC_2.2.5\0', 'version name')
    linkage = {}
    for key, (va, slot, row, ident, name) in ENTRIES.items():
        code = match(image, key+'Jump', va, 6, 5)
        require(code[:2] == b'\xff\x25' and va + 6 + int.from_bytes(
            code[2:], 'little', signed=True) == slot, 'indirect jump ' + key)
        raw = read(tags[23]+24*row,24)
        require(unpack('<QQq',raw) == (slot,(ident<<32)|7,0), 'JUMP_SLOT ' + key)
        require(f'nth_error (relaEntries relas) {row+9} = Some (Rela {slot} 7 {ident} 0)' in image,
                'Rocq RELA row ' + key)
        sym = match(symbols, key+'Symbol', tags[6]+tags[11]*ident, 24)
        require(unpack('<IBBHQQ',sym) == (name,18,0,0,0,0), 'global function symbol ' + key)
        require(match(symbols,key+'Name',tags[5]+name,len(key)+1) == key.encode()+b'\0',
                'symbol name ' + key)
        require(match(symbols,'versionIndex',tags[0x6ffffff0]+2*ident,2)==b'\x03\0', 'version index')
        linkage[key]=dict(plt=va,got=slot,slot_offset=meta.file_offset(loads,slot,8,6),
                          symbol=ident,rela_plt_row=row,code=code.hex())
    return dict(scope='static_output_plt_and_imports', elf_sha256=sha(binary),
                image_sha256=sha(image.encode()),symbols_sha256=sha(symbols.encode()),
                linkage=linkage,library='libc.so.6',version='GLIBC_2.2.5',
                proof_acceptance=False,full_port_complete=False)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--elf', type=Path, required=True)
    p.add_argument('--image', type=Path, default=meta.SOURCE.with_name('X64PLTImage.v'))
    p.add_argument('--symbols', type=Path, default=meta.SOURCE.with_name('X64PLTSymbols.v'))
    args = p.parse_args()
    elf = args.elf.read_bytes()
    loads = meta.check_header(meta.extract(elf)['header'])
    print(json.dumps(inspect(elf,loads,args.image.read_text(encoding='ascii'),
                             args.symbols.read_text(encoding='ascii')),sort_keys=True,indent=2))
