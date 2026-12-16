"""Check the current-memory fstat field tests and first mmap arguments."""
from argparse import ArgumentParser
import json
from pathlib import Path
from struct import unpack

from inspect_x64_main_setup import ELF_SHA, instructions, literal, meta, one, require, sha

FILES = tuple('X64MainMap' + n + '.v' for n in ('Decode', 'Flags', 'Guard', 'Call', 'Route'))
PARTS = ('fileMask', 'loadMode', 'cmpFile', 'saveRegular', 'loadSize', 'testSize',
         'savePositive', 'combineBits', 'requireOne', 'toFallback', 'noAddress',
         'lengthArg', 'protRead', 'mapPrivate', 'mapFd', 'noOffset', '(B 232 :: mapDisp)')


def sources(folder):
    return {name: (folder / name).read_text(encoding='ascii') for name in FILES}


def inspect(elf, decoded, src):
    dec, flags, guard, send, route = (src[name] for name in FILES)
    loads = meta.check_header(elf[:680])

    def read(va, n, flags=4):
        pos = meta.file_offset(loads, va, n, flags)
        return elf[pos:pos+n]

    def target(a, bs, width=4):
        return a + len(bs) + int.from_bytes(bs[-width:], 'little', signed=True)

    parts = one(r'Definition mapText := ([\s\w+():]+)\.', guard)
    require(tuple(x.strip() for x in parts.split('++')) == PARTS, 'map order')
    code = [literal(guard, name) for name in PARTS[:-1]] + [b'\xe8'+literal(guard, 'mapDisp')]
    require(code == [bs for a, (bs, _) in decoded.items() if 1498409 <= a < 1498470],
            'map disassembly')
    require(meta.file_offset(loads, 1498409, 61, 5) == 1494313 and
            read(1498409, 61, 5) == b''.join(code), 'map instruction bytes')
    require([bs.hex() for bs in code] ==
            ['b800f00000', '23442440', '3d00800000', '0f94c0', '4c8b742458',
             '4d85f6', '0f9fc1', '20c1', '80f901', '7536', '31ff', '4c89f6',
             'ba01000000', 'b902000000', '4189e8', '4531c9', 'e81a511100'],
            'map registers or widths')
    require(read(1498405, 4, 5) == b'\x85\xc0\x75\x59' and
            target(1498407, read(1498407, 2, 5), 1) == target(1498442, code[9], 1) == 1498498
            and read(1498498, 3, 5).hex() == '4c89e3', 'shared fallback')
    mode, size = 8+code[1][-1], 8+code[4][-1]
    require((mode, size) == (72, 96) and (mode-48, size-48) == (24, 48), 'stat field offsets')
    require(target(1498465, code[-1]) == 2633344 and '<mmap@plt>' in decoded[1498465][1],
            'mmap call')
    require(read(1498470, 4, 5) == b'\x48\x83\xf8\xff', 'mmap return PC')
    jump = read(2633344, 6, 5)
    require(jump[:2] == b'\xff\x25' and target(2633344, jump) == 2642416, 'mmap GOT')
    tags = meta.check_dynamic(read(0x283fc0, 416, 6))
    meta.check_relas(read(tags[7], tags[8]+tags[2]), tags, loads)
    require(unpack('<QQq', read(tags[23]+24*7, 24)) == (2642416, (10 << 32) + 7, 0),
            'mmap JUMP_SLOT')
    ident, info, other, section, value, count = unpack('<IBBHQQ', read(tags[6]+24*10, 24))
    require((info, other, section, value, count) == (18, 0, 0, 0, 0) and
            read(tags[5]+ident, 5) == b'mmap\0', 'mmap import')
    require(read(tags[0x6ffffff0]+2*10, 2) == b'\x03\x00' and
            unpack('<IHHII', read(tags[0x6ffffffe]+16, 16)) == (0x09691a75, 0, 3, 300, 16)
            and read(tags[5]+300, 12) == b'GLIBC_2.2.5\0', 'mmap version')
    claims = (
        (dec, ('match argvExecute s with', 'readMem 4 d (addr d a)',
               'decodeCondition (UB second - 144)', 'byteReg src && byteReg dst',
               'decodeRM 77 tail', 'decodeRM 69 tail', 'x mod 256 + U (regs d r) / 256 * 256',
               'Z.land (loByte d r) (loByte d q)', 'flags8 v (x <? y)')),
        (flags, ('Z.land 61440 mode =? 32768', 'regular mode && (0 <? X64Words.S size)',
                 'setCondition (modeChecked d mode af) CE RAX', 'setCondition (sizeFlags d af) CG RCX',
                 'andBytes d RCX RAX af', 'cmpLow (combined d af) RCX 1')),
        (guard, ('FileAt f 1494313 mapText', 'BytesAt m (site b 1498409) mapText',
                 'load 4 (dmem d) (offset (regs d RSP) 64)', 'Slot d 88 size',
                 'drive mapExecute 10 (State d (site b 1498409)) bits',
                 'if negb (eligible mode size) then 1498498 else 1498444')),
        (send, ('direct_call b 1498465 1498470 2633344 1134874',
                r'regs out RDI = W 0 /\ regs out RSI = size',
                r'regs out RDX = W 1 /\ regs out RCX = W 2',
                r'regs out R8 = W (lo32 (U desc)) /\ regs out R9 = W 0',
                'store 8 (dmem d) (address sp) (U (site b 1498470))')),
        (route, ('load 4 m (address (sp+72))', 'load 8 m (address (sp+96))',
                 'FstatRequest f b sp jobs path desc sent -> FstatFrame b sp sent stop p',
                 'drive mapExecute 3 (State stop p) bits', 'drive mapExecute 13 (State stop p) bits',
                 'drive mapExecute 20 (State stop p) bits', 'eligible mode size = false',
                 'eligible mode size = true', 'Some (State out (site b 2633344),skip (skip rest))',
                 'store 8 (dmem stop) (address sp) (U (site b 1498470))')),
    )
    for source, keys in claims:
        for key in keys:
            require(key in source, 'Rocq statement ' + key)
    require(sha(elf) == ELF_SHA, 'unexpected ELF')
    return dict(scope='static fstat result fields to first mmap', elf_sha256=sha(elf),
                instructions=17, code_bytes=61, rva=1498409, file_offset=1494313,
                st_mode=mode, st_size=size, fallback=1498498, mmap_plt=2633344,
                mmap_slot=2642416, mmap_return=1498470,
                source_sha256={name: sha(s.encode()) for name, s in src.items()},
                proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--elf', required=True, type=Path)
    parser.add_argument('--source', default=meta.SOURCE.parent, type=Path)
    args = parser.parse_args()
    image = args.elf.read_bytes()
    require(sha(image) == ELF_SHA, 'unexpected ELF')
    print(json.dumps(inspect(image, instructions(args.elf), sources(args.source)),
                     indent=2, sort_keys=True))
