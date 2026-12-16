"""Inspect the strncmp return branch, strtol request and their dynamic imports."""
from argparse import ArgumentParser
import json
from pathlib import Path
from struct import unpack

from inspect_x64_main_setup import ELF_SHA, instructions, literal, meta, one, require, sha

FILES = ('X64MainTest32.v', 'X64MainArgvBranch.v', 'X64MainArgvReturn.v')
PARTS = ('resetJobs', 'testResult', 'jumpDifferent', 'skipPrefix',
         'passDigits', 'nullEnd', 'decimalBase', '(B 232 :: parseDisp)')
# CALL, PLT, GOT slot, symbol number, version index, version record, version name.
IMPORTS = {
    'strncmp': (1498306, 2633280, 2642384, 6, 3, 16, 'GLIBC_2.2.5'),
    '__isoc23_strtol': (1498331, 2633296, 2642392, 7, 4, 64, 'GLIBC_2.38'),
}


def sources(folder):
    return {name: (folder / name).read_text(encoding='ascii') for name in FILES}


def inspect(elf, decoded, src):
    test, branch, ret = (src[name] for name in FILES)
    loads = meta.check_header(elf[:680])

    def read(va, n, flags=4):
        pos = meta.file_offset(loads, va, n, flags)
        return elf[pos:pos+n]

    def target(a, bs, width):
        return a + len(bs) + int.from_bytes(bs[-width:], 'little', signed=True)

    parts = one(r'Definition optionText := ([\s\w+():]+)\.', branch)
    require(tuple(x.strip() for x in parts.split('++')) == PARTS, 'option order')
    code = [literal(branch, n) for n in PARTS[:-1]] + [b'\xe8' + literal(branch, 'parseDisp')]
    require(code == [bs for a, (bs, _) in decoded.items() if 1498311 <= a < 1498336],
            'option disassembly')
    require(meta.file_offset(loads, 1498311, 25, 5) == 1494215 and
            read(1498311, 25, 5) == b''.join(code), 'option instruction bytes')
    require([bs.hex() for bs in code[:-1]] ==
            ['31db', '85c0', '7524', '4983c707', '4c89ff', '31f6', 'ba0a000000'],
            'option registers, widths and immediates')
    require(target(1498315, code[2], 1) == 1498353 and read(1498353, 3, 5) == b'\x83\xfd\x02',
            'JNE to argc recheck')
    require(read(1498336, 3, 5) == b'\x48\x89\xc3', 'strtol return PC')
    require(read(1499878, 1, 5) == b'\xc3', 'RET opcode witness')
    tags = meta.check_dynamic(read(0x283fc0, 416, 6))
    meta.check_relas(read(tags[7], tags[8]+tags[2]), tags, loads)
    linked = {}
    for name, (a, plt, got, sym, ver, aux, version) in IMPORTS.items():
        call = read(a, 5, 5)
        require(call[0] == 232 and target(a, call, 4) == plt and
                decoded[a][0] == call and '<' + name + '@plt>' in decoded[a][1],
                'direct CALL ' + name)
        jump = read(plt, 6, 5)
        require(jump[:2] == b'\xff\x25' and target(plt, jump, 4) == got, 'PLT jump ' + name)
        row = (got - tags[3]) // 8 - 3
        require(0 <= row < tags[2] // 24 and
                unpack('<QQq', read(tags[23] + 24*row, 24)) == (got, (sym << 32) + 7, 0),
                'JUMP_SLOT ' + name)
        ident, info, other, section, value, size = unpack('<IBBHQQ', read(tags[6]+24*sym, 24))
        require((info, other, section, value, size) == (18, 0, 0, 0, 0) and
                read(tags[5]+ident, len(name)+1) == name.encode() + b'\0', 'import ' + name)
        _, flags, idx, pos, _ = unpack('<IHHII', read(tags[0x6ffffffe]+aux, 16))
        require((flags, idx) == (0, ver) and
                read(tags[0x6ffffff0]+2*sym, 2) == ver.to_bytes(2, 'little') and
                read(tags[5]+pos, len(version)+1) == version.encode()+b'\0', 'version ' + name)
        linked[name] = dict(call=a, plt=plt, slot=got, symbol=sym, version=version,
                            rela_plt_row=row, return_rva=a+5)

    claims = (
        (test, ('if UB op =? 133', 'decodeRM 0 args', 'if reg_eq_dec r q',
                'low d r := lo32 (U (regs d r))', 'flags32 (low d r) false af false',
                'match loopExecute s with', 'ExecAccess p n (Undefined',
                'State (tested32 d r (bits 0%nat)) (site b k),skip bits')),
        (branch, ('FileAt f 1494215 optionText', 'BytesAt m (site b 1498311) optionText',
                  'different d := negb (low d RAX =? 0)', 'if different d then 1498353 else 1498317',
                  'drive testExecute 3 (State d (site b 1498311))',
                  'drive testExecute 5 (State d (site b 1498317))',
                  'direct_call b 1498331 1498336 2633296 1134960')),
        (ret, ('callState (compareArgs b (checked d) arg) (site b 1498311)',
               'BytesAt (dmem stop) p returnAccept', 'X64OutputServiceRet.execute_ret',
               'drive testExecute 9 (State d (site b 1498273))',
               'Some (State sent (site b 2633280),bits)',
               'low stop RAX <> 0 -> noOption', 'low stop RAX = 0 -> strtolRequest',
               'drive testExecute 4 (State stop p) bits',
               'Some (State out (site b 1498353),skip (skip bits))',
               'drive testExecute 9 (State stop p) bits',
               'Some (State out (site b 2633296),skip (skip (skip bits)))',
               r'regs out RDI = offset arg 7 /\ regs out RSI = W 0 /\ regs out RDX = W 10',
               r'regs out RBX = W 0 /\ regs out RSP = regs d RSP',
               r'regs out RBX = W 0 /\ regs out RSP = callSP d',
               'store 8 (dmem stop) (callSP d) (U (site b 1498336))')),
    )
    for source, keys in claims:
        for key in keys:
            require(key in source, 'Rocq statement ' + key)
    require(sha(elf) == ELF_SHA, 'unexpected ELF')
    return dict(scope='static main strncmp return and strtol request', elf_sha256=sha(elf),
                instructions=8, code_bytes=25, rva=1498311, file_offset=1494215,
                no_option_rva=1498353, calls=linked, ret_witness_rva=1499878,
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
