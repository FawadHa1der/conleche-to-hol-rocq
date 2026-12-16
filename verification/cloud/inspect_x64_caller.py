"""Match both job-count paths, stack operands and relative CALLs against the ELF."""
from argparse import ArgumentParser
import json
from pathlib import Path

from inspect_x64_main_call import MAIN_SHA, call_bytes
from inspect_x64_main_tail import literal, meta, one, require, sha

WINDOWS = (
    ('SelectAt', 'selectText', 1498871, 27, ('readMode', 'leaPins', 'pinsLength', 'cmpMode', 'jlSingle')),
    ('PhaseAAt', 'phaseAText', 1498898, 26, ('copyInput', 'copyLength', 'readBase12', 'copyBase12',
                                             'readLengthBX', 'copyLengthBX', 'phaseACall')),
    ('SerialAt', 'serialText', 1499029, 15, ('copyInput', 'copyLength', 'readBase', 'readLength')),
)


def inspect(binary, loads, source, call_source, main):
    def read(va, n, flags=5):
        offset = meta.file_offset(loads, va, n, flags)
        require(offset == va - (4096 if flags == 5 else 0), 'file placement')
        return binary[offset:offset+n]

    def relative(va, opcode):
        raw = read(va, len(opcode)+4)
        require(raw.startswith(opcode), 'relative opcode')
        return va + len(raw) + int.from_bytes(raw[-4:], 'little', signed=True)

    require(sha(main) == MAIN_SHA, 'wrong main.c')
    require(b'int jobs = 0;' in main and b'if (jobs > 1) return run_jobs(' in main,
            'C default and threaded mode')
    slices = {}
    for pred, name, va, n, expected in WINDOWS:
        found = int(one(r'Definition ' + pred + r' m b := BytesAt m \(site b (\d+)\) ' +
                        name + r'\.', source))
        require(found == va, 'virtual address ' + pred)
        order = one(r'Definition ' + name + r' := ([\s\w+]+)\.', source)
        names = tuple(item.strip() for item in order.split('++'))
        require(names == expected, 'instruction order ' + name)
        code = b''.join(literal(source, item) for item in names)
        require(len(code) == n and read(va, n) == code, 'literal block ' + name)
        slices[name] = dict(va=va, offset=va-4096, length=n,
                            instructions=len(names), sha256=sha(code))

    require(read(1498871, 5) == bytes.fromhex('4c8b6c2420'), 'load r13,[rsp+32]')
    require(relative(1498876, b'\x48\x8d\x15') == 12400, 'RIP-relative pin address')
    require(read(1498883, 5) == b'\xb9' + (1441908).to_bytes(4, 'little'), 'pin length')
    require(read(1498888, 4) == bytes.fromhex('4183fd02'), 'CMP r13d,2')
    require(relative(1498892, b'\x0f\x8c') == 1499029, 'signed JL destination')
    require(read(1498898, 21).hex() == '4c89ff4c89f64c8b24244d89e0488b5c24084989d9',
            'threaded arguments')
    require(read(1499029, 15).hex() == '4c89ff4c89f64c8b04244c8b4c2408', 'sequential arguments')
    require(read(1499044, 5) == call_bytes(call_source), 'sequential call bytes')
    phase_a = relative(1498919, b'\xe8')
    serial = relative(1499044, b'\xe8')
    require((phase_a, serial) == (1500476,1675062), 'checker calls')
    require(read(0x16dd14, 5).hex() == '48895c2420', 'job source slot')
    require(read(0x16de55, 5).hex() == '4889742408', 'length source slot')
    require(read(0x16de72, 4).hex() == '48890424', 'region source slot')
    region = relative(0x16de49, b'\x48\x8d\x05')
    require(region == 0x16c9be and int.from_bytes(read(region, 8, 4), 'little') == 6253472382992,
            'region size')
    require(read(0x16dc90, 17).hex() == '554157415641554154534881ec48010000', 'frame construction')
    return dict(scope='static_main_job_branch', elf_sha256=sha(binary), main_c_sha256=sha(main),
                rocq_sha256=sha(source.encode()), call_source_sha256=sha(call_source.encode()),
                slices=slices, new_code_bytes=sum(n for _, _, _, n, _ in WINDOWS),
                mode_stack_offset=32, ca_start=serial, ca_start_a=phase_a,
                proof_acceptance=False, full_port_complete=False)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--elf', type=Path, required=True)
    p.add_argument('--source', type=Path, default=meta.SOURCE.with_name('X64CallerBytes.v'))
    p.add_argument('--call', type=Path, default=meta.SOURCE.with_name('X64ELFMainCall.v'))
    p.add_argument('--main', type=Path, default=Path('/workspace/upstream-con-agua/main.c'))
    args = p.parse_args()
    elf = args.elf.read_bytes()
    segments = meta.check_header(meta.extract(elf)['header'])
    print(json.dumps(inspect(elf, segments, args.source.read_text(encoding='ascii'),
                             args.call.read_text(encoding='ascii'), args.main.read_bytes()),
                     indent=2, sort_keys=True))
