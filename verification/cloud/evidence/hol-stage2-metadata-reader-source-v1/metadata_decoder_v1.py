"""Bounded SOURCE-ONLY OCaml 5.4.1 metadata decoder candidate.

The byte consumers below do not open files, load native libraries, spawn
processes, unmarshal executable closures, or accept normalized provider rows.
They derive rows from supplied artifact bytes. This is NOT an issued metadata
reader: compressed Marshal frames and production ingress remain closed gaps.
References and their exact hashes are in source-provenance.json. No installed
compiler/object/runtime identity was observed while authoring this source.
"""
import hashlib
import json
import re
import struct

MAX_FILE = 2 * 2**30
MAX_MARSHAL = 128 * 2**20
MAX_OBJECTS = 1_000_000
MAX_FIELDS = 2_000_000
MAX_ITEMS = 200_000
MAX_SECTIONS = 4096
MAGIC = {'cmi': b'Caml1999I036', 'cmo': b'Caml1999O036',
         'cma': b'Caml1999A036', 'bytecode': b'Caml1999X036'}


def require(value, message):
    if not value:
        raise ValueError(message)


def span(raw, pos, size):
    require(type(raw) is bytes and type(pos) is int and type(size) is int,
            'byte range type')
    require(0 <= pos <= len(raw) and 0 <= size <= len(raw) - pos,
            'truncated or negative byte range')
    return raw[pos:pos + size]


def uint(raw, pos, size, endian='big'):
    return int.from_bytes(span(raw, pos, size), endian)


class Block:
    __slots__ = ('tag', 'fields')

    def __init__(self, tag, size):
        self.tag = tag
        self.fields = [None] * size


class Scalar:
    __slots__ = ('kind', 'bits')

    def __init__(self, kind, bits):
        self.kind, self.bits = kind, bits


def marshal_at(raw, pos=0):
    """Decode one noncompressed Marshal graph with bounded iterative storage.

    Sharing is interpreted as graph references, never Python object execution.
    Closures, continuations, infix pointers and unknown custom values refuse.
    Compressed frames must NOT be interpreted using the uncompressed sharing
    convention: OCaml's compressed format uses absolute object indices.
    """
    magic = uint(raw, pos, 4)
    if magic == 0x8495A6BD:
        raise ValueError('compressed Marshal requires reviewed bounded Zstd decoder')
    if magic == 0x8495A6BE:
        header, length, count = 20, uint(raw, pos + 4, 4), uint(raw, pos + 8, 4)
    elif magic == 0x8495A6BF:
        require(uint(raw, pos + 4, 4) == 0, 'reserved big Marshal header')
        header, length, count = 32, uint(raw, pos + 8, 8), uint(raw, pos + 16, 8)
    else:
        raise ValueError('wrong Marshal magic')
    require(0 < length <= MAX_MARSHAL and count <= MAX_OBJECTS,
            'Marshal allocation bound')
    payload = span(raw, pos + header, length)
    cursor = 0
    objects = []
    new_blocks = set()
    allocated_fields = 0
    decoded_items = 0

    def take(n):
        nonlocal cursor
        value = span(payload, cursor, n)
        cursor += n
        return value

    def number(n, signed=False):
        return int.from_bytes(take(n), 'big', signed=signed)

    def remember(value):
        # No_sharing uses a zero object count. It has no valid shared opcode.
        if count:
            require(len(objects) < count, 'Marshal object count overflow')
            objects.append(value)
        return value

    def item():
        nonlocal allocated_fields, decoded_items
        decoded_items += 1
        require(decoded_items <= MAX_FIELDS, 'Marshal item bound')
        opcode = number(1)
        size = None
        if opcode >= 0x80:
            tag, size = opcode & 15, (opcode >> 4) & 7
        elif opcode >= 0x40:
            return opcode & 63
        elif opcode >= 0x20:
            return remember(take(opcode & 31))
        elif opcode in (0, 1, 2, 3):
            return number((1, 2, 4, 8)[opcode], True)
        elif opcode in (4, 5, 6, 0x14):
            offset = number({4: 1, 5: 2, 6: 4, 0x14: 8}[opcode])
            require(0 < offset <= len(objects), 'invalid Marshal shared offset')
            return objects[len(objects) - offset]
        elif opcode in (8, 0x13):
            block_header = number(4 if opcode == 8 else 8)
            tag, size = block_header & 255, block_header >> 10
            require(tag < 251 and tag not in (245, 247, 249),
                    'executable/continuation/infix Marshal block refused')
        elif opcode in (9, 10, 0x15):
            return remember(take(number({9: 1, 10: 4, 0x15: 8}[opcode])))
        elif opcode in (11, 12):
            bits = take(8)
            return remember(Scalar('float64', bits if opcode == 11 else bits[::-1]))
        elif opcode in (13, 14, 15, 7, 0x16, 0x17):
            n = number({13: 1, 14: 1, 15: 4, 7: 4, 0x16: 8, 0x17: 8}[opcode])
            require(0 < n <= MAX_FIELDS, 'float array bound')
            bits = take(n * 8)
            if opcode in (14, 7, 0x17):
                bits = b''.join(bits[i:i + 8][::-1] for i in range(0, len(bits), 8))
            return remember(Scalar('float64_array', bits))
        elif opcode == 0x19:
            identifier = bytearray()
            for _ in range(16):
                byte = take(1)
                if byte == b'\0':
                    break
                identifier.extend(byte)
            else:
                raise ValueError('custom identifier bound')
            identifier = bytes(identifier)
            if identifier == b'_i':
                bits = take(4)
            elif identifier == b'_j':
                bits = take(8)
            elif identifier == b'_n':
                width = number(1)
                require(width in (1, 2), 'nativeint width')
                bits = take(4 if width == 1 else 8)
                bits = int.from_bytes(bits, 'big', signed=True).to_bytes(8, 'big', signed=True)
            else:
                raise ValueError('unknown custom Marshal value')
            return remember(Scalar(identifier.decode('ascii'), bits))
        else:
            raise ValueError('unsupported/executable Marshal opcode')
        require(size is not None and allocated_fields + size <= MAX_FIELDS,
                'Marshal block allocation bound')
        allocated_fields += size
        block = Block(tag, size)
        if size:
            remember(block)
            new_blocks.add(id(block))
        return block

    root = item()
    pending = [(root, 0)] if isinstance(root, Block) and root.fields else []
    if pending:
        new_blocks.remove(id(root))
    while pending:
        block, index = pending.pop()
        value = item()
        block.fields[index] = value
        if index + 1 < len(block.fields):
            pending.append((block, index + 1))
        # A shared reference can point into a currently decoding ancestor.
        # Schedule only the one allocation, not each occurrence of that block.
        if isinstance(value, Block) and id(value) in new_blocks:
            new_blocks.remove(id(value))
            pending.append((value, 0))
    require(cursor == len(payload), 'trailing bytes inside Marshal frame')
    require(not count or len(objects) == count, 'Marshal object count mismatch')
    return root, pos + header + length


def fields(value, count, tag=0):
    require(isinstance(value, Block) and value.tag == tag and len(value.fields) == count,
            'wrong OCaml record/variant shape')
    return value.fields


def ml_list(value):
    result, seen = [], set()
    while value != 0:
        require(isinstance(value, Block) and id(value) not in seen and len(result) < MAX_ITEMS,
                'cyclic/malformed/oversized OCaml list')
        seen.add(id(value))
        head, value = fields(value, 2)
        result.append(head)
    return result


def text(value, unit=False):
    require(type(value) is bytes and 0 < len(value) <= 4096, 'bounded OCaml string required')
    result = value.decode('ascii')
    require(not any(ord(c) < 32 or ord(c) == 127 for c in result), 'control string')
    if unit:
        require(re.fullmatch('[A-Z][A-Za-z0-9_]*', result), 'unsupported packed/invalid unit')
    return result


def unique(values, label):
    require(len(values) == len(set(values)), 'duplicate ' + label)
    return values


def crc_map(value):
    result = {}
    for row in ml_list(value):
        name, optional = fields(row, 2)
        name = text(name, True)
        require(name not in result, 'duplicate import unit')
        # None is genuine OCaml metadata and cannot be fabricated into a CRC.
        require(optional != 0, 'optional import CRC None is unsupported by frozen binder')
        crc, = fields(optional, 1)
        require(type(crc) is bytes and len(crc) == 16, 'wrong import CRC')
        result[name] = crc.hex()
    return result


def cmi(raw):
    require(span(raw, 0, 12) == MAGIC['cmi'], 'not exact OCaml5.4 CMI')
    header, after_header = marshal_at(raw, 12)
    name, signature = fields(header, 2)
    name = text(name, True)
    imports, after_imports = marshal_at(raw, after_header)
    flags, end = marshal_at(raw, after_imports)
    ml_list(flags)
    require(end == len(raw), 'trailing CMI bytes')
    imports = crc_map(imports)
    require(imports.get(name) == hashlib.md5(raw[:after_header]).hexdigest(),
            'CMI serialized self CRC mismatch')
    return {'unit': name, 'self_crc': imports[name], 'interface_imports': imports}


def compunit(value, raw, descriptor_start):
    (name, pos, size, relocations, imports, required, primitives,
     force_link, debug_pos, debug_size) = fields(value, 10)
    name = text(name, True)
    require(type(pos) is int and type(size) is int and pos >= 16 and size > 0
            and pos + size <= descriptor_start and size % 4 == 0, 'object code span')
    require(force_link in (0, 1) and type(force_link) is int, 'force_link flag')
    require(type(debug_pos) is int and type(debug_size) is int and debug_pos >= 0
            and debug_size >= 0 and debug_pos + debug_size <= descriptor_start,
            'debug span')
    rows, reads, writes, used_primitives, offsets = [], [], [], [], set()
    for pair in ml_list(relocations):
        relocation, offset = fields(pair, 2)
        require(isinstance(relocation, Block) and len(relocation.fields) == 1
                and relocation.tag in range(5), 'relocation variant')
        require(type(offset) is int and 0 <= offset <= size - 4 and offset % 4 == 0
                and offset not in offsets, 'relocation offset')
        offsets.add(offset)
        argument = relocation.fields[0]
        if relocation.tag in (1, 3):
            argument = text(argument, True)
            (reads if relocation.tag == 1 else writes).append(argument)
        elif relocation.tag in (2, 4):
            argument = text(argument)
            if relocation.tag == 4:
                used_primitives.append(argument)
        rows.append((relocation.tag, argument, offset))
    require(writes == [name], 'object does not define exactly own compilation unit')
    required = unique([text(x, True) for x in ml_list(required)], 'required unit')
    declared = unique([text(x) for x in ml_list(primitives)], 'declared primitive')
    return {'unit': name, 'interface_imports': crc_map(imports),
            'required_initializers': required, 'global_reads': sorted(set(reads)),
            'provided_globals': writes, 'primitives': sorted(set(declared + used_primitives)),
            '_relocations': rows, '_code': span(raw, pos, size), '_position': pos,
            '_force_link': bool(force_link)}


def code_container(raw, kind):
    require(kind in ('cmo', 'cma') and span(raw, 0, 12) == MAGIC[kind], 'wrong code magic')
    offset = uint(raw, 12, 4)
    require(16 <= offset < len(raw), 'descriptor offset')
    descriptor, end = marshal_at(raw, offset)
    require(end == len(raw), 'trailing code container bytes')
    if kind == 'cmo':
        values = [descriptor]
    else:
        values, custom, ccobjects, ccoptions, dlls = fields(descriptor, 5)
        require(type(custom) is int and custom == 0, 'custom runtime archive unsupported')
        for value in (ccobjects, ccoptions, dlls):
            for string in ml_list(value):
                text(string)
        values = ml_list(values)
    rows = [compunit(value, raw, offset) for value in values]
    require(rows, 'empty archive')
    unique([row['unit'] for row in rows], 'archive unit')
    ranges = sorted((row['_position'], row['_position'] + len(row['_code'])) for row in rows)
    require(all(a[1] <= b[0] for a, b in zip(ranges, ranges[1:])), 'overlapping object code')
    return rows


def bytecode_sections(raw):
    require(len(raw) >= 16 and raw[-12:] == MAGIC['bytecode'], 'wrong bytecode trailer')
    count = uint(raw, len(raw) - 16, 4)
    require(0 < count <= MAX_SECTIONS, 'bytecode section bound')
    toc = len(raw) - 16 - 8 * count
    require(toc >= 0, 'truncated bytecode toc')
    rows = [(span(raw, toc + 8 * i, 4), uint(raw, toc + 8 * i + 4, 4)) for i in range(count)]
    unique([name for name, _ in rows], 'bytecode section')
    start = toc - sum(length for _, length in rows)
    require(start >= 0, 'bytecode sections underflow')
    result = {}
    for name, length in rows:
        result[name.decode('ascii')] = span(raw, start, length)
        start += length
    require({'CODE', 'DATA', 'SYMB', 'CRCS', 'PRIM'} <= set(result), 'incomplete bytecode sections')
    return result


def one_marshal(raw):
    value, end = marshal_at(raw)
    require(end == len(raw), 'extra section marshal frames')
    return value


def symbols(raw):
    count, tree = fields(one_marshal(raw), 2)
    require(type(count) is int and 0 <= count <= MAX_FIELDS, 'global slot count')
    result, seen, stack = {}, set(), [tree]
    while stack:
        node = stack.pop()
        if node == 0:
            continue
        require(isinstance(node, Block) and id(node) not in seen and len(seen) < MAX_ITEMS,
                'cyclic/oversized symbol map')
        seen.add(id(node))
        left, key, slot, right, height = fields(node, 5)
        require(isinstance(key, Block) and len(key.fields) == 1 and key.tag in (0, 1), 'global map key')
        name = text(key.fields[0], key.tag == 0)
        require(type(slot) is int and 0 <= slot < count and type(height) is int and height > 0,
                'global map slot/height')
        identity = (key.tag, name)
        require(identity not in result and slot not in result.values(), 'duplicate global map identity/slot')
        result[identity] = slot
        stack.extend([right, left])
    return count, result


def graph_equal(left, right):
    pending, seen = [(left, right)], set()
    while pending:
        a, b = pending.pop()
        if isinstance(a, Block):
            require(isinstance(b, Block), 'literal graph kind differs')
            key = (id(a), id(b))
            if key in seen:
                continue
            require(len(seen) < MAX_FIELDS, 'literal comparison bound')
            seen.add(key)
            require(a.tag == b.tag and len(a.fields) == len(b.fields), 'literal graph shape differs')
            pending.extend(zip(a.fields, b.fields))
        elif isinstance(a, Scalar):
            require(isinstance(b, Scalar) and a.kind == b.kind and a.bits == b.bits,
                    'literal scalar differs')
        else:
            require(type(a) is type(b) and a == b, 'literal value differs')


def verify_linked_code(raw, units):
    """Derive initializer order from actual SYMB and check every CODE byte.

    Relocation words are checked against actual SYMB/PRIM/DATA, including
    structured literal graphs; all nonrelocation bytes must remain identical.
    The only trailing instruction allowed is the exact OCaml5.4 STOP opcode.
    """
    sections = bytecode_sections(raw)
    count, globals_ = symbols(sections['SYMB'])
    data = one_marshal(sections['DATA'])
    require(isinstance(data, Block) and data.tag == 0 and len(data.fields) == count,
            'DATA global size mismatch')
    primitive_bytes = sections['PRIM']
    require(primitive_bytes.endswith(b'\0'), 'unterminated primitive table')
    primitives = unique([text(x) for x in primitive_bytes[:-1].split(b'\0')], 'primitive')
    crcs = crc_map(one_marshal(sections['CRCS']))
    order = [name for (kind, name), slot in sorted(globals_.items(), key=lambda item: item[1]) if kind == 0]
    require(order and all(name in units for name in order), 'linked unit without code provider')
    offset = 0
    for name in order:
        unit = units[name]
        require(crcs.get(name) == unit['interface_imports'].get(name), 'linked self CRC differs')
        original = unit['_code']
        linked = span(sections['CODE'], offset, len(original))
        expected = bytearray(original)
        for kind, value, at in unit['_relocations']:
            actual_slot = uint(linked, at, 4, 'little')
            if kind == 0:
                require(actual_slot < count, 'literal global slot outside DATA')
                graph_equal(value, data.fields[actual_slot])
                chosen = actual_slot
            elif kind in (1, 2, 3):
                identity = (1 if kind == 2 else 0, value)
                require(identity in globals_, 'missing relocation global')
                chosen = globals_[identity]
            else:
                require(value in primitives, 'missing relocation primitive')
                chosen = primitives.index(value)
            expected[at:at + 4] = chosen.to_bytes(4, 'little')
        require(linked == bytes(expected), 'linked CODE differs outside verified relocation slots')
        offset += len(original)
    # runtime/caml/instruct.h: STOP is opcode 143 in the pinned 5.4.1 enum.
    require(sections['CODE'][offset:] == (143).to_bytes(4, 'little'), 'extra/missing linked CODE or STOP')
    return order


def elf_dynamic_exports(raw):
    """Return defined externally visible ELF64 x86-64 dynamic symbols only.

    A static symbol-table name is never promoted into a runtime export.
    Stripped section tables require a separate bounded DT_HASH/GNU_HASH parser.
    """
    require(span(raw, 0, 7) == b'\x7fELF\x02\x01\x01' and uint(raw, 18, 2, 'little') == 62,
            'unsupported native ELF ABI')
    require(uint(raw, 52, 2, 'little') == 64, 'ELF header size')
    shoff = uint(raw, 40, 8, 'little')
    shsize, shcount = uint(raw, 58, 2, 'little'), uint(raw, 60, 2, 'little')
    require(shsize == 64 and 0 < shcount <= MAX_SECTIONS, 'missing/extended ELF section table')
    headers = [struct.unpack('<IIQQQQIIQQ', span(raw, shoff + i * shsize, shsize)) for i in range(shcount)]
    result = set()
    for header in headers:
        _, kind, _, _, at, size, link, _, _, entry_size = header
        if kind != 11:
            continue
        require(entry_size == 24 and size % 24 == 0 and size // 24 <= MAX_ITEMS
                and link < shcount and headers[link][1] == 3, 'dynamic symbol table bounds')
        strings = span(raw, headers[link][4], headers[link][5])
        for offset in range(at, at + size, 24):
            name, info, other, section, value, length = struct.unpack('<IBBHQQ', span(raw, offset, 24))
            if not section or (info >> 4) not in (1, 2) or (other & 3) not in (0, 3):
                continue
            require(name < len(strings), 'dynamic symbol string index')
            end = strings.find(b'\0', name)
            require(end >= name, 'unterminated dynamic symbol')
            if end > name:
                result.add(text(strings[name:end]))
    return sorted(result)


def decode_artifacts(catalog, raw_by_member, origins):
    """Pure complete inventory decoding; origins are a separately bound input.

    This does not assert catalog provenance or output the final metadata schema.
    Actual context ingress, review-hash binding and linker search/segment binding
    must be completed before an operational six-argument CLI may be issued.
    """
    require(type(catalog) is dict and set(catalog) == {'schema', 'artifacts', 'baseline_link_command'}
            and catalog['schema'] == 'hol_stage2_metadata_catalog_v1', 'closed metadata catalog')
    artifacts = catalog['artifacts']
    require(type(artifacts) is dict and 0 < len(artifacts) <= MAX_ITEMS
            and set(artifacts) == set(raw_by_member) == set(origins), 'complete artifact bytes/origins required')
    interfaces, code, containers, native, bytecodes = {}, {}, {}, {}, {}
    for member, spec in artifacts.items():
        require(type(spec) is dict and set(spec) == {'path', 'sha256', 'kind'}, 'closed artifact row')
        raw = raw_by_member[member]
        require(type(raw) is bytes and 0 < len(raw) <= MAX_FILE
                and hashlib.sha256(raw).hexdigest() == spec['sha256'], 'artifact content pin mismatch')
        kind = spec['kind']
        if kind == 'cmi':
            row = cmi(raw)
            require(row['unit'] not in interfaces, 'duplicate/shadowed CMI unit')
            interfaces[row['unit']] = (member, row)
        elif kind in ('cmo', 'cma'):
            rows = code_container(raw, kind)
            containers[member] = [row['unit'] for row in rows]
            for row in rows:
                require(row['unit'] not in code, 'duplicate/shadowed code unit')
                code[row['unit']] = (member, row)
        elif kind == 'elf':
            native[member] = elf_dynamic_exports(raw)
        elif kind == 'bytecode':
            bytecodes[member] = raw
        else:
            raise ValueError('unrecognized catalog kind')
    require(set(code) <= set(interfaces), 'code provider lacks complete CMI')
    result = []
    for name, (cmi_member, interface) in sorted(interfaces.items()):
        origin = origins[cmi_member]
        require(origin in ('accepted342', 'toolchain', 'fresh36'), 'invalid declared source origin')
        row = {'unit': name, 'cmi_member': cmi_member, 'code_member': None,
               'self_crc': interface['self_crc'], 'interface_imports': dict(interface['interface_imports']),
               'required_initializers': [], 'global_reads': [], 'provided_globals': [], 'primitives': [], 'origin': origin}
        if name in code:
            code_member, implementation = code[name]
            require(origins[code_member] == origin, 'CMI/code origin mismatch')
            require(implementation['interface_imports'].get(name) == row['self_crc'], 'CMI/code self CRC mismatch')
            for imported, crc in implementation['interface_imports'].items():
                require(imported not in row['interface_imports'] or row['interface_imports'][imported] == crc,
                        'CMI/code import CRC mismatch')
                row['interface_imports'][imported] = crc
            row['code_member'] = code_member
            for key in ('required_initializers', 'global_reads', 'provided_globals', 'primitives'):
                row[key] = implementation[key]
        result.append(row)
    for row in result:
        for name, crc in row['interface_imports'].items():
            require(name in interfaces and crc == interfaces[name][1]['self_crc'], 'unresolved imported interface CRC')
    require(len(bytecodes) == 1, 'exactly one linked baseline required')
    baseline_member, baseline_raw = next(iter(bytecodes.items()))
    order = verify_linked_code(baseline_raw, {name: row for name, (_, row) in code.items()})
    return {'units': result, 'code_containers': containers, 'primitive_exports': native,
            'baseline_initializer_order': order, 'baseline_registry': sorted(order),
            'bytecode_member': baseline_member}


def linker_segments(catalog, decoded, context):
    """Join actual selected code segments to exact argv and complete search rows.

    Context search membership must be captured by the future actual reader;
    caller-supplied source fixtures here establish only parser behavior.
    Every earlier shadow entry refuses even if it is absent from the catalog.
    """
    require(type(context) is dict and set(context) == {'cwd', 'stdlib', 'search_members'},
            'closed linker context')
    argv = catalog['baseline_link_command']
    require(type(argv) is list and all(type(a) is str for a in argv)
            and argv.count('unix.cma') == 1 and argv[-2:-1] == ['-o'], 'exact baseline link argv')
    require(not any(a in argv for a in ('-nostdlib', '-nopervasives', '-custom', '-linkall')),
            'unsupported implicit/linkall/custom link policy')
    explicit_arguments = argv[argv.index('unix.cma'):-2]
    require(explicit_arguments and all(a.endswith(('.cmo', '.cma')) for a in explicit_arguments),
            'noncode link argument')
    directories = list(dict.fromkeys([context['cwd'],
        *[argv[i + 1] for i, a in enumerate(argv[:-1]) if a == '-I'], context['stdlib']]))
    membership = context['search_members']
    require(type(membership) is dict and set(membership) == set(directories),
            'complete exact linker search directories required')
    for directory, names in membership.items():
        require(type(directory) is str and directory.startswith('/') and type(names) is list
                and names == sorted(set(names))
                and all(type(n) is str and n not in ('.', '..') and '/' not in n for n in names),
                'invalid directory membership')
    artifacts = catalog['artifacts']
    bypath = {}
    for member, spec in artifacts.items():
        require(spec['path'] not in bypath, 'duplicate artifact path')
        bypath[spec['path']] = member
    def resolve(argument):
        if '/' in argument:
            path = argument
        else:
            candidates = [d + '/' + argument for d in directories if argument in membership[d]]
            require(candidates, 'unresolved explicit linker argument')
            path = candidates[0]
        require(path in bypath and artifacts[bypath[path]]['kind'] in ('cmo', 'cma'),
                'unbound selected linker artifact/shadow')
        return bypath[path]
    explicit = [resolve(a) for a in explicit_arguments]
    unique(explicit, 'explicit linker input')
    implicit = [resolve(context['stdlib'] + '/' + name) for name in ('stdlib.cma', 'std_exit.cmo')]
    require(set(implicit).isdisjoint(explicit), 'implicit standard input duplicated explicitly')
    ordered = [implicit[0], *explicit, implicit[1]]
    actual = decoded['baseline_initializer_order']
    selected = set(actual)
    segments = [{'code_member': member,
                 'units': [u for u in decoded['code_containers'][member] if u in selected]}
                for member in ordered]
    require([u for segment in segments for u in segment['units']] == actual,
            'actual code order differs from complete explicit/implicit link order')
    baseline_member = decoded['bytecode_member']
    output_path = argv[-1] if argv[-1].startswith('/') else context['cwd'] + '/' + argv[-1]
    require(artifacts[baseline_member]['path'] == output_path, 'wrong actual bytecode output path')
    return {'bytecode_member': baseline_member, 'explicit_arguments': explicit_arguments,
            'implicit_standard_inputs': implicit, 'segments': segments}


def metadata_document(catalog, raw_by_member, origins, linker_context, review_bytes, source_bytes, source_member):
    """Produce the exact eight-field consumer schema only from decoded bytes.

    This pure API does not confer authenticity on arguments. In production the
    separately reviewed, bounded ingress must read and bind every argument.
    The complete source-review bytes are hashed; no claimed digest is accepted.
    """
    def pairs(items):
        result = {}
        for name, value in items:
            require(name not in result, 'duplicate review field')
            result[name] = value
        return result
    review = json.loads(review_bytes, object_pairs_hook=pairs,
                        parse_constant=lambda x: (_ for _ in ()).throw(ValueError('nonfinite review')))
    require(type(review) is dict and set(review) == {'schema', 'reader_source_member',
        'reader_source_sha256', 'reader_command', 'complete_fields', 'source_review_passed',
        'execution_authorized', 'proof_acceptance', 'full_port_complete'}, 'closed reader review')
    require(review['schema'] == 'hol_stage2_metadata_reader_source_review_v1'
            and review['reader_source_member'] == source_member
            and review['reader_source_sha256'] == hashlib.sha256(source_bytes).hexdigest(),
            'source review not bound to actual reader bytes')
    require(review['source_review_passed'] is True and review['execution_authorized'] is False
            and review['proof_acceptance'] is False and review['full_port_complete'] is False,
            'wrong source-only review scope')
    expected_fields = {'unit', 'cmi_member', 'code_member', 'self_crc', 'interface_imports',
        'required_initializers', 'global_reads', 'provided_globals', 'primitives',
        'primitive_exports', 'baseline_registry', 'baseline_initializer_order', 'code_containers', 'linkage'}
    require(type(review['complete_fields']) is list and len(review['complete_fields']) == len(expected_fields)
            and set(review['complete_fields']) == expected_fields, 'incomplete reviewed metadata contract')
    decoded = decode_artifacts(catalog, raw_by_member, origins)
    linkage = linker_segments(catalog, decoded, linker_context)
    return {'schema': 'hol_stage2_complete_ocaml_provider_metadata_v1',
            **{key: decoded[key] for key in ('units', 'code_containers', 'primitive_exports',
                'baseline_initializer_order', 'baseline_registry')},
            'metadata_source_review_sha256': hashlib.sha256(review_bytes).hexdigest(),
            'linkage': linkage}


def activate():
    raise ValueError('source candidate only: compressed CMI and closed actual ingress/context remain unimplemented')


if __name__ == '__main__':
    activate()
