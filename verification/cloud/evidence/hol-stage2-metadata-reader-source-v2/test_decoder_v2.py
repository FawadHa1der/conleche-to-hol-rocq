"""Synthetic format tests only; no installed object/compiler/runtime is read."""
import hashlib
import importlib.util
from pathlib import Path
import struct
import unittest

HERE = Path(__file__).parent
spec = importlib.util.spec_from_file_location('candidate', HERE / 'metadata_reader_v2.py')
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)


def block(*values, tag=0):
    value = m.Block(tag, len(values)); value.fields[:] = values; return value


def ml_list(values):
    result = 0
    for value in reversed(values): result = block(value, result)
    return result


def marshal(value):
    objects = 0
    def emit(value):
        nonlocal objects
        if type(value) is int:
            return bytes([0x40 + value]) if 0 <= value < 64 else b'\x02' + value.to_bytes(4, 'big', signed=True)
        if type(value) is bytes:
            objects += 1
            return ((bytes([0x20 + len(value)]) if len(value) < 32 else b'\x0a' + len(value).to_bytes(4, 'big')) + value)
        if isinstance(value, m.Block):
            if value.fields: objects += 1
            head = ((len(value.fields) << 10) | value.tag).to_bytes(4, 'big')
            return b'\x08' + head + b''.join(emit(x) for x in value.fields)
        raise TypeError('fixture kind')
    data = emit(value)
    return struct.pack('>IIIII', 0x8495A6BE, len(data), objects, 0, 0) + data


def imports(name, crc): return ml_list([block(name.encode(), block(bytes.fromhex(crc)))])


def cmi(name):
    initial = m.MAGIC['cmi'] + marshal(block(name.encode(), 0))
    crc = hashlib.md5(initial).hexdigest()
    return initial + marshal(imports(name, crc)) + marshal(0), crc


def cmo(name, crc, literal=None):
    code = b'\x01\0\0\0' + b'\x39\0\0\0' + b'\0' * 4
    relocs = [block(block(name.encode(), tag=3), 8)]
    if literal is not None:
        code += b'\0' * 4
        relocs.insert(0, block(block(literal, tag=0), 12))
    descriptor = block(name.encode(), 16, len(code), ml_list(relocs), imports(name, crc), 0, 0, 0, 0, 0)
    return m.MAGIC['cmo'] + (16 + len(code)).to_bytes(4, 'big') + code + marshal(descriptor)


def bytecode(name, crc, code, literal=None):
    data = block(0) if literal is None else block(0, literal)
    symb = block(len(data.fields), block(0, block(name.encode(), tag=0), 0, 0, 1))
    parts = {'CODE': code + (143).to_bytes(4, 'little'), 'DATA': marshal(data),
             'SYMB': marshal(symb), 'PRIM': b'caml_fixture\0', 'CRCS': marshal(imports(name, crc))}
    body = b''.join(parts.values())
    toc = b''.join(k.encode() + len(v).to_bytes(4, 'big') for k, v in parts.items())
    return body + toc + len(parts).to_bytes(4, 'big') + m.MAGIC['bytecode']


class DecoderTests(unittest.TestCase):
    def test_scalar_and_record(self):
        v, end = m.marshal_at(marshal(block(-4, b'hello', 0)))
        self.assertEqual(m.fields(v, 3), [-4, b'hello', 0])

    def test_shared_self_cycle(self):
        data = b'\x90\x04\x01'
        raw = struct.pack('>IIIII', 0x8495A6BE, len(data), 1, 0, 0) + data
        v, _ = m.marshal_at(raw)
        self.assertIs(v.fields[0], v)
        with self.assertRaises(ValueError): m.ml_list(v)

    def test_compressed_refuses(self):
        with self.assertRaisesRegex(ValueError, 'Zstd'): m.marshal_at(bytes.fromhex('8495a6bd') + b'\0' * 20)

    def test_unknown_custom_refuses(self):
        data = b'\x19evil\0'
        raw = struct.pack('>IIIII', 0x8495A6BE, len(data), 1, 0, 0) + data
        with self.assertRaises(ValueError): m.marshal_at(raw)

    def test_trailing_marshal_refuses(self):
        raw = bytearray(marshal(0)); raw[4:8] = (2).to_bytes(4, 'big'); raw += b'X'
        with self.assertRaises(ValueError): m.marshal_at(bytes(raw))

    def test_object_count_refuses(self):
        raw = bytearray(marshal(b'A')); raw[8:12] = (2).to_bytes(4, 'big')
        with self.assertRaises(ValueError): m.marshal_at(bytes(raw))

    def test_cmi_self_crc(self):
        raw, crc = cmi('Fixture')
        self.assertEqual(m.cmi(raw)['self_crc'], crc)

    def test_cmi_changed_header(self):
        raw, crc = cmi('Fixture'); raw = raw.replace(b'Fixture', b'Fikture', 1)
        with self.assertRaises(ValueError): m.cmi(raw)

    def test_cmi_trailing_refuses(self):
        raw, _ = cmi('Fixture')
        with self.assertRaises(ValueError): m.cmi(raw + b'junk')

    def test_none_crc_is_not_filled(self):
        with self.assertRaisesRegex(ValueError, 'None'): m.crc_map(ml_list([block(b'Fixture', 0)]))

    def test_cmo_descriptor(self):
        _, crc = cmi('Fixture'); rows = m.code_container(cmo('Fixture', crc), 'cmo')
        self.assertEqual(rows[0]['provided_globals'], ['Fixture'])

    def test_container_version_refuses(self):
        _, crc = cmi('Fixture'); raw = cmo('Fixture', crc).replace(b'O036', b'O035')
        with self.assertRaises(ValueError): m.code_container(raw, 'cmo')

    def test_actual_code_bytes_join(self):
        _, crc = cmi('Fixture'); row = m.code_container(cmo('Fixture', crc), 'cmo')[0]
        raw = bytecode('Fixture', crc, row['_code'])
        self.assertEqual(m.verify_linked_code(raw, {'Fixture': row}), ['Fixture'])

    def test_changed_nonrelocation_refuses(self):
        _, crc = cmi('Fixture'); row = m.code_container(cmo('Fixture', crc), 'cmo')[0]
        code = bytearray(row['_code']); code[0] ^= 1
        with self.assertRaises(ValueError): m.verify_linked_code(bytecode('Fixture', crc, bytes(code)), {'Fixture': row})

    def test_changed_global_relocation_refuses(self):
        _, crc = cmi('Fixture'); row = m.code_container(cmo('Fixture', crc), 'cmo')[0]
        code = bytearray(row['_code']); code[8:12] = (1).to_bytes(4, 'little')
        with self.assertRaises(ValueError): m.verify_linked_code(bytecode('Fixture', crc, bytes(code)), {'Fixture': row})

    def test_literal_graph_join(self):
        _, crc = cmi('Fixture'); literal = block(b'constant', 7)
        row = m.code_container(cmo('Fixture', crc, literal), 'cmo')[0]
        code = bytearray(row['_code']); code[12:16] = (1).to_bytes(4, 'little')
        raw = bytecode('Fixture', crc, bytes(code), literal)
        self.assertEqual(m.verify_linked_code(raw, {'Fixture': row}), ['Fixture'])

    def test_wrong_literal_refuses(self):
        _, crc = cmi('Fixture'); row = m.code_container(cmo('Fixture', crc, b'A'), 'cmo')[0]
        code = bytearray(row['_code']); code[12:16] = (1).to_bytes(4, 'little')
        with self.assertRaises(ValueError): m.verify_linked_code(bytecode('Fixture', crc, bytes(code), b'B'), {'Fixture': row})

    def test_empty_or_extended_elf_refuses(self):
        with self.assertRaises(ValueError): m.elf_dynamic_exports(b'\x7fELF' + b'\0' * 60)

    def test_wrong_cli_shape_before_io(self):
        with self.assertRaisesRegex(ValueError, 'six-argument'): m._metadata_with_ops([], '/fixture/python', None, None)


if __name__ == '__main__': unittest.main()
