"""Pure bounded verification of one authenticated gzip/PAX-tar byte string.

No filesystem, extraction, process, network, or member-content cache API exists
here. The inventory is caller-owned authenticated metadata. This module returns
metadata only, and only after complete gzip/trailer/tar/member verification.
"""
import hashlib
import re
import zlib

COMPRESSED_BLOCK = 65536
DECOMPRESSED_BLOCK = 1048576
MAX_PAX_BYTES = 65536
MAX_NAME_BYTES = 4096
MAX_MEMBERS = 16384
MAX_LEAF_BYTES = 256 * 2**20
TRANSIENT_PAYLOAD_RESERVE = 4 * 2**20
POLICY_KEYS = frozenset(('archive_sha256', 'archive_bytes', 'expected_inventory_members',
                         'regular_bytes', 'exact_end_padding', 'max_uncompressed_bytes'))


def _need(value, message):
    if not value:
        raise ValueError(message)


def _integer(value, message, lower=0, upper=None):
    _need(type(value) is int and value >= lower and (upper is None or value <= upper), message)
    return value


def _digest(value):
    _need(type(value) is str and re.fullmatch('[0-9a-f]{64}', value) is not None, 'closed SHA256')
    return value


def _name(value):
    _need(type(value) is str and 0 < len(value.encode('utf-8')) <= MAX_NAME_BYTES, 'bounded member name')
    _need(not value.startswith('/') and not value.endswith('/') and
          all(part not in ('', '.', '..') for part in value.split('/')) and
          all(ord(c) >= 32 and ord(c) != 127 for c in value), 'canonical relative member name')
    return value


class _GzipReader:
    """At most one new 1MiB output block and one caller-borrowed old block."""
    def __init__(self, raw, maximum):
        self.raw = memoryview(raw)
        self.maximum = maximum
        self.decoder = zlib.decompressobj(31)
        self.offset = 0
        self.pending = b''
        self.block = b''
        self.cursor = 0
        self.produced = 0
        self.position = 0
        self.finished = False
        self.max_compressed = 0
        self.max_output = 0

    def _fill(self):
        if self.cursor < len(self.block):
            return True
        if self.finished:
            return False
        self.block = b''
        self.cursor = 0
        while True:
            if self.decoder.eof:
                _need(not self.pending and not self.decoder.unused_data and self.offset == len(self.raw),
                      'extra gzip member or trailing compressed bytes')
                _need(self.decoder.flush(1) == b'', 'unexpected buffered gzip output')
                self.finished = True
                return False
            if self.pending:
                compressed = self.pending
                self.pending = b''
            else:
                _need(self.offset < len(self.raw), 'incomplete gzip envelope')
                end = min(self.offset + COMPRESSED_BLOCK, len(self.raw))
                compressed = self.raw[self.offset:end]
                self.offset = end
            self.max_compressed = max(self.max_compressed, len(compressed))
            try:
                output = self.decoder.decompress(compressed, DECOMPRESSED_BLOCK)
            except zlib.error as error:
                raise ValueError('gzip header/CRC/size/stream failure') from error
            self.pending = self.decoder.unconsumed_tail
            _need(len(self.pending) <= COMPRESSED_BLOCK and not self.decoder.unused_data,
                  'extra gzip envelope or trailing payload')
            _need(len(output) <= DECOMPRESSED_BLOCK, 'bounded decoded block')
            self.produced += len(output)
            _need(self.produced <= self.maximum, 'total decoded stream bound')
            self.max_output = max(self.max_output, len(output))
            if output:
                self.block = output
                return True

    def take(self, count):
        _integer(count, 'positive bounded read', 1, DECOMPRESSED_BLOCK)
        if not self._fill():
            return None
        end = min(self.cursor + count, len(self.block))
        view = memoryview(self.block)[self.cursor:end]
        self.cursor = end
        self.position += len(view)
        return view

    def exact(self, count):
        _integer(count, 'bounded metadata read', 0, MAX_PAX_BYTES)
        target = bytearray(count)
        offset = 0
        while offset < count:
            block = self.take(count - offset)
            _need(block is not None, 'truncated tar metadata')
            target[offset:offset + len(block)] = block
            offset += len(block)
        return bytes(target)

    def zeros(self, count):
        while count:
            block = self.take(min(count, DECOMPRESSED_BLOCK))
            _need(block is not None and not any(block), 'nonzero or truncated tar padding')
            count -= len(block)

    def hash_member(self, count):
        hashed = hashlib.sha256()
        remaining = count
        while remaining:
            block = self.take(min(remaining, DECOMPRESSED_BLOCK))
            _need(block is not None, 'truncated tar member')
            hashed.update(block)
            remaining -= len(block)
        return hashed.hexdigest()


def _tar_number(field):
    _need(field and not (field[0] & 128), 'unsupported base256 tar number')
    value = field.rstrip(b'\0 ').lstrip(b' ')
    _need(not value or re.fullmatch(b'[0-7]+', value) is not None, 'non-octal tar number')
    return int(value, 8) if value else 0


def _tar_string(field):
    head, separator, tail = field.partition(b'\0')
    _need(not separator or not any(tail), 'nonzero tar string suffix')
    try:
        return head.decode('utf-8', 'strict')
    except UnicodeError as error:
        raise ValueError('tar text encoding') from error


def _header(block):
    _need(len(block) == 512, 'complete tar header')
    checksum = _tar_number(block[148:156])
    _need(checksum == sum(block[:148]) + 8 * 32 + sum(block[156:]), 'tar header checksum')
    _need(block[257:263] == b'ustar\0' and block[263:265] == b'00', 'exact POSIX tar header')
    name = _tar_string(block[:100]); prefix = _tar_string(block[345:500])
    if prefix:
        name = prefix + '/' + name
    return {'name': name, 'mode': _tar_number(block[100:108]),
            'uid': _tar_number(block[108:116]), 'gid': _tar_number(block[116:124]),
            'size': _tar_number(block[124:136]), 'mtime': _tar_number(block[136:148]),
            'type': block[156:157], 'link': _tar_string(block[157:257]),
            'device_major': _tar_number(block[329:337]), 'device_minor': _tar_number(block[337:345])}


def _pax(data):
    _need(0 < len(data) <= MAX_PAX_BYTES, 'bounded nonempty PAX header')
    values = {}; offset = 0
    while offset < len(data):
        space = data.find(b' ', offset, min(len(data), offset + 12))
        _need(space > offset, 'PAX decimal record length')
        digits = data[offset:space]
        _need(re.fullmatch(b'[1-9][0-9]*', digits) is not None, 'canonical PAX record length')
        length = int(digits)
        end = offset + length
        _need(space + 2 < end <= len(data) and data[end - 1:end] == b'\n', 'complete PAX record')
        record = data[space + 1:end - 1]
        _need(b'=' in record, 'PAX key/value')
        key, value = record.split(b'=', 1)
        try:
            key = key.decode('ascii'); value = value.decode('utf-8', 'strict')
        except UnicodeError as error:
            raise ValueError('PAX text encoding') from error
        _need(key in ('path', 'mtime', 'size', 'uid', 'gid', 'uname', 'gname') and key not in values,
              'unsupported or duplicate PAX key')
        _need('\0' not in value and '\n' not in value, 'PAX value control character')
        values[key] = value
        offset = end
    _need(offset == len(data) and 'mtime' in values, 'exact PAX extent and explicit mtime')
    return values


def _pax_integer(value):
    _need(type(value) is str and re.fullmatch('(?:0|[1-9][0-9]{0,19})', value) is not None,
          'bounded PAX natural integer')
    return int(value)


def _mtime_ns(value):
    _need(type(value) is str and re.fullmatch(r'-?(?:0|[1-9][0-9]{0,19})(?:\.[0-9]{1,9})?', value) is not None,
          'bounded exact nanosecond PAX mtime')
    negative = value.startswith('-'); value = value[1:] if negative else value
    whole, separator, fraction = value.partition('.')
    result = int(whole) * 10**9 + (int(fraction.ljust(9, '0')) if separator else 0)
    return -result if negative else result


def verify_archive(archive_bytes, expected_inventory, policy):
    """Authenticate the complete stream before returning any digest evidence.

    The caller separately owns/authenticates inventory bytes and reserves its
    object/index memory. No result contains an archive or member byte buffer.
    """
    _need(type(policy) is dict and set(policy) == POLICY_KEYS, 'closed archive verification policy')
    _need(type(archive_bytes) is bytes, 'immutable authenticated archive bytes')
    expected_size = _integer(policy['archive_bytes'], 'archive leaf bound', 1, MAX_LEAF_BYTES)
    _need(len(archive_bytes) == expected_size and hashlib.sha256(archive_bytes).hexdigest() == _digest(policy['archive_sha256']),
          'exact archive digest and byte length before decode')
    count = _integer(policy['expected_inventory_members'], 'finite member bound', 1, MAX_MEMBERS)
    maximum = _integer(policy['max_uncompressed_bytes'], 'decoded stream cap', 10240, MAX_LEAF_BYTES)
    regular_bytes = _integer(policy['regular_bytes'], 'declared regular-byte sum', 0, maximum)
    end_padding = _integer(policy['exact_end_padding'], 'exact end-padding bound', 1024, 11264)
    _need(end_padding % 512 == 0, 'aligned exact end padding')
    _need(type(expected_inventory) is dict and len(expected_inventory) == count, 'complete fixed inventory size')
    index = {}; expected_regular = 0; expected_file_count = 0
    for number, (name, row) in enumerate(expected_inventory.items()):
        _name(name)
        _need(type(row) is dict and row.get('kind') in ('file', 'directory'), 'regular/directory inventory only')
        mode = _integer(row['mode'], 'inventory mode', 0, 0o177777)
        _integer(row['uid'], 'inventory uid', 0, 2**32 - 1); _integer(row['gid'], 'inventory gid', 0, 2**32 - 1)
        _need(type(row['mtime_ns']) is int and abs(row['mtime_ns']) < 2**80, 'primitive bounded inventory nanoseconds')
        if row['kind'] == 'file':
            _need(mode & 0o170000 == 0o100000, 'regular inventory mode')
            expected_regular += _integer(row['size'], 'inventory leaf size', 0, MAX_LEAF_BYTES)
            _digest(row['sha256']); expected_file_count += 1
        else:
            _need(mode & 0o170000 == 0o040000, 'directory inventory mode')
        index[name] = number
    _need(expected_regular == regular_bytes, 'complete declared regular-byte sum')
    seen = bytearray(count); seen_count = 0; file_count = 0; checked_regular = 0
    reader = _GzipReader(archive_bytes, maximum)
    pending_pax = None; maximum_pax = 0; last_end = 0; padding = 0
    while True:
        header_bytes = reader.exact(512)
        if not any(header_bytes):
            _need(pending_pax is None, 'orphan PAX header at end')
            padding = 512
            while True:
                block = reader.take(DECOMPRESSED_BLOCK)
                if block is None:
                    break
                _need(not any(block), 'nonzero data after first tar end block')
                padding += len(block)
                _need(padding <= 11264, 'excess tar end padding')
            break
        header = _header(header_bytes)
        _need(not header['link'] and header['device_major'] == header['device_minor'] == 0,
              'link/device metadata excluded')
        if header['type'] == b'x':
            _need(pending_pax is None and header['name'] == '././@PaxHeader', 'single local PAX header')
            _integer(header['size'], 'bounded PAX payload size', 1, MAX_PAX_BYTES)
            maximum_pax = max(maximum_pax, header['size'])
            pending_pax = _pax(reader.exact(header['size']))
            reader.zeros((-header['size']) % 512)
            continue
        _need(header['type'] in (b'0', b'\0', b'5') and pending_pax is not None,
              'regular/directory member with exact local PAX metadata required')
        pax = pending_pax; pending_pax = None
        full_name = pax.get('path', header['name'])
        _need(not full_name.endswith('//'), 'noncanonical repeated trailing separator')
        name = _name(full_name.rstrip('/'))
        _need(name in index and not seen[index[name]], 'unexpected or duplicate tar member')
        expected = expected_inventory[name]
        uid = _pax_integer(pax['uid']) if 'uid' in pax else header['uid']
        gid = _pax_integer(pax['gid']) if 'gid' in pax else header['gid']
        size = _pax_integer(pax['size']) if 'size' in pax else header['size']
        _need((header['mode'], uid, gid) == (expected['mode'] & 0o7777, expected['uid'], expected['gid']),
              'archive mode/uid/gid differs')
        _need(_mtime_ns(pax['mtime']) == expected['mtime_ns'], 'archive nanosecond mtime differs')
        if expected['kind'] == 'file':
            _need(header['type'] in (b'0', b'\0') and not full_name.endswith('/') and size == expected['size'],
                  'archive regular member type/size differs')
            _need(reader.hash_member(size) == expected['sha256'], 'complete member SHA256 differs')
            checked_regular += size; file_count += 1
        else:
            _need(header['type'] == b'5' and size == 0, 'archive directory type/size differs')
        reader.zeros((-size) % 512)
        seen[index[name]] = 1; seen_count += 1; last_end = reader.position
    _need(reader.finished and reader.position == reader.produced, 'complete decoded stream consumed')
    _need(seen_count == count and all(seen) and file_count == expected_file_count and checked_regular == regular_bytes,
          'complete inventory membership and file-byte closure')
    _need(reader.position - last_end == padding == end_padding and reader.position % 10240 == 0,
          'exact zero tar end padding and record alignment')
    return {'schema': 'promotion_in_memory_complete_archive_verification_v1',
            'archive_sha256': policy['archive_sha256'], 'archive_bytes': expected_size,
            'inventory_members_verified': seen_count, 'regular_files_verified': file_count,
            'regular_bytes_verified': checked_regular, 'observed_uncompressed_bytes': reader.position,
            'zero_end_padding_bytes': padding, 'single_gzip_envelope_crc_size_eof_verified': True,
            'complete_member_metadata_and_sha256_verified': True,
            'maximum_compressed_block_bytes': reader.max_compressed,
            'maximum_decompressed_block_bytes': reader.max_output,
            'maximum_pax_payload_bytes': maximum_pax, 'inventory_index_entries': len(index),
            'seen_bitmap_bytes': len(seen), 'transient_payload_workspace_reserve_bytes': TRANSIENT_PAYLOAD_RESERVE,
            'member_payload_cache_bytes': 0, 'archive_or_member_bytes_returned': False,
            'filesystem_or_process_access_performed': False,
            'usable_as_origin': False, 'proof_acceptance': False, 'full_port_complete': False}
