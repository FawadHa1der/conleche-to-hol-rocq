"""G04 metadata reader V2: operational SOURCE CANDIDATE, not yet executed.
Anchored input capture derives complete metadata from actual pinned bytes.
One compiler-libs child handles compressed CMIs inside ordinary job38.
No production plan, native origin or proof acceptance is supplied by this file.
"""
import hashlib

import json

import math

import os

from pathlib import PurePosixPath

import re

import stat

import sys

SCHEMA='hol_stage2_complete_artifact_observations_v1'

SCOPE='finite_before_after_content_identity_alias_membership'

MAX_CATALOG_BYTES=8*2**20

MAX_FILES=50000

MAX_ROOTS=256

MAX_PATHS=50000

MAX_ENTRIES=100000

MAX_PATH_TEXT_BYTES=16*2**20

MAX_FILE_BYTES=2*2**30

MAX_TOTAL_READ_BYTES=64*2**30

CHUNK_BYTES=2**20

FORBIDDEN_ROOTS=('/proc','/sys','/dev')

def require(ok,message):
    if not ok:raise ValueError(message)

def canonical_json(value):return json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=True).encode()+b'\n'

def strict_json(raw):
    def pairs(items):
        result={}
        for name,value in items:
            require(name not in result,'duplicate JSON key');result[name]=value
        return result
    def invalid(value):raise ValueError('nonfinite JSON number')
    def finite(value):
        number=float(value);require(math.isfinite(number),'overflow JSON number');return number
    return json.loads(raw,object_pairs_hook=pairs,parse_constant=invalid,parse_float=finite)

def path_text(value):
    require(type(value)is str and value.isascii()and len(value)<=4096,'path must be bounded ASCII text')
    require(value.startswith('/')and not value.startswith('//'),'exactly one leading slash required')
    path=PurePosixPath(value)
    require(path.is_absolute()and str(path)==value and '..'not in path.parts and not any(ord(c)<32 or ord(c)==127 for c in value),'noncanonical absolute path')
    require(not any(path==PurePosixPath(root)or PurePosixPath(root)in path.parents for root in FORBIDDEN_ROOTS),'resource/special filesystem path outside artifact scope')
    return path

def child_name(value):
    require(type(value)is str and len(value)<=255 and re.fullmatch('[A-Za-z0-9_.-]+',value)and value not in('.','..'),'unrepresentable membership entry')
    return value

def natural(value,positive=False):
    require(type(value)is int and value>=(1 if positive else 0),'invalid stat integer')
    return value

def stat_record(value,target=None):
    for key in ('st_dev','st_ino','st_mode','st_nlink','st_size','st_mtime_ns','st_ctime_ns'):
        natural(getattr(value,key),key in('st_ino','st_nlink'))
    kind=stat.S_IFMT(value.st_mode)
    require(kind in(stat.S_IFREG,stat.S_IFDIR,stat.S_IFLNK),'special artifact path refused before byte access')
    directory=kind==stat.S_IFDIR
    if not directory:require(value.st_nlink==1,'hardlinked regular/symlink artifact refused')
    if kind==stat.S_IFLNK:
        require(type(target)is str and target and target.isascii()and not any(ord(c)<32 or ord(c)==127 for c in target),'invalid symlink text')
    else:require(target is None,'unexpected symlink target')
    return {'kind':{stat.S_IFREG:'regular',stat.S_IFDIR:'directory',stat.S_IFLNK:'symlink'}[kind],
            'dev':value.st_dev,'ino':value.st_ino,'mode':value.st_mode,'nlink':value.st_nlink,
            'size':None if directory else value.st_size,'mtime_ns':None if directory else value.st_mtime_ns,
            'ctime_ns':None if directory else value.st_ctime_ns,'link_target':target}

class _OS:
    """Actual readonly syscall surface; exercised only through owned-fixture guards."""
    lstat=staticmethod(os.lstat)
    readlink=staticmethod(os.readlink)
    open=staticmethod(os.open)
    close=staticmethod(os.close)
    fstat=staticmethod(os.fstat)
    read=staticmethod(os.read)
    listdir=staticmethod(os.listdir)

class _Capture:
    """One finite pass; IO injection is private and used only by source fixtures."""
    def __init__(self,ops):
        self.ops=ops;self.raw={};self.paths={};self.files={};self.trees={};self.total_bytes=0;self.entries=0;self.path_bytes=0

    def record_identity(self,path,row):
        path_text(path)
        if path in self.raw:require(self.raw[path]==row,'path identity changed within one observation pass')
        require(path in self.raw or len(self.raw)<MAX_PATHS,'path identity count bound')
        if path not in self.raw:
            self.path_bytes+=len(path);require(self.path_bytes<=MAX_PATH_TEXT_BYTES,'total identity path text bound')
        self.raw[path]=row
        return row

    def entry_identity(self,parent,name):
        """No-follow metadata for one component under an already anchored FD."""
        require(type(name)is str and name not in('','.','..')and '/'not in name,'invalid anchored component')
        first=self.ops.lstat(name,dir_fd=parent)
        target=self.ops.readlink(name,dir_fd=parent)if stat.S_ISLNK(first.st_mode)else None
        row=stat_record(first,target)
        require(stat_record(self.ops.lstat(name,dir_fd=parent),target)==row,'path changed around lstat/readlink')
        return row

    def raw_identity(self,path):
        """Capture metadata without following any ancestor symlink in a syscall.

        Every non-root metadata call is one dir_fd-relative component. Canonical
        parents are opened O_NOFOLLOW|O_DIRECTORY and matched to captured inode
        identity before the next component. A leaf may itself be a symlink.
        """
        path_text(path)
        flags=os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW|os.O_CLOEXEC|os.O_DIRECTORY
        parent=None
        try:
            parent=self.ops.open('/',flags)
            row=stat_record(self.ops.fstat(parent))
            require(row['kind']=='directory','filesystem root is not a directory')
            self.record_identity('/',row)
            components=list(PurePosixPath(path).parts[1:]);current=''
            for index,name in enumerate(components):
                current+='/'+name;path_text(current)
                row=self.record_identity(current,self.entry_identity(parent,name))
                if index==len(components)-1:break
                require(row['kind']=='directory','metadata ancestor is not a canonical directory')
                child=self.ops.open(name,flags,dir_fd=parent)
                try:require(stat_record(self.ops.fstat(child))==row,'descriptor differs from captured canonical inode')
                except BaseException:self.ops.close(child);raise
                previous=parent;parent=child
                self.ops.close(previous)
            return row
        finally:
            if parent is not None:self.ops.close(parent)

    def resolve(self,path):
        pending=list(path_text(path).parts[1:]);resolved=[];hops=0
        self.raw_identity('/')
        while pending:
            part=pending.pop(0)
            if part in('','.'):continue
            if part=='..':
                require(resolved,'symlink escapes filesystem root');resolved.pop();continue
            candidate='/'+ '/'.join(resolved+[part]);row=self.raw_identity(candidate)
            if row['kind']=='symlink':
                hops+=1;require(hops<=40,'symlink cycle or excessive chain')
                target=row['link_target']
                require(not target.startswith('//'),'double-leading-slash symlink target refused')
                if target.startswith('/'):resolved=[]
                pending=target.split('/')+pending
            else:
                require(not pending or row['kind']=='directory','nondirectory path ancestor')
                resolved.append(part)
        target='/'+ '/'.join(resolved);path_text(target)
        require(self.raw_identity(target)['kind']!='symlink','canonical target still aliases')
        return target

    def bind(self,path):
        path=str(path_text(path))
        if path=='/':target='/';before=self.raw_identity('/')
        else:
            lexical_parent=str(PurePosixPath(path).parent)
            parent=self.resolve(lexical_parent)
            leaf=str(PurePosixPath(parent)/PurePosixPath(path).name)
            before=self.raw_identity(leaf)
            target=self.resolve(path)
            require(self.resolve(lexical_parent)==parent,'lexical parent alias changed during traversal')
            require(self.raw_identity(leaf)==before,'lexical identity changed during alias traversal')
            self.record_identity(path,before)
        row={**before,'canonical_path':target}
        if path in self.paths:require(self.paths[path]==row,'canonical alias changed within observation')
        self.paths[path]=row
        for ancestor in PurePosixPath(path).parents:
            if str(ancestor)not in self.paths:self.bind(str(ancestor))
        return target,row

    def complete_paths(self):
        while set(self.raw)-set(self.paths):
            for path in sorted(set(self.raw)-set(self.paths)):self.bind(path)

    def open_canonical(self,path,directory=False):
        """Walk canonical components using anchored no-follow directory FDs."""
        target,expected=self.bind(path)
        require(target==path,'FD target must already be canonical')
        expected_kind='directory'if directory else'regular'
        require(expected['kind']==expected_kind,'wrong file kind before descriptor open')
        flags=os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW|os.O_CLOEXEC
        parent=None
        try:
            parent=self.ops.open('/',flags|os.O_DIRECTORY)
            require(stat_record(self.ops.fstat(parent))==self.raw_identity('/'),'root directory descriptor identity changed')
            components=list(PurePosixPath(path).parts[1:])
            if not components:
                require(directory,'filesystem root cannot be artifact bytes');result=parent;parent=None;return result
            current=''
            for index,name in enumerate(components):
                current+='/'+name
                is_directory=index<len(components)-1 or directory
                before=self.raw_identity(current)
                require(before['kind']==('directory'if is_directory else'regular'),'noncanonical descriptor ancestor/leaf')
                child=self.ops.open(name,flags|(os.O_DIRECTORY if is_directory else 0),dir_fd=parent)
                try:require(stat_record(self.ops.fstat(child))==before,'descriptor differs from captured canonical inode')
                except BaseException:self.ops.close(child);raise
                previous=parent;parent=child
                self.ops.close(previous)
            result=parent;parent=None;return result
        finally:
            if parent is not None:self.ops.close(parent)

    def hash_file(self,path):
        target,leaf=self.bind(path)
        require(leaf['kind']in('regular','symlink'),'catalog file is not regular or a regular-file alias')
        expected=self.raw_identity(target)
        require(expected['kind']=='regular'and expected['size']<=MAX_FILE_BYTES,'file byte-size bound')
        fd=self.open_canonical(target);digest=hashlib.sha256();count=0
        try:
            while True:
                block=self.ops.read(fd,CHUNK_BYTES)
                require(type(block)is bytes and len(block)<=CHUNK_BYTES,'invalid readonly stream block')
                if not block:break
                count+=len(block);self.total_bytes+=len(block)
                require(count<=expected['size']and self.total_bytes<=MAX_TOTAL_READ_BYTES,'byte read exceeded captured size or total bound')
                digest.update(block)
            require(count==expected['size'],'byte stream shorter than captured regular size')
            require(stat_record(self.ops.fstat(fd))==expected,'file identity changed across byte read')
        finally:self.ops.close(fd)
        self.bind(path);self.bind(target)
        self.files[path]=digest.hexdigest()

    def inventory(self,root):
        canonical,identity=self.bind(root)
        require(identity['kind']=='directory','inventory root is a directory alias or non-directory')
        members={};pending=[root]
        while pending:
            directory=pending.pop();target,row=self.bind(directory)
            require(row['kind']=='directory','recursive inventory crossed a directory alias')
            fd=self.open_canonical(target,directory=True)
            try:
                names=self.ops.listdir(fd)
                require(type(names)is list and len(names)==len(set(names)),'duplicate/invalid directory listing')
                for name in names:child_name(name)
                names=sorted(names)
                require(stat_record(self.ops.fstat(fd))==self.raw_identity(target),'directory descriptor changed around listing')
            finally:self.ops.close(fd)
            self.bind(directory)
            for name in names:
                self.entries+=1;require(self.entries<=MAX_ENTRIES,'recursive membership count bound')
                path=str(PurePosixPath(directory)/name);resolved,entry=self.bind(path)
                if entry['kind']=='symlink':require(self.raw_identity(resolved)['kind']=='regular','recursive directory aliases refused')
                relative=str(PurePosixPath(path).relative_to(PurePosixPath(root)))
                members[relative]={'kind':entry['kind'],'canonical_path':resolved}
                if entry['kind']=='directory':pending.append(path)
        self.trees[root]=members

    def snapshot(self,catalog):
        for root in catalog['roots']:self.inventory(root)
        for path in catalog['files']:self.hash_file(path)
        self.complete_paths()
        # Check identities after all byte and membership operations; retain full
        # maps rather than only a digest summary. A second pass follows outside.
        for path,expected in list(self.paths.items()):
            self.bind(path);require(self.paths[path]==expected,'final identity changed')
        self.complete_paths()
        # Membership is the terminal guard after all byte/identity callbacks.
        # Regular-file additions do not change retained directory identity.
        original_trees=dict(self.trees)
        for root,expected in original_trees.items():
            self.inventory(root);require(self.trees[root]==expected,'terminal recursive membership changed')
        require(set(self.paths)==set(self.raw),'terminal membership introduced unbound alias identities')
        for root,members in self.trees.items():
            descendants={str(PurePosixPath(path).relative_to(PurePosixPath(root)))for path in self.paths if path!=root and PurePosixPath(root)in PurePosixPath(path).parents}
            require(set(members)==descendants,'captured alias/ancestor introduces unenumerated tree descendant')
        return {'files':self.files,'paths':self.paths,'trees':self.trees}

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


def decode_artifacts(catalog, raw_by_member, origins, decoded_cmis=None):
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
            row = cmi(raw) if decoded_cmis is None else decoded_cmis[member]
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


def metadata_document(catalog, raw_by_member, origins, linker_context, review_bytes, source_bytes, source_member, decoded_cmis=None):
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
    decoded = decode_artifacts(catalog, raw_by_member, origins, decoded_cmis)
    linkage = linker_segments(catalog, decoded, linker_context)
    return {'schema': 'hol_stage2_complete_ocaml_provider_metadata_v1',
            **{key: decoded[key] for key in ('units', 'code_containers', 'primitive_exports',
                'baseline_initializer_order', 'baseline_registry')},
            'metadata_source_review_sha256': hashlib.sha256(review_bytes).hexdigest(),
            'linkage': linkage}


# Operational ingress is deliberately separate from pure decoding. Tests inject
# filesystem and child backends; actual activation uses only _OS and _run_child.
import selectors
import subprocess
import time

HELPER_SHA = '227d46337414f04982ba5eb38e7f4d4b7f1314c011284fa33151a14e19858ac6'
MAX_CMI_BYTES = 16 * 2**20
MAX_CMI_TOTAL = 256 * 2**20
MAX_CMI_COUNT = 20000
MAX_EXPANDED = 128 * 2**20
MAX_HELPER_STDOUT = 8 * 2**20
MAX_HELPER_STDERR = 2**20
MAX_RETAIN_BYTES = 256 * 2**20
HELPER_SECONDS = 20


def json_fields(value, names):
    require(type(value) is dict and set(value) == set(names), 'wrong closed JSON fields')
    return value


def sha256_text(value):
    require(type(value) is str and re.fullmatch('[0-9a-f]{64}', value), 'invalid SHA256')
    return value


def json_document(raw, maximum=MAX_CATALOG_BYTES):
    require(type(raw) is bytes and 0 < len(raw) <= maximum, 'JSON byte bound')
    return strict_json(raw)


def _read_payload(capture, path, maximum, canonical_only=False):
    path = str(path_text(path))
    target, row = capture.bind(path)
    if canonical_only:
        require(target == path and row['kind'] == 'regular', 'canonical regular input required')
    expected = capture.raw_identity(target)
    require(expected['kind'] == 'regular' and 0 < expected['size'] <= maximum,
            'retained payload size/kind bound')
    fd = capture.open_canonical(target)
    chunks, count = [], 0
    try:
        while True:
            wanted = min(CHUNK_BYTES, maximum - count + 1)
            chunk = capture.ops.read(fd, wanted)
            require(type(chunk) is bytes and len(chunk) <= wanted, 'byte stream type/length')
            if not chunk:
                break
            count += len(chunk); capture.total_bytes += len(chunk)
            require(count <= expected['size'] and capture.total_bytes <= MAX_TOTAL_READ_BYTES,
                    'payload grew or complete read budget exceeded')
            chunks.append(chunk)
        require(count == expected['size'] and stat_record(capture.ops.fstat(fd)) == expected,
                'payload length/descriptor identity changed')
    finally:
        capture.ops.close(fd)
    capture.bind(path); capture.bind(target); capture.complete_paths()
    raw = b''.join(chunks)
    capture.files[path] = hashlib.sha256(raw).hexdigest()
    return raw


def marshal_frame_bound(raw, pos):
    """Check allocation declarations before any compiler-libs deserialization."""
    magic = uint(raw, pos, 4)
    if magic == 0x8495A6BE:
        header, length = 20, uint(raw, pos + 4, 4)
        expanded = length
        count, words32, words64 = [uint(raw, pos + i, 4) for i in (8, 12, 16)]
    elif magic == 0x8495A6BF:
        require(uint(raw, pos + 4, 4) == 0, 'reserved big Marshal header')
        header, length = 32, uint(raw, pos + 8, 8)
        expanded = length
        count, words64 = uint(raw, pos + 16, 8), uint(raw, pos + 24, 8)
        words32 = 0
    elif magic == 0x8495A6BD:
        header = uint(raw, pos + 4, 1)
        require(10 <= header <= 55, 'compressed header size/reserved bits')
        span(raw, pos, header)
        cursor = pos + 5
        values = []
        for bound in (MAX_CMI_BYTES, MAX_EXPANDED, MAX_OBJECTS, MAX_EXPANDED // 4, MAX_EXPANDED // 8):
            value = 0
            for _ in range(10):
                require(cursor < pos + header, 'compressed VLQ crosses header')
                byte = uint(raw, cursor, 1); cursor += 1
                value = (value << 7) | (byte & 127)
                require(value <= bound, 'compressed allocation declaration exceeds bound')
                if not byte & 128:
                    break
            else:
                raise ValueError('compressed VLQ width')
            values.append(value)
        require(cursor == pos + header, 'compressed header trailing bytes')
        length, expanded, count, words32, words64 = values
    else:
        raise ValueError('wrong CMI Marshal magic')
    require(0 < length <= MAX_CMI_BYTES and 0 < expanded <= MAX_EXPANDED and
            count <= MAX_OBJECTS and words32 <= MAX_EXPANDED // 4 and words64 <= MAX_EXPANDED // 8,
            'CMI Marshal allocation declaration exceeds bound')
    span(raw, pos + header, length)
    return pos + header + length, expanded, count, words64 * 8


def cmi_bound(raw):
    require(type(raw) is bytes and 0 < len(raw) <= MAX_CMI_BYTES and raw[:12] == MAGIC['cmi'],
            'exact bounded OCaml5.4 CMI required')
    position, expanded, objects, heap = 12, 0, 0, 0
    first_end = None
    for _ in range(3):
        position, e, n, h = marshal_frame_bound(raw, position)
        expanded += e; objects += n; heap += h
        if first_end is None:
            first_end = position
    require(position == len(raw) and expanded <= MAX_EXPANDED and objects <= MAX_OBJECTS and heap <= MAX_EXPANDED,
            'complete CMI frame/allocation bound')
    return hashlib.md5(raw[:first_end]).hexdigest()


def prepare_cmi_stream(cmi_raw):
    require(type(cmi_raw) is dict and 0 < len(cmi_raw) <= MAX_CMI_COUNT, 'CMI batch count')
    chunks = [b'HOL_STAGE2_RAW_CMI_V2\n', str(len(cmi_raw)).encode() + b'\n']
    expected, total = {}, 0
    for member, raw in sorted(cmi_raw.items()):
        require(type(member) is str and re.fullmatch(r'artifacts/[A-Za-z0-9_.-]+', member)
                and len(member) <= 4096, 'bounded CMI logical member')
        self_crc = cmi_bound(raw)
        total += len(raw); require(total <= MAX_CMI_TOTAL, 'complete CMI batch byte bound')
        expected[member] = {'raw_bytes': len(raw), 'raw_sha256': hashlib.sha256(raw).hexdigest(),
            'raw_blake2b256': hashlib.blake2b(raw, digest_size=32).hexdigest(), 'self_crc': self_crc}
        chunks.extend([member.encode() + b'\n', str(len(raw)).encode() + b'\n', raw, b'\n'])
    chunks.append(b'\0')
    return chunks, expected


def join_cmi_stdout(raw, expected):
    document = json_fields(json_document(raw, MAX_HELPER_STDOUT), ('schema', 'rows'))
    require(document['schema'] == 'hol_stage2_raw_cmi_decode_v2' and type(document['rows']) is list,
            'wrong raw CMI helper stdout')
    require(len(document['rows']) == len(expected), 'missing/extra CMI helper row')
    result = {}
    order = []
    for row in document['rows']:
        json_fields(row, ('member', 'raw_blake2b256', 'raw_bytes', 'unit', 'self_crc', 'interface_imports'))
        member = row['member']
        require(member in expected and member not in result, 'unrequested/duplicate helper CMI')
        order.append(member)
        require(type(row['raw_bytes']) is int and row['raw_bytes'] == expected[member]['raw_bytes'] and
                row['raw_blake2b256'] == expected[member]['raw_blake2b256'] and
                row['self_crc'] == expected[member]['self_crc'], 'helper not joined to exact raw CMI bytes')
        name = row['unit']
        require(type(name) is str and re.fullmatch('[A-Z][A-Za-z0-9_]*', name), 'invalid decoded CMI unit')
        require(type(row['interface_imports']) is list and len(row['interface_imports']) <= MAX_ITEMS,
                'complete imported interface list required')
        imports = {}
        for pair in row['interface_imports']:
            require(type(pair) is list and len(pair) == 2, 'import pair shape')
            imported, crc = pair
            require(type(imported) is str and re.fullmatch('[A-Z][A-Za-z0-9_]*', imported)
                    and imported not in imports, 'duplicate/invalid imported unit')
            require(type(crc) is str and re.fullmatch('[0-9a-f]{32}', crc),
                    'optional import CRC None cannot be invented under frozen binder')
            imports[imported] = crc
        require(imports.get(name) == row['self_crc'], 'decoded CMI self import differs')
        result[member] = {'unit': name, 'self_crc': row['self_crc'], 'interface_imports': imports}
    require(order == sorted(expected), 'CMI helper changed input order')
    return result


def validate_reader_review(raw, context, source_raw, command):
    review = json_fields(json_document(raw), ('schema', 'reader_source_member', 'reader_source_sha256',
        'reader_command', 'complete_fields', 'source_review_passed', 'execution_authorized',
        'proof_acceptance', 'full_port_complete'))
    require(review['schema'] == 'hol_stage2_metadata_reader_source_review_v1' and
            review['reader_source_member'] == context['reader_source_member'] and
            review['reader_source_sha256'] == hashlib.sha256(source_raw).hexdigest() and
            review['reader_command'] == command and review['source_review_passed'] is True and
            all(review[k] is False for k in ('execution_authorized', 'proof_acceptance', 'full_port_complete')),
            'missing exact source-only reader review before child execution')
    complete = {'unit', 'cmi_member', 'code_member', 'self_crc', 'interface_imports',
        'required_initializers', 'global_reads', 'provided_globals', 'primitives',
        'primitive_exports', 'baseline_registry', 'baseline_initializer_order', 'code_containers', 'linkage'}
    require(type(review['complete_fields']) is list and len(review['complete_fields']) == len(complete)
            and set(review['complete_fields']) == complete, 'incomplete source review contract')
    return review


class HelperFailure(ValueError):
    def __init__(self, message, stdout=b'', stderr=b'', returncode=None):
        super().__init__(message)
        self.stdout, self.stderr, self.returncode = stdout, stderr, returncode


def _run_child(command, environment, cwd, chunks):
    """One exact inherited-group child; bounded concurrent pipe collection.

    No new session/group is created. The ordinary runner remains responsible
    for the entire job group. Only this Popen child may be signaled on failure.
    """
    deadline = time.monotonic() + HELPER_SECONDS
    proc = subprocess.Popen(command, cwd=cwd, env=environment, stdin=subprocess.PIPE,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, close_fds=True, start_new_session=False)
    selector = None
    stdout, stderr = bytearray(), bytearray()
    index, offset, sent_all = 0, 0, False
    try:
        selector = selectors.DefaultSelector()
        for stream, event, label in ((proc.stdin, selectors.EVENT_WRITE, 'in'),
                (proc.stdout, selectors.EVENT_READ, 'out'), (proc.stderr, selectors.EVENT_READ, 'err')):
            os.set_blocking(stream.fileno(), False); selector.register(stream, event, label)
        while selector.get_map():
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise HelperFailure('CMI child deadline', bytes(stdout), bytes(stderr), proc.poll())
            events = selector.select(min(remaining, 0.1))
            for key, event in events:
                stream, label = key.fileobj, key.data
                if label == 'in':
                    try:
                        written = os.write(stream.fileno(), memoryview(chunks[index])[offset:offset + 65536])
                    except BrokenPipeError:
                        raise HelperFailure('CMI child closed before complete raw input', bytes(stdout), bytes(stderr), proc.poll())
                    require(written > 0, 'CMI child stdin made no progress')
                    offset += written
                    if offset == len(chunks[index]):
                        index += 1; offset = 0
                    if index == len(chunks):
                        sent_all = True; selector.unregister(stream); stream.close()
                else:
                    destination, maximum = (stdout, MAX_HELPER_STDOUT) if label == 'out' else (stderr, MAX_HELPER_STDERR)
                    block = os.read(stream.fileno(), min(65536, maximum - len(destination) + 1))
                    if not block:
                        selector.unregister(stream); stream.close()
                    else:
                        destination.extend(block)
                        if len(destination) > maximum:
                            raise HelperFailure('CMI child output exceeded bound; retained prefix only',
                                                bytes(stdout), bytes(stderr), proc.poll())
        remaining = deadline - time.monotonic()
        require(remaining > 0, 'CMI child deadline before wait')
        code = proc.wait(timeout=remaining)
        if code != 0 or not sent_all or stderr:
            raise HelperFailure('CMI child failed or emitted diagnostic bytes', bytes(stdout), bytes(stderr), code)
        return {'stdout': bytes(stdout), 'stderr': bytes(stderr), 'returncode': code, 'input_complete': sent_all}
    except HelperFailure:
        raise
    except BaseException as exc:
        raise HelperFailure('CMI child collection failed: ' + type(exc).__name__ + ': ' + str(exc),
                            bytes(stdout), bytes(stderr), proc.poll()) from exc
    finally:
        if selector is not None:
            selector.close()
        for stream in (proc.stdin, proc.stdout, proc.stderr):
            if not stream.closed:
                stream.close()
        if proc.poll() is None:
            proc.kill()
        proc.wait(timeout=1)


def _metadata_catalog(raw):
    value = json_fields(json_document(raw), ('schema', 'artifacts', 'baseline_link_command'))
    require(value['schema'] == 'hol_stage2_metadata_catalog_v1' and type(value['artifacts']) is dict
            and 0 < len(value['artifacts']) <= MAX_FILES, 'metadata catalog schema/count')
    paths = set()
    for member, row in value['artifacts'].items():
        require(type(member) is str and re.fullmatch(r'artifacts/[A-Za-z0-9_.-]+', member), 'artifact member')
        json_fields(row, ('path', 'sha256', 'kind')); path_text(row['path']); sha256_text(row['sha256'])
        require(row['kind'] in ('cmi', 'cmo', 'cma', 'bytecode', 'elf') and row['path'] not in paths,
                'catalog kind/path collision')
        paths.add(row['path'])
    require(type(value['baseline_link_command']) is list and all(type(a) is str and '\0' not in a
            for a in value['baseline_link_command']), 'link command strings')
    return value


def _context(raw, catalog, source_path, interpreter_path, catalog_path):
    value = json_fields(json_document(raw), ('schema', 'reader_source_member', 'reader_source_path',
        'reader_source_sha256', 'reader_review', 'auxiliary_inputs', 'origins', 'cwd', 'stdlib', 'helper'))
    require(value['schema'] == 'hol_stage2_metadata_context_v2' and value['reader_source_path'] == source_path,
            'wrong fixed source context')
    require(type(value['reader_source_member']) is str and re.fullmatch(r'artifacts/[A-Za-z0-9_.-]+', value['reader_source_member']),
            'reader source logical member')
    sha256_text(value['reader_source_sha256']); path_text(value['cwd']); path_text(value['stdlib'])
    review = json_fields(value['reader_review'], ('path', 'sha256'))
    path_text(review['path']); sha256_text(review['sha256'])
    aux = value['auxiliary_inputs']
    require(type(aux) is dict and 0 < len(aux) <= MAX_FILES, 'complete auxiliary input map')
    context_path = str(PurePosixPath(source_path).with_name('metadata-context.json'))
    forbidden = {context_path, catalog_path}
    for path, row in aux.items():
        path_text(path); json_fields(row, ('sha256', 'kind')); sha256_text(row['sha256'])
        require(row['kind'] in ('elf', 'source', 'ml', 'cmi', 'cmo', 'cma', 'toolchain_file', 'evidence')
                and path not in forbidden, 'invalid/self-hashed auxiliary input')
    for path, pin in ((source_path, value['reader_source_sha256']), (review['path'], review['sha256'])):
        require(path in aux and aux[path]['sha256'] == pin, 'source/review absent from initial closure')
    require(interpreter_path in aux and aux[interpreter_path]['kind'] == 'elf', 'unbound Python interpreter')
    require(type(value['origins']) is dict and set(value['origins']) == set(catalog['artifacts'])
            and all(origin in ('accepted342', 'toolchain', 'fresh36', 'native', 'source', 'evidence')
                    for origin in value['origins'].values()), 'complete origin classification required')
    bypath = {row['path']: row for row in catalog['artifacts'].values()}
    require(interpreter_path in bypath and bypath[interpreter_path]['kind'] == 'elf',
            'metadata interpreter omitted from complete artifact catalog')
    for path in set(aux) & set(bypath):
        require(aux[path] == {'sha256': bypath[path]['sha256'], 'kind': bypath[path]['kind']},
                'catalog/auxiliary origin bytes disagree')
    helper = json_fields(value['helper'], ('runtime', 'toplevel', 'archive', 'source', 'include_directory', 'environment'))
    for key in ('runtime', 'toplevel', 'archive', 'source', 'include_directory'):
        path_text(helper[key])
    for key in ('runtime', 'toplevel', 'archive', 'source'):
        require(helper[key] in aux, 'helper input absent before compile1')
    require(aux[helper['runtime']]['kind'] == 'elf' and helper['runtime'] in bypath
            and aux[helper['archive']]['kind'] == 'cma' and helper['archive'] in bypath
            and aux[helper['source']]['sha256'] == HELPER_SHA,
            'helper runtime/archive/source lacks exact initial origin')
    require(PurePosixPath(helper['archive']).name == 'ocamlcommon.cma'
            and str(PurePosixPath(helper['archive']).parent) == helper['include_directory'],
            'helper compiler-libs archive/search directory differs')
    env = helper['environment']
    require(type(env) is dict and set(env) == {'PATH', 'OCAMLLIB', 'OCAMLPATH', 'CAML_LD_LIBRARY_PATH',
            'HOLLIGHT_DIR', 'HOME', 'TMPDIR', 'LANG', 'LC_ALL', 'TZ'}
            and all(type(v) is str and '\0' not in v for v in env.values()), 'closed helper environment')
    require(env['OCAMLLIB'] == value['stdlib'] and env['HOME'] == value['cwd'] + '/runtime-home'
            and env['TMPDIR'] == value['cwd'] + '/runtime-tmp' and env['LANG'] == env['LC_ALL'] == 'C'
            and env['TZ'] == 'UTC', 'helper deterministic environment')
    link = catalog['baseline_link_command']
    require(link[:2] == ['/usr/bin/env', '-i'], 'link environment wrapper differs')
    observed_env, index = {}, 2
    while index < len(link) and '=' in link[index]:
        key, val = link[index].split('=', 1)
        require(key not in observed_env, 'duplicate link environment key')
        observed_env[key] = val; index += 1
    require(observed_env == env, 'helper environment differs from exact link environment')
    return value


def _metadata_with_ops(argv, interpreter_path, ops, child):
    require(type(argv) is list and len(argv) == 3 and argv[1] == '--catalog'
            and all(type(a) is str for a in argv), 'exact six-argument isolated command required')
    source_path, catalog_path = str(path_text(argv[0])), str(path_text(argv[2]))
    interpreter_path = str(path_text(interpreter_path))
    context_path = str(PurePosixPath(source_path).with_name('metadata-context.json'))
    require(len({source_path, catalog_path, interpreter_path, context_path}) == 4, 'CLI/context path collision')
    capture = _Capture(ops)
    source_raw = _read_payload(capture, source_path, MAX_CATALOG_BYTES, True)
    catalog_raw = _read_payload(capture, catalog_path, MAX_CATALOG_BYTES, True)
    context_raw = _read_payload(capture, context_path, MAX_CATALOG_BYTES, True)
    catalog = _metadata_catalog(catalog_raw)
    context = _context(context_raw, catalog, source_path, interpreter_path, catalog_path)
    require(hashlib.sha256(source_raw).hexdigest() == context['reader_source_sha256'], 'reader source changed')
    review_raw = _read_payload(capture, context['reader_review']['path'], MAX_CATALOG_BYTES, True)
    require(hashlib.sha256(review_raw).hexdigest() == context['reader_review']['sha256'], 'reader review changed')
    validate_reader_review(review_raw, context, source_raw,
                           [interpreter_path, '-I', '-B', source_path, '--catalog', catalog_path])
    for path, row in sorted(context['auxiliary_inputs'].items()):
        capture.hash_file(path)
        require(capture.files[path] == row['sha256'], 'auxiliary initial input changed')
    helper = context['helper']
    command = [helper['runtime'], helper['toplevel'], '-noinit', '-noprompt', '-I',
               helper['include_directory'], helper['archive'], helper['source']]
    link_argv = catalog['baseline_link_command']
    link_dirs = list(dict.fromkeys([context['cwd'], *[link_argv[i + 1] for i, value in enumerate(link_argv[:-1])
                    if value == '-I'], context['stdlib']]))
    helper_dirs = list(dict.fromkeys([context['cwd'], context['stdlib'], helper['include_directory']]))
    roots = sorted(set(link_dirs + helper_dirs))
    require(0 < len(roots) <= MAX_ROOTS and '/' not in roots, 'bounded actual search directory scope')
    for root in roots:
        path_text(root); capture.inventory(root)
    initial_trees = {root: dict(capture.trees[root]) for root in roots}
    known = {row['path'] for row in catalog['artifacts'].values()} | set(context['auxiliary_inputs'])
    for root in roots:
        for relative, row in initial_trees[root].items():
            if '/' not in relative and relative.endswith(('.cmi', '.cmo', '.cma', '.ml')):
                require(str(PurePosixPath(root) / relative) in known, 'unbound admitted helper/link search input')
    cmi_raw, cmi_total = {}, 0
    for member, row in sorted(catalog['artifacts'].items()):
        if row['kind'] == 'cmi':
            raw = _read_payload(capture, row['path'], MAX_CMI_BYTES)
            require(hashlib.sha256(raw).hexdigest() == row['sha256'], 'CMI differs from actual catalog')
            cmi_total += len(raw)
            require(cmi_total <= MAX_CMI_TOTAL and len(cmi_raw) < MAX_CMI_COUNT,
                    'incremental complete CMI collection bound')
            cmi_raw[member] = raw
    chunks, expected = prepare_cmi_stream(cmi_raw)
    response = child(command, helper['environment'], context['cwd'], chunks)
    try:
        json_fields(response, ('stdout', 'stderr', 'returncode', 'input_complete'))
        require(type(response['returncode']) is int and response['returncode'] == 0
                and response['input_complete'] is True and response['stderr'] == b'',
                'incomplete or failed CMI child')
        decoded_cmis = join_cmi_stdout(response['stdout'], expected)
        del chunks, cmi_raw
        class Payloads:
            def __iter__(self): return iter(catalog['artifacts'])
            def __getitem__(self, member):
                row = catalog['artifacts'][member]
                return _read_payload(capture, row['path'], MAX_RETAIN_BYTES)
        link_context = {'cwd': context['cwd'], 'stdlib': context['stdlib'], 'search_members':
            {root: sorted(relative for relative in initial_trees[root] if '/' not in relative) for root in link_dirs}}
        document = metadata_document(catalog, Payloads(), context['origins'], link_context,
            review_raw, source_raw, context['reader_source_member'], decoded_cmis)
        # Rehash every complete input after the child and decoder, then re-enumerate
        # every actual admitted search tree and recheck all bound path identities.
        before_files = dict(capture.files)
        for path, pin in sorted(before_files.items()):
            capture.hash_file(path); require(capture.files[path] == pin, 'input changed after metadata extraction')
        for root, members in initial_trees.items():
            capture.inventory(root); require(capture.trees[root] == members, 'search membership changed during metadata job')
        capture.complete_paths()
        for path, row in list(capture.paths.items()):
            capture.bind(path); require(capture.paths[path] == row, 'final metadata path identity changed')
        result = canonical_json(document)
        require(len(result) <= MAX_HELPER_STDOUT, 'complete metadata stdout bound')
        return result
    except BaseException as exc:
        # The child has already returned: retain its exact bounded stdout and
        # actual status even when JSON/raw joins or a later artifact guard fail.
        out = response.get('stdout', b'') if type(response) is dict else b''
        err = response.get('stderr', b'') if type(response) is dict else b''
        code = response.get('returncode') if type(response) is dict else None
        if type(out) is not bytes or len(out) > MAX_HELPER_STDOUT:
            out = b'<invalid or oversized injected response>'
        if type(err) is not bytes or len(err) > MAX_HELPER_STDERR:
            err = b'<invalid or oversized injected response>'
        raise HelperFailure('CMI post-child validation failed: ' + type(exc).__name__ + ': ' + str(exc),
                            out, err, code) from exc


def activate():
    require(sys.flags.isolated == 1 and sys.flags.dont_write_bytecode == 1 and
            sys.flags.ignore_environment == 1 and sys.flags.no_user_site == 1,
            'isolated -I -B invocation required')
    try:
        raw = _metadata_with_ops(sys.argv, sys.executable, _OS(), _run_child)
    except HelperFailure as failure:
        # Failure-only exact bounded child bytes remain in ordinary command.log.
        sys.stderr.buffer.write(('CMI_HELPER_FAILURE returncode=' + str(failure.returncode) + '\nSTDOUT\n').encode())
        sys.stderr.buffer.write(failure.stdout)
        sys.stderr.buffer.write(b'\nSTDERR\n'); sys.stderr.buffer.write(failure.stderr)
        sys.stderr.buffer.flush()
        raise
    count = sys.stdout.buffer.write(raw)
    require(type(count) is int and count == len(raw), 'short complete metadata stdout write')
    sys.stdout.buffer.flush()


if __name__ == '__main__':
    activate()

