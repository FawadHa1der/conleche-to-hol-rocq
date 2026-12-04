"""Finite guarded file observations for the remaining100 evidence contract.

No process/producer imports. Regular files are opened nonblocking after lstat,
with no-follow on the resolved leaf, then fstat checked before reading bytes.
Root/file aliases are bound by lexical and canonical ancestor identity. Nested
directory aliases and special files are refused. This is not atomic against a
concurrent writer that changes and restores a file between observations.
"""
import hashlib
import json
import math
import os
from pathlib import Path
import stat



def strict_json_loads(data):
    """Reject ambiguous objects and every nonfinite number at every depth."""
    def unique_object(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError('duplicate JSON object key: ' + key)
            result[key] = value
        return result
    def no_constant(token):
        raise ValueError('nonfinite JSON constant: ' + token)
    def finite_float(token):
        value = float(token)
        if not math.isfinite(value):
            raise ValueError('nonfinite JSON numeric value: ' + token)
        return value
    return json.loads(data, object_pairs_hook=unique_object,
                      parse_constant=no_constant, parse_float=finite_float)


def same_json(left, right):
    """JSON structural equality without bool/int/float coercion."""
    if type(left) is not type(right):
        return False
    if isinstance(left, dict):
        return left.keys() == right.keys() and all(same_json(left[k], right[k]) for k in left)
    if isinstance(left, list):
        return len(left) == len(right) and all(same_json(a, b) for a, b in zip(left, right))
    return left == right


def absolute(path):
    p = Path(path)
    if '..' in p.parts:
        raise ValueError('parent traversal is not an evidence identity')
    return Path(os.path.abspath(p))


def identity(path):
    s = path.lstat()
    kind = stat.S_IFMT(s.st_mode)
    if kind not in (stat.S_IFREG, stat.S_IFDIR, stat.S_IFLNK):
        raise ValueError('special evidence path refused before byte access: ' + str(path))
    return (s.st_dev, s.st_ino, kind, os.readlink(path) if stat.S_ISLNK(s.st_mode) else None,
            (s.st_size, s.st_mtime_ns, s.st_ctime_ns) if not stat.S_ISDIR(s.st_mode) else None)


class Snapshot:
    def __init__(self):
        self.files, self.paths, self.trees = {}, {}, {}
        self.closed = False

    def bind(self, path):
        if self.closed:
            raise ValueError('read after terminal observations')
        p = absolute(path)
        resolved = p.resolve(strict=True)
        for q in dict.fromkeys((p, *p.parents, resolved, *resolved.parents)):
            now = (identity(q), str(q.resolve(strict=True)))
            name = str(q)
            if name in self.paths and self.paths[name] != now:
                raise ValueError('evidence path identity changed: ' + name)
            self.paths[name] = now
        return p, resolved

    def open_regular(self, path):
        p, resolved = self.bind(path)
        before = resolved.lstat()
        if not stat.S_ISREG(before.st_mode):
            raise ValueError('nonregular evidence refused before open: ' + str(p))
        fd = os.open(resolved, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
        try:
            actual = os.fstat(fd)
            if (not stat.S_ISREG(actual.st_mode) or
                (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns) !=
                (actual.st_dev, actual.st_ino, actual.st_size, actual.st_mtime_ns, actual.st_ctime_ns)):
                raise ValueError('file identity changed before byte access')
            return os.fdopen(fd, 'rb')
        except BaseException:
            os.close(fd)
            raise

    def read(self, path, expected=None, retain=True):
        p = absolute(path)
        with self.open_regular(p) as stream:
            h = hashlib.sha256()
            chunks = []
            while True:
                block = stream.read(1024 * 1024)
                if not block:
                    break
                h.update(block)
                if retain:
                    chunks.append(block)
        self.bind(p)
        digest = h.hexdigest()
        if expected is not None and digest != expected:
            raise ValueError('pinned file digest mismatch: ' + str(p))
        if str(p) in self.files and digest != self.files[str(p)]:
            raise ValueError('observed file bytes changed: ' + str(p))
        self.files[str(p)] = digest
        return b''.join(chunks) if retain else digest

    def file(self, path, expected=None):
        name = str(absolute(path))
        if name in self.files:
            self.bind(path)
            if expected is not None and self.files[name] != expected:
                raise ValueError('cached evidence digest conflict: ' + name)
            return self.files[name]
        return self.read(path, expected, retain=False)

    def json(self, path, expected=None):
        return strict_json_loads(self.read(path, expected))

    def lines(self, path):
        """Guarded streaming read; digest/identity committed on normal exhaustion."""
        p = absolute(path)
        h = hashlib.sha256()
        with self.open_regular(p) as stream:
            for line in stream:
                h.update(line)
                yield line.decode('utf-8')
        self.bind(p)
        digest = h.hexdigest()
        if str(p) in self.files and self.files[str(p)] != digest:
            raise ValueError('stream evidence changed: ' + str(p))
        self.files[str(p)] = digest

    def inventory(self, root):
        root, canonical = self.bind(root)
        if not stat.S_ISDIR(canonical.lstat().st_mode):
            raise ValueError('inventory root is not a directory')
        rows = {}
        pending = [root]
        while pending:
            directory = pending.pop()
            self.bind(directory)
            with os.scandir(directory) as entries:
                names = sorted(entry.name for entry in entries)
            for name in names:
                path = directory / name
                p, target = self.bind(path)
                kind = stat.S_IFMT(p.lstat().st_mode)
                target_kind = stat.S_IFMT(target.lstat().st_mode)
                if kind == stat.S_IFLNK and target_kind == stat.S_IFDIR:
                    raise ValueError('nested directory alias refused: ' + str(p))
                if target_kind not in (stat.S_IFREG, stat.S_IFDIR):
                    raise ValueError('special inventory member refused')
                rows[str(path.relative_to(root))] = (kind, str(target))
                if kind == stat.S_IFDIR:
                    pending.append(path)
        return rows

    def tree(self, root):
        root = absolute(root)
        rows = self.inventory(root)
        if str(root) in self.trees and self.trees[str(root)] != rows:
            raise ValueError('directory inventory changed: ' + str(root))
        self.trees[str(root)] = rows
        for relative, (kind, _) in rows.items():
            if kind != stat.S_IFDIR:
                self.file(root / relative)
        return rows

    def finish(self):
        """Last shared observation, after every validation/callback/read."""
        for path, digest in list(self.files.items()):
            self.read(path, digest, retain=False)
        for path, before in list(self.paths.items()):
            now = (identity(Path(path)), str(Path(path).resolve(strict=True)))
            if now != before:
                raise ValueError('terminal alias or file identity changed: ' + path)
        # Membership/type traversal is the terminal guard, after identity
        # callbacks. In particular, a new ordinary file does not change the
        # retained regular-file identities and must still be detected here.
        for root, rows in list(self.trees.items()):
            if self.inventory(root) != rows:
                raise ValueError('terminal directory membership changed: ' + root)
        self.closed = True
        def digest(value):
            return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
        return {'files_sha256': digest(self.files), 'paths_sha256': digest(self.paths),
                'trees_sha256': digest(self.trees), 'file_count': len(self.files),
                'path_count': len(self.paths), 'tree_count': len(self.trees),
                'scope': 'Finite before/after content, identity and inventory observations; not atomic against concurrent write-and-restore.'}
