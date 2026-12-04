"""Pure selected Lean/Lake header, Name/hash and ordered-trace semantics V2.

No filesystem, process, capability, artifact-registry or provenance operation.
The admitted source identifier grammar is the pinned projects' ASCII subset.
"""
from dataclasses import dataclass
from functools import cmp_to_key
import json
import math
import re


class SemanticError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise SemanticError(message)


MASK = (1 << 64) - 1
M = 0xC6A4A7935BD1E995
NIL = 1723


def mix64(h, k):
    require(type(h) is int and type(k) is int and 0 <= h <= MASK and 0 <= k <= MASK,
            "UInt64 mix operands required")
    k = k * M & MASK
    k ^= k >> 47
    k ^= M
    return (h ^ k) * M & MASK


def runtime_bytes_hash(data):
    require(type(data) is bytes, "owned byte buffer required")
    h = (11 ^ (len(data) * M)) & MASK
    limit = len(data) // 8 * 8
    for i in range(0, limit, 8):
        k = int.from_bytes(data[i:i + 8], "little") * M & MASK
        k ^= k >> 47
        k = k * M & MASK
        h = ((h ^ k) * M) & MASK
    if limit != len(data):
        h = ((h ^ int.from_bytes(data[limit:], "little")) * M) & MASK
    h ^= h >> 47
    h = h * M & MASK
    return h ^ (h >> 47)


def string_bytes(value):
    require(type(value) is str, "primitive string required")
    return value.encode("utf-8", errors="strict")


def pure_string(value):
    return mix64(NIL, runtime_bytes_hash(string_bytes(value)))


def file_hash(data, text=False):
    require(type(data) is bytes and type(text) is bool, "file hash shape")
    if text:
        data = data.decode("utf-8", errors="strict").replace("\r\n", "\n").encode("utf-8")
    return mix64(NIL, runtime_bytes_hash(data))


def pure_bool(value):
    require(type(value) is bool, "primitive bool required")
    return mix64(NIL, 11 if value else 13)


def raw_name_hash(parts):
    require(type(parts) is tuple, "Name component tuple required")
    h = NIL
    for part in parts:
        if type(part) is str:
            h = mix64(h, runtime_bytes_hash(string_bytes(part)))
        else:
            require(type(part) is int and part >= 0, "Name string or Nat component required")
            h = mix64(h, part if part <= MASK else 17)
    return h


def pure_name(parts):
    return mix64(NIL, raw_name_hash(parts))


def pure_option_string(value):
    if value is None:
        return mix64(NIL, 11)
    return mix64(NIL, mix64(runtime_bytes_hash(string_bytes(value)), 13))


def pure_string_array(values):
    require(type(values) is tuple, "owned String array tuple required")
    h = NIL
    for value in values:
        h = mix64(h, pure_string(value))
    return h


def name_quick_cmp(a, b):
    ah, bh = raw_name_hash(a), raw_name_hash(b)
    if ah != bh:
        return -1 if ah < bh else 1
    # quickCmpAux compares the last component first; numeral < string.
    while a and b:
        x, y = a[-1], b[-1]
        if type(x) is not type(y):
            return -1 if type(x) is int else 1
        if x != y:
            return -1 if x < y else 1
        a, b = a[:-1], b[:-1]
    return (len(a) > len(b)) - (len(a) < len(b))


IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")


def module_name(value):
    require(type(value) is str and IDENT.fullmatch(value), "selected ASCII module Name required")
    return tuple(value.split("."))


def render_name(parts):
    require(type(parts) is tuple and parts, "nonempty selected Name required")
    output = []
    for part in parts:
        require(type(part) is str and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'-]*", part),
                "unselected Name rendering")
        output.append(part if "-" not in part else "«" + part + "»")
    return ".".join(output)


@dataclass(frozen=True)
class Import:
    name: tuple
    exported: bool
    meta: bool
    all: bool


@dataclass(frozen=True)
class Header:
    is_module: bool
    prelude: bool
    imports: tuple


def parse_header(raw):
    require(type(raw) is bytes, "source bytes required")
    s = raw.decode("utf-8", errors="strict")
    require(not s.startswith("\ufeff"), "BOM outside selected header grammar")

    def whitespace(pos):
        while pos < len(s):
            require(s[pos] != "\t", "Lean header whitespace rejects tabs")
            if s[pos] in " \r\n":
                pos += 1
            elif s.startswith("--", pos):
                end = s.find("\n", pos)
                pos = len(s) if end < 0 else end + 1
            elif s.startswith("/-", pos) and not s.startswith(("/-!", "/--"), pos):
                # Fast whitespace skips the first ordinary comment body char
                # before finishCommentBlock. If that char is '/', generic
                # nesting differs; this unselected opener fails closed.
                require(not s.startswith("/-/", pos), "unselected ordinary comment opener")
                depth, pos = 1, pos + 2
                while depth:
                    require(pos < len(s), "unterminated header comment")
                    if s.startswith("/-", pos): depth, pos = depth + 1, pos + 2
                    elif s.startswith("-/", pos): depth, pos = depth - 1, pos + 2
                    else: pos += 1
            else:
                require(not s[pos].isspace(), "unselected Unicode header whitespace")
                break
        return pos

    def word(pos, value):
        if not s.startswith(value, pos):
            return None
        end = pos + len(value)
        # Fast Lean keywords are prefix parsers. Reject the ambiguous subset
        # instead of assigning token-boundary behavior different from Lean.
        require(end == len(s) or not (s[end].isalnum() or s[end] in "_'"),
                "ambiguous keyword prefix outside selected grammar")
        return whitespace(end)

    pos = whitespace(0)
    nextpos = word(pos, "module"); is_module = nextpos is not None
    if is_module: pos = nextpos
    nextpos = word(pos, "prelude"); prelude = nextpos is not None
    if prelude: pos = nextpos
    imports = [] if prelude else [Import(("Init",), True, False, False), Import(("Init",), True, True, False)]
    while True:
        start = pos
        pub = word(pos, "public"); pos = pos if pub is None else pub
        meta = word(pos, "meta"); pos = pos if meta is None else meta
        imp = word(pos, "import")
        if imp is None:
            # Lean's atomic public/meta/import prefix backtracks as a unit.
            pos = start
            break
        pos = imp
        all_ = word(pos, "all"); pos = pos if all_ is None else all_
        match = IDENT.match(s, pos)
        require(match is not None, "unsupported imported module Name")
        end = match.end()
        require(end == len(s) or s[end].isspace() or s.startswith(("--", "/-"), end),
                "unselected trailing import syntax")
        require(is_module or (pub is None and meta is None and all_ is None),
                "import modifiers require module header")
        imports.append(Import(module_name(match.group()), pub is not None or not is_module,
                              meta is not None, all_ is not None))
        pos = whitespace(end)
    return Header(is_module, prelude, tuple(imports))


@dataclass(frozen=True)
class Trace:
    caption: str
    hash: int
    inputs: tuple = ()

    def mix(self, other):
        require(type(other) is Trace, "internally derived Trace required")
        return Trace(self.caption, mix64(self.hash, other.hash), self.inputs + (other,))

    def clear(self):
        return Trace(self.caption, self.hash)

    def rename(self, caption):
        return Trace(caption, self.hash, self.inputs)

    def serialized_inputs(self):
        return [[t.caption, t.serialized_inputs() if t.inputs else f"{t.hash:016x}"] for t in self.inputs]


def nil(caption="<nil>"):
    return Trace(caption, NIL)


def group(caption, traces):
    value = nil(caption)
    for trace in traces:
        value = value.mix(trace)
    return value


def options_trace(options):
    require(type(options) is dict, "owned options mapping required")
    names = {module_name(n): v for n, v in options.items()}
    result = nil("options")
    for name in sorted(names, key=cmp_to_key(name_quick_cmp)):
        value = names[name]
        if type(value) is bool: formatted = "true" if value else "false"
        elif type(value) is int:
            require(value >= 0, "Nat option required"); formatted = str(value)
        else:
            require(type(value) is str, "Bool/Nat/String option required")
            string_bytes(value); formatted = '"' + value + '"'
        caption = "-D" + render_name(name) + "=" + formatted
        result = result.mix(Trace(caption, pure_string(caption)))
    return result


def strict_json(raw):
    require(type(raw) is bytes, "JSON byte buffer required")
    def pairs(items):
        out = {}
        for k, v in items:
            require(k not in out, "duplicate JSON key"); out[k] = v
        return out
    def bad(value):
        raise SemanticError("nonfinite JSON number: " + value)
    def number(value):
        n = float(value); require(math.isfinite(n), "nonfinite JSON number"); return n
    return json.loads(raw.decode("utf-8", errors="strict"), object_pairs_hook=pairs,
                      parse_constant=bad, parse_float=number)


def same_json(a, b):
    if type(a) is not type(b): return False
    if type(a) is dict:
        return a.keys() == b.keys() and all(same_json(a[k], b[k]) for k in a)
    if type(a) is list:
        return len(a) == len(b) and all(same_json(x, y) for x, y in zip(a, b))
    return a == b
