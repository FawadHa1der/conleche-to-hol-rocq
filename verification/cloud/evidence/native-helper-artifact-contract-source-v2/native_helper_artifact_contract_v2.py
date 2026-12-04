"""Pure Lake artifact/transition model; no filesystem, process, or audit entry point.

Inputs are explicit in-memory source/metadata observations. A successful result
is NOT authentication of those observations, prerequisite audits, or a build.
The future independently reviewed runtime layer must supply pinned, authenticated
inputs. No capability defaults or permissive unknown-artifact rules exist here.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import math
import re
import tomllib


class ContractError(ValueError):
    pass


def require(ok, message):
    if not ok:
        raise ContractError(message)


def sha256(data):
    require(type(data) is bytes, "bytes required")
    return hashlib.sha256(data).hexdigest()


def exact_bool(value, label):
    require(type(value) is bool, label + ": primitive boolean required")
    return value


def relpath(path):
    require(type(path) is str and path and not path.startswith("/"), "relative path required")
    require("\\" not in path and all(ord(c) >= 32 and ord(c) != 127 for c in path), "unsafe path")
    require(all(p not in {"", ".", ".."} for p in path.split("/")), "noncanonical path")
    return path


def parents(path):
    parts = relpath(path).split("/")
    return {"/".join(parts[:i]) for i in range(1, len(parts))}


def string_mangle(value):
    require(type(value) is str, "string component required")
    out = []
    for c in value:
        n = ord(c)
        require(not 0xD800 <= n <= 0xDFFF, "Unicode scalar required")
        if "A" <= c <= "Z" or "a" <= c <= "z" or "0" <= c <= "9":
            out.append(c)
        elif c == "_":
            out.append("__")
        elif n < 0x100:
            out.append(f"_x{n:02x}")
        elif n < 0x10000:
            out.append(f"_u{n:04x}")
        else:
            out.append(f"_U{n:08x}")
    return "".join(out)


def disambiguate(value):
    value = value.lstrip("_")
    if not value or "0" <= value[0] <= "9":
        return True
    sizes = {"x": 2, "u": 4, "U": 8}
    count = sizes.get(value[0])
    return count is not None and len(value) >= count + 1 and all(c in "0123456789abcdef" for c in value[1:count + 1])


def name_parts(name):
    require(type(name) in {tuple, list} and name, "nonempty string-component Name required")
    for part in name:
        require(type(part) is str and part and "/" not in part and "\\" not in part and part not in {".", ".."}, "unsupported module Name component")
        require(all(ord(c) >= 32 and ord(c) != 127 for c in part), "unsafe module component")
    return tuple(name)


def module_stem(name, package_id):
    parts = name_parts(name)
    require(type(package_id) is str and package_id, "explicit nonbootstrap package id required")
    result = ""
    previous = None
    for part in parts:
        escaped = string_mangle(part)
        if previous is None:
            result = ("00" if disambiguate(escaped) else "") + escaped
        else:
            result += ("_00" if previous.endswith("_") or disambiguate(escaped) else "_") + escaped
        previous = part
    return string_mangle(package_id) + "_" + result


def module_path(name):
    return relpath("/".join(name_parts(name)))


IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")


def dotted(value):
    require(type(value) is str and IDENT.fullmatch(value), "unsupported source module identifier")
    return tuple(value.split("."))


def header(source):
    """Pinned header grammar's ordinary ASCII identifiers; reject unsupported imports.

    Ordinary nested comments and line comments are whitespace. Documentation
    comments are commands, not whitespace. The body is deliberately not parsed.
    """
    require(type(source) is bytes, "source bytes required")
    text = source.decode("utf-8", errors="strict")
    require(not text.startswith("\ufeff"), "unsupported BOM")
    pos = 0

    def space(i):
        while i < len(text):
            if text[i].isspace():
                i += 1
            elif text.startswith("--", i):
                end = text.find("\n", i)
                i = len(text) if end < 0 else end + 1
            elif text.startswith("/-", i) and not text.startswith(("/-!", "/--"), i):
                depth = 1
                i += 2
                while depth:
                    require(i < len(text), "unterminated header comment")
                    if text.startswith("/-", i):
                        depth += 1
                        i += 2
                    elif text.startswith("-/", i):
                        depth -= 1
                        i += 2
                    else:
                        i += 1
            else:
                return i
        return i

    def word(i, value):
        i = space(i)
        end = i + len(value)
        if text.startswith(value, i) and (end == len(text) or not (text[end].isalnum() or text[end] in "_'")):
            return space(end)
        return None

    pos = space(pos)
    new = word(pos, "module")
    is_module = new is not None
    if is_module:
        pos = new
    new = word(pos, "prelude")
    prelude = new is not None
    if prelude:
        pos = new
    imports = []
    while True:
        start = pos
        pub = word(pos, "public")
        cursor = pub if pub is not None else pos
        meta = word(cursor, "meta")
        cursor = meta if meta is not None else cursor
        imp = word(cursor, "import")
        if imp is None:
            pos = start
            break
        all_ = word(imp, "all")
        cursor = all_ if all_ is not None else imp
        match = IDENT.match(text, cursor)
        require(match is not None, "unsupported imported module Name")
        end = match.end()
        require(end == len(text) or text[end].isspace() or text.startswith(("--", "/-"), end), "unsupported trailing import syntax")
        require(is_module or (pub is None and meta is None and all_ is None), "module header required for import modifier")
        require(pub is None or all_ is None, "public import all is invalid")
        imports.append(dotted(match.group()))
        pos = space(end)
    if not prelude:
        imports.insert(0, ("Init",))
    return {"module": is_module, "imports": tuple(imports), "header_end": pos}


def glob_matches(glob, name):
    name = name_parts(name)
    require(type(glob) is str, "glob string required")
    suffix = glob[-2:] if glob.endswith((".*", ".+")) else ""
    root = dotted(glob[:-2] if suffix else glob)
    return name == root if not suffix else name[:len(root)] == root and (suffix == ".*" or len(name) > len(root))


@dataclass(frozen=True)
class Library:
    package: str
    name: tuple
    srcdir: str
    roots: tuple
    globs: tuple
    precompile: bool
    precompile_imports: bool
    shared_imports: bool
    libname: str

    def owns(self, module):
        return any(glob_matches(g, module) for g in self.globs) or any(module[:len(r)] == r and any(glob_matches(g, r) for g in self.globs) for r in self.roots)


@dataclass(frozen=True)
class Module:
    package: str
    name: tuple
    library: tuple
    source: str
    digest: str
    is_module: bool
    imports: tuple


@dataclass(frozen=True)
class Artifact:
    owner: tuple
    kind: str
    ext: str | None
    required: bool = True
    target: str | None = None


class Catalog:
    """A pure source model. Its caller must separately authenticate pinned inputs."""

    def __init__(self, version, package_inputs, external_modules):
        require(version in {"4.35.0", "4.37.0-nightly-2026-10-20"}, "unselected Lake version")
        self.version = version
        self.packages = {}
        self.libraries = {}
        self.modules = {}
        self.executables = {}
        self.external = {name_parts(x) for x in external_modules}
        for key, row in package_inputs.items():
            require(type(key) is str and key, "package key")
            require(set(row) == {"root", "config", "inventory", "sources"}, "package input shape")
            root = relpath(row["root"])
            config = tomllib.loads(row["config"].decode("utf-8"))
            allowed_package = {"name", "version", "defaultTargets", "testDriver", "leanOptions", "require", "input_file", "lean_lib", "lean_exe", "requiresModuleSystem", "precompileModules", "precompileImports"}
            require(set(config) <= allowed_package, "unselected package configuration field")
            options = config.get("leanOptions", {})
            require(type(options) is dict and set(options) <= {"autoImplicit", "relaxedAutoImplicit"}, "unselected package Lean options")
            for value in options.values():
                exact_bool(value, "selected Lean option")
            inv = row["inventory"]
            require(type(inv) is dict and all(type(v) is str and re.fullmatch(r"[0-9a-f]{64}", v) for v in inv.values()), "source inventory shape")
            for path in inv:
                relpath(path)
            require(inv.get("lakefile.toml") == sha256(row["config"]), "config bytes not source-pinned")
            sources = row["sources"]
            require(set(sources) == {p for p in inv if p.endswith(".lean")}, "incomplete Lean source membership")
            for path, data in sources.items():
                relpath(path)
                require(sha256(data) == inv[path], "source digest mismatch")
            require(type(config.get("name")) is str and config["name"], "package name")
            # The selected packages have no custom build dirs/backend/link targets.
            for option in ("srcDir", "buildDir", "leanLibDir", "nativeLibDir", "irDir", "binDir", "backend", "bootstrap", "libName", "moreLinkObjs", "moreLinkLibs", "dynlibs", "plugins", "extern_lib", "extraDepTargets", "needs", "defaultFacets"):
                require(option not in config, "unsupported package option: " + option)
            require("compiler.postponeCompile" not in config.get("leanOptions", {}), "postponed compilation needs a separately reviewed branch")
            self.packages[key] = {"root": root, "id": config["name"], "config": config, "inventory": dict(inv), "sources": dict(sources), "libraries": []}
            package_pre = exact_bool(config.get("precompileModules", False), "package precompileModules")
            package_imps = exact_bool(config.get("precompileImports", False), "package precompileImports")
            for item in config.get("lean_lib", []):
                allowed_library = {"name", "srcDir", "roots", "globs", "allowNonModules", "needs", "leanOptions", "precompileModules", "precompileImports", "precompileLibrary", "libName", "requiresModuleSystem", "allowImportAll"}
                require(type(item) is dict and set(item) <= allowed_library, "unselected library configuration field")
                options = item.get("leanOptions", {})
                require(type(options) is dict and set(options) <= {"autoImplicit", "relaxedAutoImplicit"}, "unselected library Lean options")
                for value in options.values():
                    exact_bool(value, "selected library Lean option")
                name = dotted(item["name"])
                for option in ("backend", "defaultFacets", "nativeFacets", "moreLinkObjs", "moreLinkLibs", "dynlibs", "plugins", "extraDepTargets"):
                    require(option not in item, "unsupported library option: " + option)
                require("compiler.postponeCompile" not in item.get("leanOptions", {}), "postponed library unsupported")
                needs = item.get("needs", [])
                require(needs in ([], ["checker_s"]), "unsupported input target")
                if needs:
                    require(config.get("input_file") == [{"name": "checker_s", "path": "checker.s", "text": True}] and "checker.s" in inv, "unbound checker assembly input")
                raw_roots = item.get("roots", [item["name"]])
                require(type(raw_roots) is list, "library root array required")
                roots = tuple(dotted(x) for x in raw_roots)
                raw_globs = item.get("globs", [".".join(x) for x in roots])
                require(type(raw_globs) is list, "library glob array required")
                globs = tuple(raw_globs)
                for g in globs:
                    glob_matches(g, ("Sentinel",))
                srcdir = item.get("srcDir", "")
                if srcdir == ".":
                    srcdir = ""
                if srcdir:
                    relpath(srcdir)
                lib_pre = exact_bool(item.get("precompileModules", False), "library precompileModules")
                lib_imps = exact_bool(item.get("precompileImports", False), "library precompileImports")
                lib_shared = exact_bool(item.get("precompileLibrary", False), "precompileLibrary")
                pre = package_pre or lib_pre
                pimps = pre or package_imps or lib_imps
                shared = pre or lib_shared
                lib = Library(key, name, srcdir, roots, globs, pre, pimps, shared, item.get("libName", ""))
                require((key, name) not in self.libraries, "duplicate library")
                self.libraries[key, name] = lib
                self.packages[key]["libraries"].append(lib)
            # Reverse library selection matches Package.findModule?.
            for lib in reversed(self.packages[key]["libraries"]):
                prefix = lib.srcdir + "/" if lib.srcdir else ""
                for path, data in sources.items():
                    if not path.startswith(prefix):
                        continue
                    stem = path[len(prefix):-5]
                    parts = tuple(stem.split("/"))
                    if not lib.owns(parts) or (key, parts) in self.modules:
                        continue
                    require(all(IDENT.fullmatch(x) and "." not in x for x in parts), "unsupported owned source module name")
                    h = header(data)
                    self.modules[key, parts] = Module(key, parts, lib.name, path, inv[path], h["module"], h["imports"])
            for exe in config.get("lean_exe", []):
                name = exe["name"]
                require(type(name) is str and "/" not in name and "\\" not in name and name not in {"", ".", ".."}, "executable name")
                # Keep all declarations, but reject unsupported selected ones below.
                self.executables[key, name] = dict(exe)
        require(len({p["root"] for p in self.packages.values()}) == len(self.packages), "duplicate package root")
        require(len({lib.name for lib in self.libraries.values()}) == len(self.libraries), "ambiguous library names across packages")
        for package in self.packages.values():
            for other in self.packages.values():
                if package["root"].startswith(other["root"] + "/"):
                    require(package["root"] == other["root"] + "/.lake/packages/" + package["id"], "unexpected nested package root")
        for mod in self.modules.values():
            require(mod.name not in self.external, "local/tool module collision")

    def resolve(self, name):
        found = [key for key in self.modules if key[1] == name]
        require(len(found) <= 1, "ambiguous cross-package module")
        if found:
            return found[0]
        require(name in self.external, "unresolved import " + ".".join(name))
        return None

    def transitive(self, key):
        seen, visiting = set(), set()

        def visit(k):
            require(k not in visiting, "cyclic imports")
            if k in seen:
                return
            visiting.add(k)
            for name in self.modules[k].imports:
                imp = self.resolve(name)
                if imp is not None:
                    visit(imp)
                    seen.add(imp)
            visiting.remove(k)

        visit(key)
        return seen

    def library_roots(self, key):
        lib = self.libraries[key]
        prefix = lib.srcdir + "/" if lib.srcdir else ""
        found = set()
        for path in self.packages[lib.package]["sources"]:
            if not path.startswith(prefix):
                continue
            name = tuple(path[len(prefix):-5].split("/"))
            if any(glob_matches(g, name) for g in lib.globs):
                module_key = (lib.package, name)
                require(module_key in self.modules and self.modules[module_key].library == lib.name, "selected glob has conflicting module context")
                found.add(module_key)
        for glob in lib.globs:
            if not glob.endswith((".*", ".+")):
                require((lib.package, dotted(glob)) in found, "selected root source missing")
        return found

    def local_library_modules(self, key):
        # Lake only recurses across an immediately same-library import edge.
        # Filtering a global transitive closure afterwards would cross a foreign
        # library and could incorrectly add a native object on return to this one.
        selected = set()
        pending = list(self.library_roots(key))
        while pending:
            module = pending.pop()
            if module in selected:
                continue
            selected.add(module)
            for name in self.modules[module].imports:
                imp = self.resolve(name)
                if imp is not None and self.modules[imp].library == key[1]:
                    require(imp[0] == key[0], "same library name in different package")
                    pending.append(imp)
        return selected


def artifact_registry(catalog, targets, llvm_capability):
    """Derive a finite Linux/C-facet registry. None is never a false capability.

    targets: sequence (package, kind='module'|'library'|'executable', name).
    Capability values are observations to be authenticated externally; no actual
    capability observation is produced by this pure function.
    """
    require(type(llvm_capability) is dict and set(llvm_capability) == set(catalog.packages), "complete explicit capability map required")
    for value in llvm_capability.values():
        exact_bool(value, "hasLLVMBackend")
    pending, jobs, reasons = [], set(), {}

    def add(job, reason):
        if job not in jobs:
            jobs.add(job)
            pending.append(job)
        reasons.setdefault(job, set()).add(reason)

    def import_libs(key, imports, pre_modules, pre_imports, reason):
        lib = catalog.libraries[key[0], catalog.modules[key].library]
        for imp in sorted(imports):
            other = catalog.libraries[imp[0], catalog.modules[imp].library]
            if other.name == lib.name:
                if pre_modules:
                    add(("module", imp, "plugin"), reason)
            elif pre_imports or other.shared_imports:
                add(("library", (other.package, other.name), "shared"), reason)

    require(type(targets) in {list, tuple} and targets, "nonempty targets required")
    for package, kind, name in targets:
        require(package in catalog.packages, "target package")
        if kind == "module":
            key = (package, dotted(name))
            require(key in catalog.modules, "missing module target")
            add((kind, key, "ir"), "explicit target")
        elif kind == "library":
            key = (package, dotted(name))
            require(key in catalog.libraries, "missing library target")
            add((kind, key, "ir"), "explicit target")
        elif kind == "executable":
            require((package, name) in catalog.executables, "missing executable")
            add((kind, (package, name), "exe"), "explicit target")
        else:
            raise ContractError("unsupported target kind")
    while pending:
        kind, key, facet = pending.pop()
        reason = repr((kind, key, facet))
        if kind == "module":
            mod = catalog.modules[key]
            lib = catalog.libraries[mod.package, mod.library]
            if facet == "ir":
                direct = {catalog.resolve(n) for n in mod.imports} - {None}
                for imp in direct:
                    add(("module", imp, "ir"), reason)
                trans = catalog.transitive(key)
                pre = trans if lib.precompile_imports else {i for i in trans if catalog.libraries[i[0], catalog.modules[i].library].shared_imports}
                import_libs(key, pre, lib.precompile, lib.precompile_imports, reason)
            elif facet == "object":
                add(("module", key, "ir"), reason)
            elif facet == "plugin":
                add(("module", key, "object"), reason)
                direct = {catalog.resolve(n) for n in mod.imports} - {None}
                import_libs(key, direct, True, True, reason)
            else:
                raise ContractError("unrecognized module facet")
        elif kind == "library":
            local = catalog.local_library_modules(key)
            require(local, "empty selected library")
            for m in local:
                add(("module", m, "object" if facet == "shared" else "ir"), reason)
            if facet == "shared":
                for m in local:
                    for imp in catalog.transitive(m):
                        owner = (imp[0], catalog.modules[imp].library)
                        if owner != key:
                            add(("library", owner, "shared"), reason)
            else:
                require(facet == "ir", "unselected library facet")
        else:
            exe = catalog.executables[key]
            allowed = {"name", "root", "supportInterpreter"}
            require(set(exe) <= allowed, "selected executable has unsupported options")
            exact_bool(exe.get("supportInterpreter", False), "supportInterpreter")
            root = (key[0], dotted(exe.get("root", exe["name"])))
            require(root in catalog.modules, "executable root lacks matching source library")
            owner = catalog.libraries[root[0], catalog.modules[root].library]
            # The selected anonymous exe-root and named-library contexts agree
            # on this registry's source path and native/precompile facets. This
            # does NOT assert equality of every Lean option: e.g. ConAgua's
            # allowNonModules differs. Setup/options/depHash audit is external.
            require(owner.srcdir == "" and not owner.precompile and not owner.precompile_imports and not owner.shared_imports, "unsupported executable root context")
            for m in catalog.transitive(root) | {root}:
                add(("module", m, "object"), reason)

    registry = {}

    def put(path, owner, kind, ext=None, required=True, target=None):
        relpath(path)
        spec = Artifact(owner, kind, ext, required, target)
        require(path not in registry or registry[path] == spec, "artifact ownership collision")
        registry[path] = spec

    def compiled(path, owner, ext, native=False, executable=False):
        put(path, owner, "executable" if executable else "artifact", ext)
        put(path + ".hash", owner, "hash", target=path)
        if native:
            put(path + ".trace", owner, "native_trace", target=path)

    for kind, key, facet in sorted(jobs):
        package = catalog.packages[key[0]]
        base = package["root"] + "/.lake/build/"
        owner = (kind, key, facet)
        if kind == "module":
            mod = catalog.modules[key]
            leaf = module_path(mod.name)
            if facet == "ir":
                extensions = ["olean", "ilean"] + (["olean.server", "olean.private", "ir.sig", "ir"] if mod.is_module else [])
                for ext in extensions:
                    compiled(base + "lib/lean/" + leaf + "." + ext, owner, ext)
                compiled(base + "ir/" + leaf + ".c", owner, "c")
                if llvm_capability[key[0]]:
                    compiled(base + "ir/" + leaf + ".bc", owner, "bc")
                put(base + "ir/" + leaf + ".setup.json", owner, "setup")
                put(base + "lib/lean/" + leaf + ".trace", owner, "module_trace")
            elif facet == "object":
                # Both selected nativeFacets default to o/oExport; Linux o is
                # coExport. C/default backend does not select bc.o.
                compiled(base + "ir/" + leaf + ".c.o.export", owner, "o", native=True)
            else:
                compiled(base + "lib/lean/" + module_stem(mod.name, package["id"]) + ".so", owner, "so", native=True)
        elif kind == "library" and facet == "shared":
            lib = catalog.libraries[key]
            stem = lib.libname or module_stem(lib.name, package["id"])
            require("/" not in stem and "\\" not in stem and stem, "unsafe library name")
            compiled(base + "lib/lib" + stem + ".so", owner, "so", native=True)
        elif kind == "executable":
            compiled(base + "bin/" + key[1], owner, "", native=True, executable=True)
    return {"artifacts": registry, "jobs": frozenset(jobs), "reasons": {k: frozenset(v) for k, v in reasons.items()}, "sources": {k: catalog.modules[k].digest for _, k, _ in jobs if k in catalog.modules}, "targets": tuple(tuple(t) for t in targets), "capabilities": dict(llvm_capability), "runtime_acceptance": False}


MASK64 = (1 << 64) - 1
MURMUR_M = 0xC6A4A7935BD1E995


def lean_byte_hash(data):
    """Pinned hash_str, seed 11, selected little-endian x86_64 target."""
    require(type(data) is bytes, "hash bytes required")
    h = (11 ^ (len(data) * MURMUR_M)) & MASK64
    full = len(data) // 8 * 8
    for i in range(0, full, 8):
        k = int.from_bytes(data[i:i + 8], "little")
        k = k * MURMUR_M & MASK64
        k ^= k >> 47
        k = k * MURMUR_M & MASK64
        h ^= k
        h = h * MURMUR_M & MASK64
    if full != len(data):
        h ^= int.from_bytes(data[full:], "little")
        h = h * MURMUR_M & MASK64
    h ^= h >> 47
    h = h * MURMUR_M & MASK64
    return h ^ (h >> 47)


def mix64(h, k):
    require(type(h) is int and type(k) is int and 0 <= h <= MASK64 and 0 <= k <= MASK64, "UInt64 mixing operands")
    k = k * MURMUR_M & MASK64
    k ^= k >> 47
    k ^= MURMUR_M  # Different from hash_str's second multiplication.
    return ((h ^ k) * MURMUR_M) & MASK64


def lake_hash(data, text=False):
    require(type(data) is bytes and type(text) is bool, "Lake hash input shape")
    if text:
        data = data.decode("utf-8", errors="strict").replace("\r\n", "\n").encode("utf-8")
    return f"{mix64(1723, lean_byte_hash(data)):016x}"


def strict_json(data):
    require(type(data) is bytes, "JSON bytes required")

    def pairs(items):
        out = {}
        for key, value in items:
            require(key not in out, "duplicate JSON key")
            out[key] = value
        return out

    def constant(value):
        raise ContractError("nonfinite JSON: " + value)

    def finite_float(value):
        result = float(value)
        require(math.isfinite(result), "overflowing/nonfinite JSON number")
        return result

    return json.loads(data.decode("utf-8"), object_pairs_hook=pairs, parse_constant=constant, parse_float=finite_float)


def hash_string(value):
    require(type(value) is str and re.fullmatch(r"[0-9a-f]{16}", value), "canonical Lake hash required")
    return value


def trace_inputs(value, depth=0):
    require(depth <= 128 and type(value) is list, "trace input array required")
    for pair in value:
        require(type(pair) is list and len(pair) == 2 and type(pair[0]) is str, "trace input pair required")
        if type(pair[1]) is list:
            trace_inputs(pair[1], depth + 1)
        else:
            hash_string(pair[1])


def validate_trace(data):
    trace = strict_json(data)
    require(type(trace) is dict and set(trace) == {"schemaVersion", "depHash", "inputs", "outputs", "log", "synthetic"}, "current trace shape required")
    require(trace["schemaVersion"] == "2025-09-10" and trace["synthetic"] is False, "authentic current build trace required")
    hash_string(trace["depHash"])
    trace_inputs(trace["inputs"])
    require(type(trace["log"]) is list, "trace log array required")
    # Warning classification/disposition belongs to a separately reviewed audit;
    # retaining the exact log here never turns warnings into accepted semantics.
    return trace


NODE_FIELDS = {"kind", "dev", "ino", "mode", "nlink", "size", "mtime_ns", "ctime_ns", "sha256"}


def validate_nodes(nodes, payloads):
    require(type(nodes) is dict and nodes, "nonempty full inventory required")
    require(type(payloads) is dict, "payload map required")
    for path, node in nodes.items():
        relpath(path)
        require(type(node) is dict and set(node) == NODE_FIELDS, "inventory node shape")
        require(node["kind"] in {"file", "dir"}, "links and special files refused")
        for field in NODE_FIELDS - {"kind", "sha256"}:
            require(type(node[field]) is int and node[field] >= 0, "nonnegative primitive stat value required")
        require(node["ino"] > 0 and node["nlink"] > 0 and node["mode"] <= 0o777, "unsafe node identity/mode")
        if node["kind"] == "file":
            require(node["nlink"] == 1 and type(node["sha256"]) is str and re.fullmatch(r"[0-9a-f]{64}", node["sha256"]), "regular unshared file required")
        else:
            require(node["sha256"] is None, "directory digest must be null")
        for parent in parents(path):
            require(parent in nodes and nodes[parent]["kind"] == "dir", "missing/unsafe parent inventory")
    for path, data in payloads.items():
        require(path in nodes and nodes[path]["kind"] == "file", "payload without regular file")
        require(type(data) is bytes and len(data) == nodes[path]["size"] and sha256(data) == nodes[path]["sha256"], "payload not inventory-bound")


def validate_artifacts(catalog, model, nodes, payloads, *, allow_missing_hashes=False):
    exact_bool(allow_missing_hashes, "allow_missing_hashes")
    artifacts = model["artifacts"]
    require(model["runtime_acceptance"] is False, "pure model status")
    for path, spec in artifacts.items():
        if allow_missing_hashes and spec.kind == "hash" and path not in nodes and path not in payloads:
            require(spec.target in nodes and nodes[spec.target]["kind"] == "file" and spec.target in payloads, "missing sidecar target artifact")
            continue
        require(path in nodes and nodes[path]["kind"] == "file" and path in payloads, "missing artifact/payload: " + path)
        require(nodes[path]["size"] > 0, "empty artifact: " + path)
        data = payloads[path]
        if spec.kind == "hash":
            require(data == lake_hash(payloads[spec.target]).encode("ascii"), "Lake sidecar content mismatch")
        elif spec.kind == "executable":
            require(nodes[path]["mode"] & 0o111 and data.startswith(b"\x7fELF"), "executable ELF header/permissions required")
        elif spec.kind == "setup":
            require(type(strict_json(data)) is dict, "setup JSON object required")
        elif spec.kind == "native_trace":
            trace = validate_trace(data)
            target = artifacts[spec.target]
            expected = lake_hash(payloads[spec.target]) + ("." + target.ext if target.ext else "")
            require(trace["outputs"] == expected, "native trace descriptor mismatch")
        elif spec.kind == "module_trace":
            trace = validate_trace(data)
            _, key, _ = spec.owner
            mod = catalog.modules[key]
            base = catalog.packages[key[0]]["root"] + "/.lake/build/"
            leaf = module_path(mod.name)

            def descriptor(ext, ir=False):
                p = base + ("ir/" if ir else "lib/lean/") + leaf + "." + ext
                require(p in artifacts, "descriptor without registered artifact")
                return lake_hash(payloads[p]) + "." + ext

            expected = {"m": mod.is_module, "o": [descriptor("olean")], "i": descriptor("ilean"), "c": descriptor("c", True)}
            if mod.is_module:
                expected["o"] += [descriptor("olean.server"), descriptor("olean.private")]
                expected.update({"rs": descriptor("ir.sig"), "r": descriptor("ir")})
            if model["capabilities"][key[0]]:
                expected["b"] = descriptor("bc", True)
            # This selected contract excludes postponed-compile options in both
            # package/library configurations. The nightly optional-c branch is
            # consequently not silently treated as an accepted missing output.
            require(type(trace["outputs"]) is dict and type(trace["outputs"].get("m")) is bool and trace["outputs"] == expected, "module trace descriptor set/order mismatch")


def validate_transition(catalog, model, phase, before, after, before_payloads, after_payloads, conagua_key=None):
    """Check explicit complete observations; never read or authenticate a live tree.

    Complete staged source/Git/control observations belong in these inputs.
    Selected tool/default frames (which may contain authenticated internal
    symlinks) stay a separate immutable-frame gate in the future auditor.
    Inventory origin/completeness and all actual audit anchors are external gates.
    No absence of unobserved files/processes or runtime acceptance is inferred.
    """
    require(phase in {"build", "freshness"}, "unselected transition")
    require(type(model) is dict and "targets" in model and "capabilities" in model, "registry model shape")
    require(model == artifact_registry(catalog, model["targets"], model["capabilities"]), "registry differs from source-derived facets")
    validate_nodes(before, before_payloads)
    validate_nodes(after, after_payloads)
    require(set(before) <= set(after), "removed inventory entry")
    for package in catalog.packages.values():
        for rel, digest in package["inventory"].items():
            path = package["root"] + "/" + relpath(rel)
            require(path in before and before[path]["kind"] == "file" and before[path]["sha256"] == digest, "source inventory missing from predecessor")
    artifacts = model["artifacts"]
    require(type(artifacts) is dict and artifacts, "empty artifact registry")
    validate_artifacts(catalog, model, after, after_payloads)
    if phase == "build":
        require(not (set(before) & set(artifacts)), "cold build inherited artifacts")
        for package in catalog.packages.values():
            build = package["root"] + "/.lake/build"
            require(not any(p == build or p.startswith(build + "/") for p in before), "cold build inherited build directory")
    else:
        validate_artifacts(catalog, model, before, before_payloads, allow_missing_hashes=True)
    new = set(after) - set(before)
    allowed_files = set(artifacts)
    lock = None
    if conagua_key is not None:
        require(conagua_key in catalog.packages, "unknown conagua key")
        root = catalog.packages[conagua_key]["root"]
        lock = root + "/.lake/scripts-lake.lock"
        allowed_files.add(lock)
        require(lock in after and after[lock]["kind"] == "file" and after[lock]["size"] == 0 and after_payloads.get(lock) == b"", "canonical zero-byte script lock required")
        # Only exact nonsynthetic ConAgua/ConAguaAsm trace depHashes can name
        # warning-store files; byte content is checked against harvested logs.
        for path, spec in artifacts.items():
            if spec.kind != "module_trace" or spec.owner[1][0] != conagua_key:
                continue
            name = spec.owner[1][1]
            if name[0] not in {"ConAgua", "ConAguaAsm"}:
                continue
            trace = validate_trace(after_payloads[path])
            require(all(type(row) is dict for row in trace["log"]), "structured log rows required")
            kept = [row for row in trace["log"] if row.get("level") != "trace"]
            logpath = root + "/_tmp/lake-cache-v2/logs/ConAgua/" + trace["depHash"] + ".json"
            allowed_files.add(logpath)
            require(logpath in after_payloads, "missing harvested warning log")
            expected = {"module": module_path(name) + ".lean", "log": kept}
            require(strict_json(after_payloads[logpath]) == expected, "harvested warning log differs from trace")
    allowed_dirs = set().union(*(parents(p) for p in allowed_files))
    tracked_files = {package["root"] + "/" + path for package in catalog.packages.values() for path in package["inventory"]}
    source_dirs = set().union(*(parents(p) for p in tracked_files))
    reserved_dirs = set()
    for package in catalog.packages.values():
        root = package["root"]
        reserved_dirs |= {root, root + "/.lake", root + "/.lake/packages", root + "/_tmp"}
    for observation in (before, after):
        for path, node in observation.items():
            owners = [package for package in catalog.packages.values() if path == package["root"] or path.startswith(package["root"] + "/")]
            if not owners:
                continue  # Already-authenticated unrelated predecessor frames remain immutable below.
            package = max(owners, key=lambda x: len(x["root"]))
            git = package["root"] + "/.git"
            if path == git or path.startswith(git + "/"):
                continue  # New/changed Git entries are still refused by the delta checks.
            if node["kind"] == "file":
                require(path in tracked_files or path in allowed_files, "unregistered selected-package file")
            else:
                require(path in source_dirs or path in allowed_dirs or path in reserved_dirs, "unregistered selected-package directory")
    for path in new:
        node = after[path]
        if node["kind"] == "file":
            require(path in allowed_files, "unregistered new file: " + path)
            if phase == "freshness":
                require(path == lock or (path in artifacts and artifacts[path].kind == "hash" and artifacts[path].target in before), "freshness created non-sidecar output")
        else:
            require(path in allowed_dirs and any(path in parents(p) for p in new if after[p]["kind"] == "file"), "unjustified new/empty directory")
    changed_files = {p for p in before if before[p] != after[p] and before[p]["kind"] == "file"}
    touched = new | changed_files
    mutable_ancestors = set().union(*(parents(p) for p in touched)) if touched else set()
    for path, old in before.items():
        current = after[path]
        require(old["kind"] == current["kind"], "inventory kind changed")
        if old == current:
            continue
        if old["kind"] == "dir":
            require(path in mutable_ancestors and path in allowed_dirs, "unrelated directory metadata changed")
            for field in ("kind", "dev", "ino", "mode", "sha256"):
                require(old[field] == current[field], "directory identity changed")
            # nlink is permitted to change only by the exact newly added direct
            # child directory count. No existing directory can disappear.
            added_dirs = sum(after[p]["kind"] == "dir" and p.rsplit("/", 1)[0] == path for p in new if "/" in p)
            require(current["nlink"] == old["nlink"] + added_dirs, "directory link-count delta mismatch")
        elif path == lock or (phase == "freshness" and path in artifacts and artifacts[path].kind == "hash"):
            for field in NODE_FIELDS - {"mtime_ns", "ctime_ns"}:
                require(old[field] == current[field], "mutable metadata leaf changed bytes/identity")
        else:
            raise ContractError("immutable file changed: " + path)
    return {"pure_transition_valid": True, "new_files": sorted(p for p in new if after[p]["kind"] == "file"), "changed_metadata_files": sorted(changed_files), "setup_semantics_validated": False, "trace_dependency_hash_recomputed": False, "warnings_accepted": False, "actual_evidence_authenticated": False, "runtime_acceptance": False, "proof_acceptance": False, "full_port_complete": False}
