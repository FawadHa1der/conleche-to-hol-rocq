"""Pure selected helper setup and trace semantics, corrected V3.

V1 and V2 are preserved as rejected source/pure candidates.

Dependency modules must be loaded from their separately pinned source buffers.
This module does not authenticate those buffers or any actual prerequisite.
"""
from dataclasses import dataclass
from types import MappingProxyType
import copy
import re

from native_helper_artifact_contract_v2 import Catalog
from native_helper_context_resolution_v1 import resolve_contexts
from native_helper_semantics_core_v2 import (
    SemanticError, require, module_name, parse_header, render_name, Trace,
    nil, group, file_hash, pure_string, pure_bool, pure_name,
    pure_option_string, pure_string_array, options_trace, strict_json, same_json,
)


COMMITS = {
    "4.35.0": "eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
    "4.37.0-nightly-2026-10-20": "c260aee449e6bda694d253413ba713249803b4cb",
}


def pure_value_trace(kind, value, caption):
    """Source-defined addPureTrace for the four selected ToString dictionaries.

    Captions include rendered values; the hash does not include the caption.
    This is not a generic callback or a supplied expected trace leaf.
    """
    require(type(caption) is str, "primitive fixed caption required")
    if kind == "Bool":
        hashed = pure_bool(value)
        rendered = "true" if value else "false"
    elif kind == "Name":
        hashed = pure_name(value)
        rendered = render_name(value)
    elif kind == "Option String":
        hashed = pure_option_string(value)
        if value is None:
            rendered = "none"
        else:
            # Init.Data.ToString.Basic.addParenHeuristic uses exactly these
            # prefixes and Char.isWhitespace's four ASCII characters.
            inner = value
            if not value.startswith(("(", "[", "{", "#[")) and any(c in " \t\r\n" for c in value):
                inner = "(" + value + ")"
            rendered = "(some " + inner + ")"
    elif kind == "Array String":
        hashed = pure_string_array(value)
        rendered = "#[" + ", ".join(value) + "]"
    else:
        raise SemanticError("unselected pure value dictionary")
    return Trace(caption + ": " + rendered, hashed)


def absolute_path(value):
    require(type(value) is str and value.startswith("/") and not value.endswith("/"),
            "canonical absolute path string required")
    require("\\" not in value and all(ord(c) >= 32 and ord(c) != 127 for c in value), "unsafe path")
    require(all(p not in {"", ".", ".."} for p in value[1:].split("/")), "noncanonical path")
    return value


@dataclass(frozen=True)
class ToolFacts:
    """Typed values only: a future caller must authenticate their observations.

    `version_core` and `target` come from opaque selected-runtime getters. No
    observation, capability inference or distribution-filename default occurs.
    """
    githash: str
    version_core: str
    target: str

    def check(self, version):
        require(type(self.githash) is str and self.githash == COMMITS[version], "Lean githash disagrees with selected source pin")
        require(type(self.version_core) is str and len(self.version_core) <= 128 and
                re.fullmatch(r"(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)", self.version_core),
                "explicit primitive versionStringCore observation required")
        require(type(self.target) is str and re.fullmatch(r"x86_64-[A-Za-z0-9_.-]*linux[A-Za-z0-9_.-]*", self.target),
                "explicit selected Linux target observation required")


@dataclass(frozen=True)
class Module:
    key: tuple
    source: str
    raw: bytes
    header: object
    context: tuple
    package_id: str
    extra_caption: str
    options: tuple


class Semantics:
    def __init__(self, version, package_inputs, targets, root_paths, artifact_bytes=None,
                 tool_facts=None, capabilities=None):
        require(version in COMMITS, "selected source version required")
        require(type(package_inputs) is dict, "owned package-input mapping required")
        require(type(targets) in (list, tuple) and targets and all(type(t) in (list, tuple) and len(t) == 3
                and all(type(v) is str for v in t) for t in targets), "fixed primitive target tuples required")
        self.version = version
        # Every configuration/header/source digest is checked again from owned
        # values. No caller-supplied context ledger can select a desired context.
        inputs = copy.deepcopy(package_inputs)
        self._catalog = Catalog(version, inputs, [])
        local_names = {k[1] for k in self._catalog.modules}
        self._catalog.external = {n for m in self._catalog.modules.values() for n in m.imports if n not in local_names}
        self._resolution = resolve_contexts(self._catalog, tuple(tuple(t) for t in targets))
        require(type(root_paths) is dict and set(root_paths) == set(inputs), "complete explicit source-root paths")
        roots = {k: absolute_path(v) for k, v in root_paths.items()}
        require(len(set(roots.values())) == len(roots), "duplicate source roots")
        for key, root in roots.items():
            for other, parent in roots.items():
                if key != other and root.startswith(parent + "/"):
                    require(root == parent + "/.lake/packages/" + self._catalog.packages[key]["id"],
                            "unselected nested package root")
        self.roots = MappingProxyType(roots)
        root_package = targets[0][0]
        require(all(t[0] == root_package for t in targets), "selected CLI targets must belong to the workspace root")
        require(all(k == root_package or v == roots[root_package] + "/.lake/packages/" + self._catalog.packages[k]["id"]
                    for k, v in roots.items()), "selected dependency realpath layout required")
        # These are source projections of explicit hypothetical canonical paths,
        # NOT observations. CLI LoadConfig keeps wsDir/'.' for the root; a
        # materialized Git dependency's pkgDir is resolvePath?-normalized.
        self._display_dirs = MappingProxyType({k: v + "/." if k == root_package else v for k, v in roots.items()})
        self._profiles = {tuple(c[k] for k in ("kind", "package", "library_name")): c
                          for c in self._resolution["contexts"]}
        for profile in self._profiles.values():
            if profile["kind"] == "library":
                cfg = self._catalog.packages[profile["package"]]["config"]
                lib = next(x for x in cfg["lean_lib"] if x["name"] == profile["library_name"])
                require(lib.get("srcDir", ".") != "", "empty srcDir outside selected display-path projection")
            for field in ("precompileModules", "precompileImports", "precompileLibrary"):
                require(profile[field] is False, "precompiled/shared/plugin branch outside this selected closure")
            for field in ("needs", "moreLeanArgs", "weakLeanArgs", "moreLeancArgs", "weakLeancArgs",
                          "moreLinkArgs", "weakLinkArgs", "dynlibs", "plugins", "moreLinkObjs", "moreLinkLibs"):
                require(profile[field] == [], "unselected extra dependency/argument branch")
            require(profile["backend"] == "default" and profile["buildType"] == "release" and
                    profile["platformIndependent"] is None, "unselected compilation profile")
        modules = {}
        for row in self._resolution["module_contexts"]:
            key = (row["key"][0], module_name(row["key"][1]))
            source = row["source"]
            raw = inputs[key[0]]["sources"][source]
            header = parse_header(raw)
            old = self._catalog.modules[key]
            # The old catalog's one implicit Init suffices for name reachability;
            # the semantic parser retains BOTH ordered import records and flags.
            names = tuple(i.name for i in header.imports)
            compact_names = names if header.prelude else names[:1] + names[2:]
            require(header.is_module is old.is_module and compact_names == old.imports,
                    "semantic/header reachability parser disagreement")
            context = tuple(row["context"])
            profile = self._profiles[context]
            modules[key] = Module(key, source, raw, header, context, profile["package_id"],
                                  profile["extra_dependency_caption"], tuple(profile["options"].items()))
        self.modules = MappingProxyType(modules)
        providers = {key[1]: key for key in self._catalog.modules}
        self._providers = MappingProxyType(providers)
        self._targets = tuple(tuple(t) for t in targets)
        require(type(artifact_bytes) is dict or artifact_bytes is None, "owned artifact-byte map required")
        self._artifact_bytes = {} if artifact_bytes is None else dict(artifact_bytes)
        for path, data in self._artifact_bytes.items():
            absolute_path(path); require(type(data) is bytes and data, "nonempty owned artifact bytes required")
        self._artifact_bytes = MappingProxyType(self._artifact_bytes)
        require(tool_facts is None or type(tool_facts) is ToolFacts, "typed ToolFacts or unresolved required")
        if tool_facts is not None: tool_facts.check(version)
        self._tool_facts = tool_facts
        if capabilities is not None:
            require(type(capabilities) is dict and set(capabilities) == set(inputs), "complete explicit capability values")
            require(all(type(v) is bool for v in capabilities.values()), "primitive capability bool required")
            require(len(set(capabilities.values())) == 1, "one selected runtime has one workspace capability")
            capabilities = MappingProxyType(dict(capabilities))
        self._capabilities = capabilities
        self._import_info_cache, self._export_cache, self._trans_cache = {}, {}, {}

    def key(self, key):
        require(type(key) is tuple and len(key) == 2 and type(key[0]) is str and type(key[1]) is tuple
                and all(type(p) is str for p in key[1]) and key in self.modules, "source-selected module key required")
        return key

    def _local(self, name):
        key = self._providers.get(name)
        if key is not None:
            require(key in self.modules, "local import outside fixed context closure")
        return key

    def source_path(self, key):
        mod = self.modules[self.key(key)]
        srcdir = self._profiles[mod.context]["srcdir"] or "."
        # FilePath.normalize retains '.', and FilePath.join does not collapse
        # it. Package.srcDir + LeanLib.srcDir each contributes a join.
        return self._display_dirs[key[0]] + "/./" + srcdir + "/" + "/".join(key[1]) + ".lean"

    def artifact_path(self, key, ext):
        self.key(key)
        require(ext in {"olean", "olean.server", "olean.private", "ilean", "ir.sig", "ir", "c", "bc", "c.o.export"},
                "unselected module artifact role")
        location = "ir/" if ext in {"c", "bc", "c.o.export"} else "lib/lean/"
        return self.roots[key[0]] + "/.lake/build/" + location + "/".join(key[1]) + "." + ext

    def artifact_display_path(self, key, ext):
        canonical = self.artifact_path(key, ext)
        return self._display_dirs[key[0]] + canonical[len(self.roots[key[0]]):]

    def _bytes(self, path):
        require(path in self._artifact_bytes, "missing source-derived artifact bytes: " + path)
        return self._artifact_bytes[path]

    def _file_trace(self, key, ext):
        return Trace(self.artifact_display_path(key, ext), file_hash(self._bytes(self.artifact_path(key, ext))))

    def _file_descriptor(self, path, ext):
        return f"{file_hash(self._bytes(path)):016x}" + ("." + ext if ext else "")

    def _lean(self):
        require(self._tool_facts is not None, "unresolved ToolFacts; no default permitted")
        facts = self._tool_facts
        return Trace("Lean " + facts.version_core + ", commit " + facts.githash, pure_string(facts.githash))

    def _platform(self):
        require(self._tool_facts is not None, "unresolved ToolFacts; no default permitted")
        return Trace(self._tool_facts.target, pure_string(self._tool_facts.target))

    def _paths(self, key, all_):
        mod = self.modules[self.key(key)]
        if not mod.header.is_module:
            return [[self.artifact_display_path(key, "olean")]]
        oleans = [self.artifact_display_path(key, e) for e in ("olean", "olean.server")]
        if all_: oleans.append(self.artifact_display_path(key, "olean.private"))
        return [oleans, [self.artifact_display_path(key, "ir.sig"), self.artifact_display_path(key, "ir")]]

    def derive_setup(self, key):
        mod = self.modules[self.key(key)]
        arts = {}
        for imp in mod.header.imports:
            child = self._local(imp.name)
            if child is None: continue
            if not mod.header.is_module or imp.all:
                arts[imp.name] = self._paths(child, True)
            elif imp.name not in arts:
                arts[imp.name] = self._paths(child, False)
        queue = []

        def enqueue(all_, meta, header):
            for imp in reversed(header.imports):
                child = self._local(imp.name)
                if child is None: continue
                reachable = all_ or imp.exported
                nextall = not mod.header.is_module or (all_ and imp.all)
                nextmeta = meta or (reachable and imp.meta)
                if reachable or nextmeta:
                    queue.append((child, nextall, nextmeta))

        for imp in reversed(mod.header.imports):
            child = self._local(imp.name)
            if child is not None:
                enqueue(not mod.header.is_module or imp.all, imp.meta, self.modules[child].header)
        all_seen, meta_seen = set(), set()
        while queue:
            child, all_, meta = queue.pop()
            name = child[1]
            doall, dometa = all_ and name not in all_seen, meta and name not in meta_seen
            existing = arts.get(name)
            if existing is not None and not (len(existing[0]) >= 2 and (doall or dometa)):
                continue
            if all_: all_seen.add(name)
            if meta: meta_seen.add(name)
            wantall = name in all_seen or (existing is not None and len(existing[0]) >= 3)
            arts[name] = self._paths(child, wantall)
            enqueue(all_, meta, self.modules[child].header)
        return {"name": ".".join(key[1]), "package": mod.package_id,
                "isModule": mod.header.is_module,
                "importArts": {".".join(n): paths for n, paths in arts.items()},
                "dynlibs": [], "plugins": [], "options": dict(mod.options)}

    def check_setup(self, key, raw):
        actual, expected = strict_json(raw), self.derive_setup(key)
        require(same_json(actual, expected), "setup differs from source-derived exact value")
        return {"setup_semantics_match": True, "runtime_acceptance": False, "full_port_complete": False}

    def _export(self, key):
        if key in self._export_cache: return self._export_cache[key]
        mod = self.modules[self.key(key)]
        caption = render_name(key[1])
        olean = self._file_trace(key, "olean")
        ordinary = nil(caption + ":importArts").mix(olean)
        meta = nil(caption + ":importArts (meta)").mix(olean)
        all_ = nil(caption + ":importAllArts").mix(olean)
        if mod.header.is_module:
            for ext in ("ir.sig", "ir"):
                meta = meta.mix(self._file_trace(key, ext))
            for ext in ("olean.server", "olean.private", "ir.sig", "ir"):
                all_ = all_.mix(self._file_trace(key, ext))
        value = (ordinary, meta, all_, self._import_info(key))
        self._export_cache[key] = value
        return value

    def _import_info(self, key):
        if key in self._import_info_cache: return self._import_info_cache[key]
        mod = self.modules[self.key(key)]
        caption = render_name(key[1])
        trace = nil("imports")
        public = nil(caption + " transitive imports (public)")
        meta = nil(caption + " transitive imports (meta)")
        all_ = nil(caption + " transitive imports (all)")
        legacy = nil(caption + " transitive imports (legacy)")
        for imp in mod.header.imports:
            child = self._local(imp.name)
            if child is None: continue
            o, m, a, info = self._export(child)
            if not mod.header.is_module: pair = (info[4], a)
            elif imp.all: pair = (info[3], a)
            elif imp.meta: pair = (info[2], m)
            else: pair = (info[1], o)
            trace = trace.mix(pair[0]).mix(pair[1].clear())
            legacy = legacy.mix(info[4]).mix(a.clear()).clear()
            branch = (info[3], a) if imp.all else (info[2], m) if imp.meta else (info[1], o)
            all_ = all_.mix(branch[0]).mix(branch[1].clear()).clear()
            meta = meta.mix(info[2]).mix(m.clear()).clear()
            if imp.exported:
                branch = (info[2], m) if imp.meta else (info[1], o)
                public = public.mix(branch[0]).mix(branch[1].clear()).clear()
        value = (trace, public, meta, all_, legacy)
        self._import_info_cache[key] = value
        return value

    def _transitive(self, key):
        if key in self._trans_cache: return self._trans_cache[key]
        output, direct = [], []
        for imp in self.modules[self.key(key)].header.imports:
            child = self._local(imp.name)
            if child is not None and child not in direct: direct.append(child)
        for child in direct:
            for trans in self._transitive(child) + (child,):
                if trans not in output: output.append(trans)
        self._trans_cache[key] = tuple(output)
        return tuple(output)

    def derive_trace(self, kind, key):
        if kind == "module":
            mod = self.modules[self.key(key)]
            package_extra = nil("@" + render_name((mod.package_id,)) + ":extraDep")
            extra = nil(mod.extra_caption).mix(package_extra)
            deps = nil("deps").mix(extra).mix(self._import_info(key)[0])
            libs = nil()
            for caption in ("import dynlibs", "package external libraries", "module dynlibs", "module plugins"):
                libs = libs.mix(nil(caption))
            return (nil(render_name(key[1])).mix(deps).mix(libs.rename("libs"))
                    .mix(self._lean()).mix(Trace(self.source_path(key), file_hash(mod.raw, True)))
                    .mix(options_trace(dict(mod.options)))
                    .mix(pure_value_trace("Bool", mod.header.is_module, "isModule"))
                    .mix(pure_value_trace("Name", key[1], "Module.name"))
                    .mix(pure_value_trace("Option String", mod.package_id, "Package.id?"))
                    .mix(pure_value_trace("Array String", (), "Module.leanArgs")))
        if kind == "object":
            self.key(key)
            c = nil(render_name(key[1]) + ":c").mix(self._file_trace(key, "c")).mix(self._lean())
            return (nil().mix(c).mix(self._lean())
                    .mix(pure_value_trace("Array String", ("-O3", "-DNDEBUG", "-DLEAN_EXPORTING"), "traceArgs"))
                    .mix(self._platform()))
        if kind == "executable":
            require(type(key) is tuple and len(key) == 2 and
                    (key[0], "executable", key[1]) in self._targets, "fixed selected executable required")
            exe = self._catalog.executables[key]
            require(exe.get("supportInterpreter", False) is False, "unselected interpreter-link branch")
            root = (key[0], module_name(exe.get("root", exe["name"])))
            self.key(root)
            require(self.modules[root].context == ("executable", key[0], key[1]), "fixed executable context required")
            objects = [self._file_trace(k, "c.o.export") for k in (root,) + self._transitive(root)]
            link = (nil().mix(group("Module.moreLinkObjs", objects)).mix(nil("Module.moreLinkLibs"))
                    .mix(pure_value_trace("Array String", (), "Module.moreLinkArgs")).rename(render_name(root[1]) + ":linkInfo"))
            return (nil().mix(link).mix(pure_value_trace("Array String", (), "LeanExe.exeOnlyLinkArgs"))
                    .mix(self._lean()).mix(self._platform()))
        raise SemanticError("unselected saved-trace facet family")

    def derive_outputs(self, kind, key):
        if kind == "module":
            mod = self.modules[self.key(key)]
            require(self._capabilities is not None, "unresolved explicit capability values for output shape")
            def descr(ext):
                return self._file_descriptor(self.artifact_path(key, ext), ext)
            outputs = {"m": mod.header.is_module, "o": [descr("olean")], "i": descr("ilean"), "c": descr("c")}
            if mod.header.is_module:
                outputs["o"] += [descr("olean.server"), descr("olean.private")]
                outputs.update({"rs": descr("ir.sig"), "r": descr("ir")})
            if self._capabilities[key[0]]: outputs["b"] = descr("bc")
            return outputs
        if kind == "object":
            return self._file_descriptor(self.artifact_path(key, "c.o.export"), "o")
        require(kind == "executable" and (key[0], "executable", key[1]) in self._targets,
                "selected executable output required")
        require(type(key[1]) is str and "/" not in key[1], "executable name")
        return self._file_descriptor(self.roots[key[0]] + "/.lake/build/bin/" + key[1], "")

    def check_trace(self, kind, key, raw):
        actual = strict_json(raw)
        require(type(actual) is dict and set(actual) == {"schemaVersion", "depHash", "inputs", "outputs", "log", "synthetic"},
                "exact current build metadata fields required")
        require(actual["schemaVersion"] == "2025-09-10" and actual["synthetic"] is False,
                "current nonsynthetic metadata required")
        require(type(actual["log"]) is list, "retained log array required")
        expected = self.derive_trace(kind, key)
        require(type(actual["depHash"]) is str and actual["depHash"] == f"{expected.hash:016x}",
                "source-derived depHash mismatch")
        require(same_json(actual["inputs"], expected.serialized_inputs()), "ordered trace input tree mismatch")
        require(same_json(actual["outputs"], self.derive_outputs(kind, key)), "byte-derived exact output descriptors mismatch")
        return {"dependency_trace_semantics_match": True, "output_descriptors_match_owned_bytes": True,
                "log": copy.deepcopy(actual["log"]), "warnings_accepted": False,
                "inventory_completeness_checked": False, "runtime_acceptance": False, "full_port_complete": False}
