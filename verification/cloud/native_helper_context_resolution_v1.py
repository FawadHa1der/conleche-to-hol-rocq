"""Pure source-context closure. No artifacts, hash traces, or runtime authority.

The caller supplies the frozen V2 Catalog built from owned source bytes. Sorting
below only canonicalizes sets/reports; it does not claim Lake scheduling order.
"""
from collections import defaultdict
import re


class ContextError(ValueError):
    pass


def require(value, message):
    if not value:
        raise ContextError(message)


def dotted(value):
    require(type(value) is str and value, "nonempty name required")
    parts = tuple(value.split("."))
    require(all(p and p.replace("_", "a").replace("'", "a").isalnum()
                and not p[0].isdigit() for p in parts), "unsupported name")
    return parts


def glob_matches(glob, name):
    suffix = glob[-2:] if glob.endswith((".*", ".+")) else ""
    root = dotted(glob[:-2] if suffix else glob)
    if not suffix:
        return name == root
    return name[:len(root)] == root and (suffix == ".*" or len(name) > len(root))


def render_selected_name(value):
    """Selected ASCII Name.toString subset, including simple hyphenated names.

    Mixed dotted/hyphenated, escaped, numeric-component and Unicode names are
    outside this calculation, rather than assigned a guessed Name parse.
    """
    plain = r"[A-Za-z_][A-Za-z0-9_']*"
    require(type(value) is str, "Name text required")
    if re.fullmatch(plain + r"(?:\." + plain + r")*", value):
        return value
    require("." not in value and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'-]*", value),
            "unselected Name rendering")
    return "«" + value + "»"


def resolve_contexts(catalog, targets):
    """Derive a closed Module-context set, rejecting every context collision.

    No first-request timestamp/order is inferred. Unique Module values imply
    unique contexts for every memoized facet under any permitted scheduling.
    The finite worklist tracks only source-context propagation categories.
    It never calls the artifact registry or observes a tool capability.
    """
    require(type(targets) in (list, tuple) and targets, "nonempty fixed targets")
    require(len({p["id"] for p in catalog.packages.values()}) == len(catalog.packages),
            "duplicate package ids")
    require(len({l.name for l in catalog.libraries.values()}) == len(catalog.libraries),
            "library names must be unique within this workspace")
    contexts, module_values, jobs, pending = {}, {}, set(), []
    reasons = defaultdict(set)
    absent_local = set()
    library_seeds = {}
    import_edges = set()
    provider_cache = {}

    def configured_providers(name):
        # Lake selects the last buildable library BEFORE consulting filesystem
        # availability. Never fall back to an earlier existing source file.
        if name in provider_cache:
            return provider_cache[name]
        rows = []
        for pkg, package in catalog.packages.items():
            for lib in reversed(package["libraries"]):
                if lib.owns(name):
                    path = (lib.srcdir + "/" if lib.srcdir else "") + "/".join(name) + ".lean"
                    rows.append((pkg, name, lib, path))
                    break
        require(len(rows) <= 1, "ambiguous local module providers")
        for pkg, _, _, path in rows:
            require(path in catalog.packages[pkg]["sources"], "configured owner source missing: " + path)
        provider_cache[name] = rows
        return rows

    for pkg, name in catalog.modules:
        rows = configured_providers(name)
        require(len(rows) == 1 and rows[0][0] == pkg, "catalog provider disagrees with config lookup")
        require(name not in catalog.external, "local/external name collision")
        require(catalog.modules[pkg, name].source == rows[0][3], "catalog fallback owner disagrees with config")

    def library_context(key):
        lib = catalog.libraries[key]
        pkg = catalog.packages[lib.package]
        item = next(x for x in pkg["config"]["lean_lib"] if dotted(x["name"]) == lib.name)
        ident = ("library", lib.package, ".".join(lib.name))
        contexts.setdefault(ident, profile(ident, pkg, item, lib.srcdir,
                           lib.precompile, lib.precompile_imports, lib.shared_imports))
        return ident

    def profile(ident, pkg, item, srcdir, pre, preimps, shared):
        cfg = pkg["config"]
        bool_fields = ("allowNonModules", "requiresModuleSystem", "allowImportAll")
        for source in (cfg, item):
            for field in bool_fields:
                require(type(source.get(field, False)) is bool, "primitive boolean required: " + field)
        require(all(type(v) is bool for v in (pre, preimps, shared)), "primitive precompile booleans")
        options = dict(cfg.get("leanOptions", {})); options.update(item.get("leanOptions", {}))
        # The pinned Catalog rejects backend/build type/args/explicit link/plugin
        # controls and non-checker_s needs. Selected exe controls are checked below.
        return {
            "kind": ident[0], "package": ident[1], "library_name": ident[2],
            "package_id": pkg["id"], "srcdir": srcdir,
            "allowNonModules": cfg.get("allowNonModules", False) or item.get("allowNonModules", False),
            "requiresModuleSystem": cfg.get("requiresModuleSystem", False) or item.get("requiresModuleSystem", False),
            "allowImportAll": cfg.get("allowImportAll", False) or item.get("allowImportAll", False),
            "precompileModules": pre, "precompileImports": preimps,
            "precompileLibrary": shared, "options": options,
            "extra_dependency_caption": render_selected_name(pkg["id"]) + "/" + render_selected_name(ident[2]) + ":extraDep",
            "needs": item.get("needs", []), "backend": "default",
            "buildType": "release", "platformIndependent": None,
            "moreLeanArgs": [], "weakLeanArgs": [], "moreLeancArgs": [],
            "weakLeancArgs": [], "moreLinkArgs": [], "weakLinkArgs": [],
            "dynlibs": [], "plugins": [], "moreLinkObjs": [], "moreLinkLibs": [],
            "nativeFacets": {"false": ["o"], "true": ["oExport"]},
        }

    def exe_context(key):
        item = catalog.executables[key]
        require(set(item) <= {"name", "root", "supportInterpreter"}, "unselected executable controls")
        require(type(item.get("supportInterpreter", False)) is bool, "executable boolean")
        pkg = catalog.packages[key[0]]
        ident = ("executable", key[0], key[1])
        pre = pkg["config"].get("precompileModules", False)
        preimps = pre or pkg["config"].get("precompileImports", False)
        contexts.setdefault(ident, profile(ident, pkg, {}, "", pre, preimps, pre))
        return ident

    def named(key):
        rows = configured_providers(key[1])
        require(len(rows) == 1 and rows[0][0] == key[0], "named lookup package mismatch")
        return (key[0], key[1], library_context((key[0], rows[0][2].name)))

    def resolve_import(name):
        rows = configured_providers(name)
        if rows:
            return named((rows[0][0], name))
        require(name in catalog.external, "unresolved local/nonlocal import: " + ".".join(name))
        absent_local.add(name)
        return None

    def description(value):
        return value[0] + ":" + ".".join(value[1]) + "@" + value[2][0] + ":" + value[2][2]

    def add_module(value, category, reason):
        pkg, name, ctx = value
        require(ctx in contexts and ctx[1] == pkg, "module context package")
        root = contexts[ctx]["srcdir"]
        source = (root + "/" if root else "") + "/".join(name) + ".lean"
        require(source in catalog.packages[pkg]["sources"], "context source missing: " + source)
        # A supplied Catalog's header parser is frozen by the source-only driver;
        # every context must refer to an already source-validated named module.
        base = catalog.modules.get((pkg, name))
        require(base is not None and base.source == source, "unselected module/source context")
        module_values[value] = {"source": source, "sha256": base.digest,
                                "module_header": base.is_module, "imports": base.imports}
        job = ("module", value, category)
        reasons[job].add(reason)
        if job not in jobs:
            jobs.add(job); pending.append(job)

    def add_library(key, category, reason):
        require(key in catalog.libraries and category in {"default", "shared"}, "library job")
        library_context(key)
        job = ("library", key, category)
        reasons[job].add(reason)
        if job not in jobs:
            jobs.add(job); pending.append(job)

    def direct(value):
        result = []
        for name in module_values[value]["imports"]:
            target = resolve_import(name)
            if target is not None:
                import_edges.add((value, target))
                if target not in result:
                    result.append(target)
        return result

    def transitive(value):
        seen, active = set(), set()

        def visit(v):
            require(v not in active, "cyclic source imports")
            if v in seen:
                return
            active.add(v)
            if v not in module_values:
                add_module(v, "ir", "transitive import context")
            for child in direct(v):
                visit(child)
                seen.add(child)
            active.remove(v)
        visit(value)
        return seen

    def import_libs(value, imports, premodules, preimports, reason):
        own = value[2]
        for imp in sorted(imports):
            other = contexts[imp[2]]
            if own[2] == imp[2][2]:
                if premodules:
                    add_module(imp, "plugin", reason)
            elif preimports or other["precompileLibrary"]:
                add_library((imp[0], dotted(imp[2][2])), "shared", reason)

    def library_modules(key):
        lib = catalog.libraries[key]; ctx = library_context(key)
        prefix = lib.srcdir + "/" if lib.srcdir else ""
        seeds = set()
        for path in catalog.packages[key[0]]["sources"]:
            if path.startswith(prefix):
                name = tuple(path[len(prefix):-5].split("/"))
                if any(glob_matches(g, name) for g in lib.globs):
                    seeds.add((key[0], name, ctx))
        for glob in lib.globs:
            if not glob.endswith((".*", ".+")):
                require((key[0], dotted(glob), ctx) in seeds, "missing exact glob seed")
        require(seeds, "empty selected library")
        library_seeds[key] = seeds
        result, queue = set(), list(seeds)
        while queue:
            value = queue.pop()
            if value in result:
                continue
            result.add(value)
            add_module(value, "ir", "library enumeration " + ".".join(key[1]))
            for imp in direct(value):
                if imp[2][2] == ctx[2]:
                    queue.append(imp)
        return result

    for index, (pkg, kind, name) in enumerate(targets):
        require(pkg in catalog.packages, "target package")
        reason = "fixed target[" + str(index) + "] " + name
        if kind == "library":
            add_library((pkg, dotted(name)), "default", reason)
        elif kind == "module":
            matches = [key for key, cfg in catalog.executables.items()
                       if key[0] == pkg and dotted(cfg.get("root", cfg["name"])) == dotted(name)]
            require(not matches, "explicit module target aliases executable root; separately model it")
            require((pkg, dotted(name)) in catalog.modules, "missing explicit module")
            add_module(named((pkg, dotted(name))), "ir", reason)
        elif kind == "executable":
            key = (pkg, name); require(key in catalog.executables, "missing executable target")
            item = catalog.executables[key]
            value = (pkg, dotted(item.get("root", name)), exe_context(key))
            add_module(value, "object", reason)
            for imp in transitive(value):
                add_module(imp, "object", reason + " linkInfo import")
        else:
            raise ContextError("unselected target kind")

    while pending:
        kind, key, category = pending.pop()
        reason = repr((kind, key, category))
        if kind == "library":
            local = library_modules(key)
            for value in local:
                add_module(value, "object" if category == "shared" else "ir", reason)
            if category == "shared":
                for value in local:
                    for imp in transitive(value):
                        if imp[2][2] != ".".join(key[1]):
                            add_library((imp[0], dotted(imp[2][2])), "shared", reason)
        elif category == "ir":
            own = contexts[key[2]]
            for imp in direct(key):
                add_module(imp, "ir", reason)
            trans = transitive(key)
            pre = trans if own["precompileImports"] else {
                imp for imp in trans if contexts[imp[2]]["precompileLibrary"]}
            import_libs(key, pre, own["precompileModules"], own["precompileImports"], reason)
        elif category == "object":
            add_module(key, "ir", reason)
        elif category == "plugin":
            add_module(key, "object", reason)
            import_libs(key, direct(key), True, True, reason)
        else:
            raise ContextError("unselected context propagation category")

    owners = defaultdict(set)
    for pkg, name, ctx in module_values:
        owners[pkg, name].add(ctx)
    collisions = {pkg + ":" + ".".join(name): sorted(rows)
                  for (pkg, name), rows in owners.items() if len(rows) != 1}
    require(not collisions, "multiple source-admissible contexts: " + repr(collisions))
    rows = []
    for value in sorted(module_values):
        categories = sorted(j[2] for j in jobs if j[0] == "module" and j[1] == value)
        row = module_values[value]
        rows.append({"key": [value[0], ".".join(value[1])], "context": list(value[2]),
                     "source": row["source"], "sha256": row["sha256"],
                     "categories": categories,
                     "reason": sorted({r for j in jobs if j[0] == "module" and j[1] == value
                                       for r in reasons[j]})})
    exes = [value for value in module_values if value[2][0] == "executable"]
    exclusions = []
    for value in sorted(exes):
        named_value = named(value[:2])
        selected = contexts[value[2]]
        excluded = contexts[named_value[2]]
        exclusions.append({"root": description(value), "selected_context": contexts[value[2]],
                           "excluded_named_context": contexts[named_value[2]],
                           "profile_differences": {k: {"selected": selected[k], "excluded": excluded[k]}
                                                   for k in selected if selected[k] != excluded[k]},
                           "profile_comparison_is_not_setup_or_depHash_validation": True,
                           "named_context_reachable": named_value in module_values,
                           "reached_importers": sorted(description(a) for a, b in import_edges if b[:2] == value[:2]),
                           "reached_library_glob_seeds": sorted(".".join(k[1]) for k, seeds in library_seeds.items()
                                                                if any(v[:2] == value[:2] for v in seeds))})
    return {
        "source_context_resolution_only": True, "source_context_uniqueness_checked": True,
        "scheduling_order_claimed": False, "fixed_targets": [list(t) for t in targets],
        "module_contexts": rows, "contexts": [contexts[k] for k in sorted(contexts)],
        "reached_libraries": [{"package": j[1][0], "library": ".".join(j[1][1]), "category": j[2]}
                              for j in sorted(jobs) if j[0] == "library"],
        "library_glob_seeds": [{"package": k[0], "library": ".".join(k[1]),
                                "seeds": sorted(description(v) for v in values)}
                               for k, values in sorted(library_seeds.items())],
        "selected_executable_exclusions": exclusions,
        "nonlocal_import_names": [".".join(n) for n in sorted(absent_local)],
        "actual_registry_instantiated": False, "actual_capability": None,
        "setup_or_trace_validator": False, "runtime_acceptance": False, "full_port_complete": False,
    }
