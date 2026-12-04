"""Isolated in-memory contract fixtures; no native programs or filesystem scans."""
import sys
sys.dont_write_bytecode = True
import copy
import importlib.util
import json
from pathlib import Path
import unittest
from unittest import mock

BASE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("helper_artifact_contract_under_test", BASE / "native_helper_artifact_contract_v2.py")
c = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = c
spec.loader.exec_module(c)


def package(name="P", module="M", plugin=False, executable=False):
    config = f'name = "{name}"\n[[lean_lib]]\nname = "{module}"\n'
    if plugin:
        config += 'precompileModules = true\n'
    if executable:
        config += f'[[lean_exe]]\nname = "run"\nroot = "{module}"\n'
    sources = {module + ".lean": f"module\nprelude\nimport {module}.Dep\ndef x := 1\n".encode(), module + "/Dep.lean": b"module\nprelude\ndef y := 2\n"}
    config = config.encode()
    inventory = {"lakefile.toml": c.sha256(config), **{p: c.sha256(b) for p, b in sources.items()}}
    return {"root": "stage/" + name, "config": config, "inventory": inventory, "sources": sources}


def trace(outputs, dep="0123456789abcdef", log=None):
    return json.dumps({"schemaVersion": "2025-09-10", "depHash": dep, "inputs": [["source", "1234567890abcdef"]], "outputs": outputs, "log": [] if log is None else log, "synthetic": False}, sort_keys=True).encode()


def observation(files, previous=None):
    previous = previous or {}
    paths = set(files)
    for path in files:
        paths |= c.parents(path)
    nodes = {}
    nextino = max([x["ino"] for x in previous.values()] + [1]) + 1
    for path in sorted(paths):
        file = path in files
        old = previous.get(path)
        ino = old["ino"] if old else nextino
        if not old:
            nextino += 1
        mode = 0o755 if not file or "/bin/" in path else 0o644
        size = len(files[path]) if file else 4096
        links = 1 if file else 2 + sum(p.rsplit("/", 1)[0] == path for p in paths - set(files) if "/" in p)
        node = {"kind": "file" if file else "dir", "dev": 3, "ino": ino, "mode": mode, "nlink": links, "size": size, "mtime_ns": 100, "ctime_ns": 100, "sha256": c.sha256(files[path]) if file else None}
        if old:
            node["mtime_ns"] = old["mtime_ns"]
            node["ctime_ns"] = old["ctime_ns"]
        if old and not file and any(path in c.parents(p) for p in paths - set(previous)):
            node["mtime_ns"] += 1
            node["ctime_ns"] += 1
        nodes[path] = node
    return nodes


def fixture(capability=False, conagua=False, executable=False):
    name = "ConAgua" if conagua else "P"
    modname = "ConAgua" if conagua else "M"
    pkg = package(name, modname, executable=executable)
    catalog = c.Catalog("4.37.0-nightly-2026-10-20", {"p": pkg}, [])
    targets = [("p", "executable", "run")] if executable else [("p", "library", modname)]
    model = c.artifact_registry(catalog, targets, {"p": capability})
    before_bytes = {pkg["root"] + "/lakefile.toml": pkg["config"], **{pkg["root"] + "/" + path: b for path, b in pkg["sources"].items()}, "control/frozen.json": b"{}", pkg["root"] + "/.git/HEAD": b"detached\n"}
    after_bytes = dict(before_bytes)
    for path, art in model["artifacts"].items():
        if art.kind in {"artifact", "executable"}:
            after_bytes[path] = (b"\x7fELF" if art.kind == "executable" else b"artifact:") + path.encode()
        elif art.kind == "setup":
            after_bytes[path] = b"{}"
    for path, art in model["artifacts"].items():
        if art.kind == "hash":
            after_bytes[path] = c.lake_hash(after_bytes[art.target]).encode()
        elif art.kind == "native_trace":
            target = model["artifacts"][art.target]
            after_bytes[path] = trace(c.lake_hash(after_bytes[art.target]) + ("." + target.ext if target.ext else ""))
        elif art.kind == "module_trace":
            _, key, _ = art.owner
            mod = catalog.modules[key]
            libbase = pkg["root"] + "/.lake/build/lib/lean/" + c.module_path(mod.name)
            irbase = pkg["root"] + "/.lake/build/ir/" + c.module_path(mod.name)
            def desc(base, ext):
                return c.lake_hash(after_bytes[base + "." + ext]) + "." + ext
            outputs = {"m": True, "o": [desc(libbase, ext) for ext in ["olean", "olean.server", "olean.private"]], "i": desc(libbase, "ilean"), "c": desc(irbase, "c"), "rs": desc(libbase, "ir.sig"), "r": desc(libbase, "ir")}
            if capability:
                outputs["b"] = desc(irbase, "bc")
            dep = c.lake_hash(path.encode())
            after_bytes[path] = trace(outputs, dep)
            if conagua:
                store = pkg["root"] + "/_tmp/lake-cache-v2/logs/ConAgua/" + dep + ".json"
                after_bytes[store] = json.dumps({"module": c.module_path(mod.name) + ".lean", "log": []}).encode()
    if conagua:
        after_bytes[pkg["root"] + "/.lake/scripts-lake.lock"] = b""
    before = observation(before_bytes)
    after = observation(after_bytes, before)
    return catalog, model, before, after, before_bytes, after_bytes


class PureContract(unittest.TestCase):
    def setUp(self):
        self.guards = []
        for target in ["subprocess.Popen", "subprocess.run", "os.system", "os.fork", "fcntl.flock", "builtins.open"]:
            guard = mock.patch(target, side_effect=AssertionError("forbidden real operation: " + target))
            guard.start()
            self.guards.append(guard)

    def tearDown(self):
        for guard in reversed(self.guards):
            guard.stop()

    def run_transition(self, fx, phase="build", conagua=False):
        cat, model, before, after, beforebytes, afterbytes = fx
        return c.validate_transition(cat, model, phase, before, after, beforebytes, afterbytes, "p" if conagua else None)

    def bad(self, fn):
        with self.assertRaises((c.ContractError, UnicodeError, ValueError)):
            fn()

    def test_known_hash_vectors(self):
        cases = [(b"", "21c42906adea99f5"), (b"a", "6ccb214a796350f7"), (b"a\0b", "c8ade82a48ed4aff"), (b"\xff" * 9, "c93d618c85d6db86"), ("éα😀".encode(), "469d618eb2023476"), (b"a\r\nb\r\n", "c4253613f98636dd")]
        for data, expected in cases:
            self.assertEqual(c.lake_hash(data), expected)
        self.assertEqual(c.lake_hash(b"a\r\nb\r\n", True), "08ff5a6afd0c9f50")
        self.assertNotEqual(c.mix64(1723, 11), ((1723 ^ (11 * c.MURMUR_M & c.MASK64)) * c.MURMUR_M) & c.MASK64)
        self.bad(lambda: c.lake_hash(b"\xff", True))

    def test_mangling_and_numeric_components(self):
        for parts, expected in [(('A_B',), 'A__B'), (('A','B'), 'A_B'), (('A','1B'), 'A_001B'), (('A_','B'), 'A___00B'), (('x61',), '00x61'), (('x6g',), 'x6g'), (('A','α'), 'A_00_u03b1')]:
            self.assertEqual(c.module_stem(parts, "P"), "P_" + expected)
        self.assertEqual(c.module_stem(("Foo",), "con-leche"), "con_x2dleche_Foo")
        self.bad(lambda: c.module_path(("M", 3)))
        self.bad(lambda: c.module_path(("M", "..")))

    def test_headers_nested_comments_and_flags(self):
        h = c.header(b"/- x /-y-/ -/ module\nprelude\npublic meta import M.A\nimport all M.B\n-- x\ndef f := 1")
        self.assertEqual(h["imports"], (("M","A"),("M","B")))
        self.assertEqual(c.header(b"import M\ndef x := 0")["imports"], (("Init",),("M",)))
        for bad in [b"module\npublic import all M", b"meta import M", b"module\nimport M.\n", "module\nimport M.α\n".encode(), b"/-bad"]:
            self.bad(lambda bad=bad: c.header(bad))

    def test_unresolved_capability(self):
        cat = c.Catalog("4.35.0", {"p": package()}, [])
        for caps in [{}, {"p":None}, {"p":0}, {"p":True,"extra":False}]:
            self.bad(lambda caps=caps: c.artifact_registry(cat, [("p","module","M")], caps))

    def test_source_membership_and_pin_failure(self):
        p = package()
        p["sources"]["M.lean"] += b"-- changed"
        self.bad(lambda: c.Catalog("4.35.0", {"p":p}, []))

    def test_library_collection_does_not_cross_foreign_edge(self):
        config = b'name="P"\n[[lean_lib]]\nname="L"\nroots=["A"]\n[[lean_lib]]\nname="Other"\nroots=["B"]\n'
        sources = {"A.lean":b"module\nprelude\nimport B\n", "A/C.lean":b"module\nprelude\n", "B.lean":b"module\nprelude\nimport A.C\n"}
        row = {"root":"stage/P","config":config,"inventory":{"lakefile.toml":c.sha256(config),**{p:c.sha256(b) for p,b in sources.items()}},"sources":sources}
        cat = c.Catalog("4.35.0", {"p":row}, [])
        self.assertIn(("p",("A","C")),cat.transitive(("p",("A",))))
        self.assertEqual(cat.local_library_modules(("p",("L",))),{("p",("A",))})

    def test_missing_and_shadowed_glob_context_rejected(self):
        for config in [b'name="P"\n[[lean_lib]]\nname="M"\nroots=["M","Missing"]\n', b'name="P"\n[[lean_lib]]\nname="Old"\nroots=["M"]\nglobs=["M.*"]\n[[lean_lib]]\nname="New"\nroots=["M.Dep"]\n']:
            row=package();row['config']=config;row['inventory']['lakefile.toml']=c.sha256(config)
            cat=c.Catalog("4.35.0",{"p":row},[])
            lib=("M",) if b'Missing' in config else ("Old",)
            self.bad(lambda:cat.library_roots(("p",lib)))

    def test_unselected_configuration_cannot_expand_outputs(self):
        for config in [b'name="P"\nmoreLeanArgs=["--root=elsewhere"]\n[[lean_lib]]\nname="M"\n', b'name="P"\n[leanOptions]\n"compiler.postponeCompile"=true\n[[lean_lib]]\nname="M"\n', b'name="P"\n[[lean_lib]]\nname="M"\nroots="M"\n', b'name="P"\nprecompileModules=true\n[[lean_lib]]\nname="M"\nprecompileImports=0\n']:
            row=package();row['config']=config;row['inventory']['lakefile.toml']=c.sha256(config)
            self.bad(lambda:c.Catalog("4.35.0",{"p":row},[]))
        p = package(); p["sources"].pop("M/Dep.lean")
        self.bad(lambda: c.Catalog("4.35.0", {"p":p}, []))

    def test_cold_build_and_freshness(self):
        fx = fixture()
        result = self.run_transition(fx)
        self.assertTrue(result["pure_transition_valid"])
        self.assertFalse(result["runtime_acceptance"])
        cat, model, _, after, _, payloads = fx
        later = copy.deepcopy(after)
        for path, spec in model["artifacts"].items():
            if spec.kind == "hash":
                later[path]["mtime_ns"] += 5; later[path]["ctime_ns"] += 5
        self.run_transition((cat,model,after,later,payloads,payloads), "freshness")

    def test_freshness_creates_only_missing_recognized_sidecar(self):
        cat, model, _, complete, _, payloads = fixture()
        sidecar = next(p for p,s in model["artifacts"].items() if s.kind == "hash")
        before = copy.deepcopy(complete);before.pop(sidecar)
        before_bytes = dict(payloads);before_bytes.pop(sidecar)
        result = self.run_transition((cat,model,before,complete,before_bytes,payloads), "freshness")
        self.assertEqual(result["new_files"],[sidecar])
        self.assertFalse(result["runtime_acceptance"])
        target = model["artifacts"][sidecar].target
        absent_target = copy.deepcopy(before);absent_target.pop(target)
        absent_bytes = dict(before_bytes);absent_bytes.pop(target)
        self.bad(lambda:self.run_transition((cat,model,absent_target,complete,absent_bytes,payloads), "freshness"))
        # Neither a forged new sidecar nor a missing final sidecar is permitted.
        forged = dict(payloads);forged[sidecar]=b"0000000000000000"
        forged_nodes = observation(forged,before)
        self.bad(lambda:self.run_transition((cat,model,before,forged_nodes,before_bytes,forged), "freshness"))
        self.bad(lambda:self.run_transition((cat,model,before,before,before_bytes,before_bytes), "freshness"))

    def test_capability_true_bitcode_but_only_c_objects(self):
        fx = fixture(True, executable=True)
        paths = fx[1]["artifacts"]
        self.assertTrue(any(p.endswith(".bc") for p in paths))
        self.assertTrue(any(p.endswith(".c.o.export") for p in paths))
        self.assertFalse(any(p.endswith((".bc.o", ".c.o.noexport")) for p in paths))
        self.run_transition(fx)

    def test_plugin_and_library_path_distinction(self):
        p = package("Kraken", "KrakenTactics", plugin=True)
        cfg = b'name="Q"\n[[lean_lib]]\nname="Q"\n'
        source = b"module\nprelude\nimport KrakenTactics\ndef q := 1\n"
        q = {"root":"stage/Q","config":cfg,"inventory":{"lakefile.toml":c.sha256(cfg),"Q.lean":c.sha256(source)},"sources":{"Q.lean":source}}
        cat = c.Catalog("4.37.0-nightly-2026-10-20", {"k":p,"q":q}, [])
        model = c.artifact_registry(cat, [("q","module","Q")], {"k":False,"q":False})
        self.assertIn("stage/Kraken/.lake/build/lib/libKraken_KrakenTactics.so", model["artifacts"])
        self.assertIn("stage/Kraken/.lake/build/lib/lean/Kraken_KrakenTactics_Dep.so", model["artifacts"])
        self.assertFalse(any(p.endswith((".a", ".ltar", "-1.so")) for p in model["artifacts"]))

    def test_harvest_empty_logs_and_freshness_lock(self):
        fx = fixture(conagua=True)
        self.run_transition(fx, conagua=True)
        cat, model, _, after, _, payloads = fx
        later = copy.deepcopy(after)
        lock = "stage/ConAgua/.lake/scripts-lake.lock"
        later[lock]["mtime_ns"] += 1; later[lock]["ctime_ns"] += 1
        self.run_transition((cat,model,after,later,payloads,payloads), "freshness", True)
        store = next(p for p in payloads if "/logs/" in p)
        badpayloads = dict(payloads); badpayloads[store] = b'{"module":"ConAgua","log":[]}'
        badnodes = observation(badpayloads, after)
        self.bad(lambda: self.run_transition((cat,model,fx[2],badnodes,fx[4],badpayloads), conagua=True))

    def test_reject_unknown_paths_and_empty_dirs(self):
        for suffix in [".lake/config/lakefile.olean", ".lake/build/ir/M.ltar", ".lake/build/ir/M.c.hash.hash", "_tmp/lake-cache-v2/outputs", ".git/new-object"]:
            cat, model, before, after, bb, ab = fixture()
            ab = dict(ab); ab["stage/P/" + suffix] = b"unexpected"
            after = observation(ab,before)
            self.bad(lambda: self.run_transition((cat,model,before,after,bb,ab)))
        fx = list(fixture()); empty = copy.deepcopy(fx[3]["stage/P"]); empty["ino"] += 10000
        fx[3]["stage/P/.lake/build/unused"] = empty
        self.bad(lambda: self.run_transition(fx))

    def test_freshness_rejects_content_and_identity_change(self):
        cat, model, _, after, _, ab = fixture()
        for path in ["control/frozen.json", "stage/P/.git/HEAD", "stage/P/M.lean", next(p for p,s in model["artifacts"].items() if s.kind=="artifact")]:
            later = copy.deepcopy(after); later[path]["ino"] += 10000
            self.bad(lambda: self.run_transition((cat,model,after,later,ab,ab), "freshness"))
        path = next(p for p,s in model["artifacts"].items() if s.kind=="hash")
        later = copy.deepcopy(after); later[path]["ino"] += 10000
        self.bad(lambda: self.run_transition((cat,model,after,later,ab,ab), "freshness"))

    def test_sidecar_and_descriptor_corruption(self):
        for kind in ["hash", "module_trace", "native_trace"]:
            cat, model, before, _, bb, ab = fixture(executable=True)
            path = next(p for p,s in model["artifacts"].items() if s.kind==kind)
            ab = dict(ab)
            if kind == "hash":ab[path] = b"0000000000000000"
            else:
                row = json.loads(ab[path]); row["outputs"] = "0000000000000000.o"; ab[path] = json.dumps(row).encode()
            self.bad(lambda: self.run_transition((cat,model,before,observation(ab,before),bb,ab)))

    def test_trace_schema_and_type_failures(self):
        row = json.loads(trace(None))
        for key,value in [("synthetic",True),("synthetic",0),("depHash",False),("inputs",[["x",0]]),("outputs",[])]:
            bad = dict(row);bad[key]=value
            if key == "outputs":
                continue  # Generic metadata permits arbitrary output JSON; the facet checker binds it.
            self.bad(lambda: c.validate_trace(json.dumps(bad).encode()))
        self.bad(lambda:c.strict_json(b'{"a":1,"a":2}'))
        self.bad(lambda:c.strict_json(b'{"a":NaN}'))
        self.bad(lambda:c.strict_json(b'{"a":1e999}'))

    def test_forged_registry_and_missing_source_frame(self):
        fx = list(fixture()); fx[1] = copy.deepcopy(fx[1])
        path = next(iter(fx[1]["artifacts"])); fx[1]["artifacts"].pop(path)
        self.bad(lambda:self.run_transition(fx))
        fx = list(fixture()); fx[2].pop("stage/P/M.lean"); fx[4].pop("stage/P/M.lean")
        self.bad(lambda:self.run_transition(fx))

    def test_path_stat_hardlink_and_bool_rejections(self):
        for path in ["/absolute","a/../b","a//b","a/./b","a\\b","a\x00b"]:
            self.bad(lambda path=path:c.relpath(path))
        for key,value in [("ino",True),("nlink",2),("kind","symlink"),("mode",0o4755)]:
            fx = list(fixture()); p="stage/P/M.lean"; fx[2][p][key]=value
            self.bad(lambda:self.run_transition(fx))


if __name__ == "__main__":
    unittest.main()
