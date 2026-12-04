"""Pure source-derived fixtures. Real I/O, processes, locks and registry blocked."""
import sys
sys.dont_write_bytecode = True
import ast
import copy
import hashlib
import json
from pathlib import Path
import types
import unittest
from unittest.mock import patch
import subprocess
import fcntl
import io
import os

BASE = Path(__file__).resolve().parent


def load(name, expected=None):
    path = BASE / (name + ".py"); raw = path.read_bytes()
    if expected is not None and hashlib.sha256(raw).hexdigest() != expected:
        raise RuntimeError("frozen dependency changed: " + name)
    mod = types.ModuleType(name); mod.__file__ = str(path); sys.modules[name] = mod
    exec(compile(raw, str(path), "exec"), mod.__dict__)
    return mod


C = load("native_helper_artifact_contract_v2", "18bfac8d55c5d6bcacc35a387d743f16f82f7c84addf5a4995002d4fee081133")
R = load("native_helper_context_resolution_v1", "9cff444b94d77333f00a90c98e2c7f4a0358ce8679a6367f3a9150b63f1f485e")
H = load("native_helper_semantics_core_v2", "072ce3a995bcf0052df53a2e155a6cee70242ce0609eb04084cec14a1f1b108b")
S = load("native_helper_setup_trace_semantics_v3")
vraw = (BASE / "test_native_helper_artifact_contract_independent_v2.py").read_bytes()
if hashlib.sha256(vraw).hexdigest() != "49101e4668f2c823294020bb5b0d0d8c81a6eb04abf42cb0b4782bb12b212747":
    raise RuntimeError("independent source vectors changed")
VECTORS = next(ast.literal_eval(node.value) for node in ast.parse(vraw).body
               if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "VECTORS" for t in node.targets))


def package(config, sources, root="STAGED/p"):
    cfg = config.encode(); files = {k: v.encode() for k, v in sources.items()}
    return {"root": root, "config": cfg, "sources": files,
            "inventory": {"lakefile.toml": hashlib.sha256(cfg).hexdigest(),
                          **{k: hashlib.sha256(v).hexdigest() for k, v in files.items()}}}


CONFIG = 'name="Pkg"\n[[lean_lib]]\nname="A"\n'
ROOT = ("p", ("A", "Root"))
LEAF = ("p", ("A", "Leaf"))
SIMPLE = {"A/Root.lean": "module\nprelude\nimport A.Leaf\n", "A/Leaf.lean": "module\nprelude\n"}


def facts(version="4.35.0"):
    return S.ToolFacts(S.COMMITS[version], "4.35.0" if version == "4.35.0" else "4.37.0", "x86_64-unknown-linux-gnu")


def make(sources=None, config=CONFIG, targets=None, caps=False, version="4.35.0", tools=True):
    sources = SIMPLE if sources is None else sources
    inputs = {"p": package(config, sources)}
    targets = targets or [("p", "module", "A.Root")]
    roots = {"p": "/hypothetical/p"}
    first = S.Semantics(version, inputs, targets, roots)
    # Fixture bytes only, constructed directly at known source-derived paths.
    # No artifact registry or installed/compiler-produced files are consulted.
    artifacts = {}
    for key, mod in first.modules.items():
        exts = ["olean", "ilean", "c", "c.o.export"]
        if mod.header.is_module: exts += ["olean.server", "olean.private", "ir.sig", "ir"]
        if caps is True: exts += ["bc"]
        for ext in exts: artifacts[first.artifact_path(key, ext)] = b"a"
    for pkg, kind, name in targets:
        if kind == "executable": artifacts[roots[pkg] + "/.lake/build/bin/" + name] = b"a"
    obj = S.Semantics(version, inputs, targets, roots, artifacts,
                      facts(version) if tools else None, None if caps is None else {"p": caps})
    return obj, inputs, artifacts


# Independent structural oracle uses the previously frozen, separately checked
# V2 byte/mix functions, never the new Trace operations or derive_trace.
def leaf(caption, h): return (caption, h, [])
def fold(caption, children):
    value = 1723
    for child in children: value = C.mix64(value, child[1])
    return (caption, value, children)
def ps(text): return int(C.lake_hash(text.encode()), 16)
def serial(node):
    return [[c[0], serial(c) if c[2] else f"{c[1]:016x}"] for c in node[2]]
def string_array(values):
    value = 1723
    for text in values: value = C.mix64(value, ps(text))
    return value
def pure_name(parts):
    value = 1723
    for text in parts: value = C.mix64(value, C.lean_byte_hash(text.encode()))
    return C.mix64(1723, value)


def manual_module_trace(version="4.35.0"):
    nil = 1723
    olean = int("6ccb214a796350f7", 16)
    import_art = C.mix64(nil, olean)
    imp = fold("imports", [leaf("A.Leaf transitive imports (public)", nil), leaf("A.Leaf:importArts", import_art)])
    extra = fold("Pkg/A:extraDep", [leaf("@Pkg:extraDep", nil)])
    deps = fold("deps", [extra, imp])
    libs = fold("libs", [leaf(n, nil) for n in ("import dynlibs", "package external libraries", "module dynlibs", "module plugins")])
    f = facts(version)
    lean = leaf("Lean " + f.version_core + ", commit " + f.githash, ps(f.githash))
    name = pure_name(("A", "Root"))
    option = C.mix64(nil, C.mix64(C.lean_byte_hash(b"Pkg"), 13))
    children = [deps, libs, lean,
                leaf("/hypothetical/p/./././A/Root.lean", int(C.lake_hash(SIMPLE["A/Root.lean"].encode(), True), 16)),
                leaf("options", nil), leaf("isModule: true", C.mix64(nil, 11)),
                leaf("Module.name: A.Root", name), leaf("Package.id?: (some Pkg)", option), leaf("Module.leanArgs: #[]", nil)]
    result = fold("A.Root", children)
    outputs = {"m": True, "o": ["6ccb214a796350f7." + e for e in ("olean", "olean.server", "olean.private")],
               "i": "6ccb214a796350f7.ilean", "c": "6ccb214a796350f7.c",
               "rs": "6ccb214a796350f7.ir.sig", "r": "6ccb214a796350f7.ir"}
    return {"schemaVersion": "2025-09-10", "depHash": f"{result[1]:016x}", "inputs": serial(result),
            "outputs": outputs, "log": [], "synthetic": False}


def encoded(value): return json.dumps(value, separators=(",", ":"), ensure_ascii=False).encode()


class PureTests(unittest.TestCase):
    def setUp(self):
        self.patches = []
        for target in ("subprocess.Popen", "subprocess.run", "subprocess.call", "subprocess.check_call",
                       "subprocess.check_output", "os.system", "os.fork", "os.forkpty", "os.posix_spawn",
                       "os.posix_spawnp", "os.kill", "os.waitpid", "fcntl.flock", "fcntl.lockf",
                       "builtins.open", "io.open", "os.open", "os.stat", "os.lstat", "os.scandir",
                       "os.listdir", "os.walk", "os.readlink"):
            p = patch(target, side_effect=AssertionError("forbidden real operation: " + target)); p.start(); self.patches.append(p)
        p = patch.object(C, "artifact_registry", side_effect=AssertionError("registry prohibited")); p.start(); self.patches.append(p)
        self.addCleanup(lambda: [p.stop() for p in reversed(self.patches)])

    def rejects(self, fn):
        with self.assertRaises((H.SemanticError, R.ContextError, C.ContractError, ValueError, TypeError)):
            fn()

    def test_23_preserved_independent_byte_hash_vectors(self):
        self.assertEqual(len(VECTORS), 23)
        for raw, runtime, binary, text in VECTORS:
            data = bytes.fromhex(raw)
            self.assertEqual(f"{H.runtime_bytes_hash(data):016x}", runtime)
            self.assertEqual(f"{H.file_hash(data):016x}", binary)
            if text == "invalid": self.rejects(lambda: H.file_hash(data, True))
            elif text: self.assertEqual(f"{H.file_hash(data, True):016x}", text)

    def test_typed_hash_outer_mix_and_array_dictionary(self):
        self.assertEqual(H.pure_string("a"), 0x6ccb214a796350f7)
        self.assertEqual(H.pure_string_array(()), 1723)
        self.assertEqual(H.pure_string_array(("a",)), C.mix64(1723, 0x6ccb214a796350f7))
        self.assertEqual(H.pure_name(("a",)), C.mix64(1723, 0x6ccb214a796350f7))
        self.assertEqual(H.pure_name(()), C.mix64(1723, 1723))
        self.assertEqual(H.pure_bool(True), C.mix64(1723, 11))
        self.assertEqual(H.pure_bool(False), C.mix64(1723, 13))
        self.assertEqual(H.pure_option_string(None), C.mix64(1723, 11))
        self.assertEqual(H.pure_option_string("a"), C.mix64(1723, C.mix64(0xdce594566b8c31f5, 13)))
        self.assertEqual(H.raw_name_hash((1 << 64,)), C.mix64(1723, 17))
        # Two numerals have the same cached hash by the source's large-Nat
        # fallback, so quickCmp must use its structural tie-break, not equality.
        self.assertEqual(H.raw_name_hash(("a", 1 << 64)), H.raw_name_hash(("a", 17)))
        self.assertEqual(H.name_quick_cmp(("a", 1 << 64), ("a", 17)), 1)
        self.rejects(lambda: H.pure_bool(1)); self.rejects(lambda: H.raw_name_hash((False,)))

    def test_header_flags_and_both_exported_init_records(self):
        h = H.parse_header(b"module\nimport A\npublic meta import B\nimport all C\n")
        self.assertEqual([(i.name, i.exported, i.meta, i.all) for i in h.imports], [
            (("Init",),True,False,False), (("Init",),True,True,False),
            (("A",),False,False,False), (("B",),True,True,False), (("C",),False,False,True)])
        legacy = H.parse_header(b"prelude\nimport A\n")
        self.assertFalse(legacy.is_module); self.assertTrue(legacy.imports[0].exported)

    def test_header_nested_comments_docs_and_rejected_grammar(self):
        h = H.parse_header(b"/- a /- b -/ c -/\nmodule\nprelude\n/-! doc -/\nimport Hidden\n")
        self.assertTrue(h.is_module); self.assertFalse(h.imports)
        for raw in [b"module\t\n", b"moduleX\n", b"import A.\n", "import «A»\n".encode(), b"meta import A\n"]:
            self.rejects(lambda raw=raw: H.parse_header(raw))

    def test_header_vt_ff_are_rejected_not_scanned_as_whitespace(self):
        for bad in ("\v","\f"):
            for text in (bad+"module\nprelude\nimport A.Leaf\n",
                         "module"+bad+"prelude\nimport A.Leaf\n",
                         "module\nprelude\nimport"+bad+"A.Leaf\n",
                         "module\nprelude\nimport A.Leaf"+bad+"import A.Other\n"):
                self.rejects(lambda text=text:H.parse_header(text.encode()))
                sources={"A/Root.lean":text,"A/Leaf.lean":"module\nprelude\n", "A/Other.lean":"module\nprelude\n"}
                self.rejects(lambda sources=sources:make(sources))
            # Comments consume arbitrary body characters before whitespace resumes.
            for text in ("/- x"+bad+"y -/\nmodule\nprelude\n", "-- x"+bad+"y\nmodule\nprelude\n"):
                self.assertTrue(H.parse_header(text.encode()).is_module)

    def test_immediate_slash_comment_body_is_rejected(self):
        # Exact fast whitespace skips the body-initial slash, so its first
        # close ends the comment and leaves '-/' before the module keyword.
        # Generic nesting (old core/catalog) instead consumed both closes.
        text="/-/-x-/ -/\nmodule\nprelude\nimport A.Leaf\n"
        self.rejects(lambda:H.parse_header(text.encode()))
        self.rejects(lambda:make({"A/Root.lean":text,"A/Leaf.lean":"module\nprelude\n"}))
        self.assertTrue(H.parse_header(b"/- x /- nested -/ y -/\nmodule\nprelude\n").is_module)

    def test_empty_groups_grouping_and_clear_are_significant(self):
        a, b, c = H.nil("a"), H.nil("b"), H.nil("c")
        left, right = a.mix(b).mix(c), a.mix(b.mix(c))
        self.assertNotEqual(left.hash, right.hash)
        self.assertEqual(left.clear().hash, left.hash)
        self.assertEqual(left.clear().inputs, ())
        self.assertEqual(left.serialized_inputs(), [["b","00000000000006bb"],["c","00000000000006bb"]])

    def test_options_name_hash_order_not_insertion_or_lexical(self):
        options = {"relaxedAutoImplicit": False, "autoImplicit": True, "z": 3, "a": "x\"y"}
        trace = H.options_trace(options)
        order = sorted(options, key=lambda n: C.mix64(1723, C.lean_byte_hash(n.encode())))
        def val(v): return "true" if v is True else "false" if v is False else str(v) if type(v) is int else '"'+v+'"'
        expected = ["-D"+n+"="+val(options[n]) for n in order]
        self.assertEqual([c.caption for c in trace.inputs], expected)
        self.assertNotEqual(order, sorted(options))
        self.rejects(lambda: H.options_trace({"a": -1})); self.rejects(lambda: H.options_trace({"a": 0.5}))

    def test_exact_setup_and_omitted_optionals(self):
        obj, _, _ = make()
        prefix = "/hypothetical/p/./.lake/build/lib/lean/A/Leaf."
        expected = {"name":"A.Root","package":"Pkg","isModule":True,
                    "importArts":{"A.Leaf":[[prefix+"olean",prefix+"olean.server"],[prefix+"ir.sig",prefix+"ir"]]},
                    "dynlibs":[],"plugins":[],"options":{}}
        self.assertEqual(obj.derive_setup(ROOT), expected)
        self.assertTrue(obj.check_setup(ROOT, encoded(expected))["setup_semantics_match"])
        for key,value in [("imports",None),("extra",False),("isModule",1),("plugins",["arbitrary.so"])]:
            altered=copy.deepcopy(expected);altered[key]=value
            self.rejects(lambda altered=altered:obj.check_setup(ROOT,encoded(altered)))
        self.rejects(lambda:obj.check_setup(ROOT,b'{"name":"A.Root","name":"A.Root"}'))

    def test_setup_all_then_meta_independent_visited_dimensions(self):
        sources={"A/Root.lean":"module\nprelude\nimport all A.Left\nmeta import A.Right\n",
                 "A/Left.lean":"module\nprelude\nimport all A.Shared\n",
                 "A/Right.lean":"module\nprelude\npublic import A.Shared\n",
                 "A/Shared.lean":"module\nprelude\nimport A.Hidden\n",
                 "A/Hidden.lean":"module\nprelude\nimport A.Deep\n",
                 "A/Deep.lean":"module\nprelude\n"}
        obj,_,_=make(sources); arts=obj.derive_setup(ROOT)["importArts"]
        self.assertEqual(len(arts["A.Shared"][0]),3)
        self.assertEqual(len(arts["A.Hidden"][0]),2)
        self.assertIn("A.Deep",arts)
        sources["A/Root.lean"]="module\nprelude\nimport all A.Left\n"
        without,_,_=make(sources)
        self.assertNotIn("A.Deep",without.derive_setup(ROOT)["importArts"])

    def test_direct_all_import_is_not_demoted(self):
        sources=dict(SIMPLE);sources["A/Root.lean"]="module\nprelude\nimport all A.Leaf\nimport A.Leaf\n"
        obj,_,_=make(sources)
        self.assertEqual(len(obj.derive_setup(ROOT)["importArts"]["A.Leaf"][0]),3)

    def test_legacy_import_requests_private_paths(self):
        sources=dict(SIMPLE);sources["A/Root.lean"]="prelude\nimport A.Leaf\n"
        obj,_,_=make(sources)
        self.assertFalse(obj.derive_setup(ROOT)["isModule"])
        self.assertEqual(len(obj.derive_setup(ROOT)["importArts"]["A.Leaf"][0]),3)

    def test_module_root_does_not_inherit_legacy_child_nonmodule(self):
        sources={"A/Root.lean":"module\nprelude\nimport A.Child\n",
                 "A/Child.lean":"prelude\nimport A.Leaf\n", "A/Leaf.lean":"module\nprelude\n"}
        for version in S.COMMITS:
            obj,_,_=make(sources,version=version)
            self.assertEqual(len(obj.derive_setup(ROOT)["importArts"]["A.Leaf"][0]),2)

    def test_legacy_root_preserves_nonmodule_through_module_child(self):
        sources={"A/Root.lean":"prelude\nimport A.Child\n",
                 "A/Child.lean":"module\nprelude\nimport A.Leaf\n", "A/Leaf.lean":"module\nprelude\n"}
        for version in S.COMMITS:
            obj,_,_=make(sources,version=version)
            self.assertEqual(len(obj.derive_setup(ROOT)["importArts"]["A.Leaf"][0]),3)

    def test_pure_value_rendering_and_bare_caption_rejection(self):
        for kind,value,label,expected in [
            ("Bool",True,"isModule","isModule: true"),
            ("Bool",False,"isModule","isModule: false"),
            ("Name",("A","Root"),"Module.name","Module.name: A.Root"),
            ("Option String","Pkg","Package.id?","Package.id?: (some Pkg)"),
            ("Option String",None,"Package.id?","Package.id?: none"),
            ("Option String","a b","x","x: (some (a b))"),
            ("Option String","[a b]","x","x: (some [a b])"),
            ("Option String","a\v b","x","x: (some (a\v b))"),
            ("Option String","a\vb","x","x: (some a\vb)"),
            ("Array String",(),"Module.leanArgs","Module.leanArgs: #[]"),
            ("Array String",("a b",'"q"',""),"x",'x: #[a b, "q", ]')]:
            self.assertEqual(S.pure_value_trace(kind,value,label).caption,expected)
        obj,_,_=make()
        for index in (5,6,7,8):
            raw=manual_module_trace(); raw["inputs"][index][0]=raw["inputs"][index][0].split(": ",1)[0]
            self.rejects(lambda raw=raw:obj.check_trace("module",ROOT,encoded(raw)))

    def test_one_toolchain_cannot_have_mixed_package_capabilities(self):
        inputs={"p":package('name="P"\n[[lean_lib]]\nname="A"\n',{"A.lean":"module\nprelude\nimport B\n"},"stage/p"),
                "q":package('name="Q"\n[[lean_lib]]\nname="B"\n',{"B.lean":"module\nprelude\n"},"stage/p/.lake/packages/Q")}
        roots={"p":"/hypothetical/p","q":"/hypothetical/p/.lake/packages/Q"}
        for version in S.COMMITS:
            for cap in (False,True):
                S.Semantics(version,inputs,[("p","module","A")],roots,capabilities={"p":cap,"q":cap})
            self.rejects(lambda:S.Semantics(version,inputs,[("p","module","A")],roots,capabilities={"p":True,"q":False}))

    def test_independent_full_module_trace_both_versions(self):
        for version in S.COMMITS:
            obj,_,_=make(version=version)
            result=obj.check_trace("module",ROOT,encoded(manual_module_trace(version)))
            self.assertTrue(result["dependency_trace_semantics_match"])
            self.assertFalse(result["runtime_acceptance"])

    def test_import_duplicate_changes_ordered_dependency_hash(self):
        one,_,_=make()
        sources=dict(SIMPLE);sources["A/Root.lean"] += "import A.Leaf\n"
        two,_,_=make(sources)
        self.assertEqual(one.derive_setup(ROOT),two.derive_setup(ROOT))
        self.assertNotEqual(one._import_info(ROOT)[0].hash,two._import_info(ROOT)[0].hash)

    def test_changed_transitive_artifact_invalidates_root_hash(self):
        obj,inputs,artifacts=make()
        artifacts[obj.artifact_path(LEAF,"olean")]=b"different"
        changed=S.Semantics("4.35.0",inputs,[("p","module","A.Root")],dict(obj.roots),artifacts,facts(),{"p":False})
        self.rejects(lambda:changed.check_trace("module",ROOT,encoded(manual_module_trace())))

    def test_inputs_and_dephash_both_checked(self):
        obj,_,_=make(); trace=manual_module_trace()
        for edit in [lambda x:x.update(depHash="0000000000000000"),
                     lambda x:x["inputs"].reverse(),
                     lambda x:x["inputs"][0][1][0].__setitem__(0,"invented caption"),
                     lambda x:x.update(synthetic=True),lambda x:x.update(outputs={}),
                     lambda x:x["outputs"].update(m=1),lambda x:x.update(unexpected=True)]:
            altered=copy.deepcopy(trace);edit(altered)
            self.rejects(lambda altered=altered:obj.check_trace("module",ROOT,encoded(altered)))

    def test_capability_unresolved_and_both_explicit_shapes(self):
        unresolved,_,_=make(caps=None)
        self.rejects(lambda:unresolved.check_trace("module",ROOT,encoded(manual_module_trace())))
        yes,_,_=make(caps=True); trace=manual_module_trace();trace["outputs"]["b"]="6ccb214a796350f7.bc"
        self.assertTrue(yes.check_trace("module",ROOT,encoded(trace))["output_descriptors_match_owned_bytes"])
        no,_,_=make(caps=False)
        self.rejects(lambda:no.check_trace("module",ROOT,encoded(trace)))
        self.rejects(lambda:make(caps=0))

    def test_tool_values_cannot_be_defaulted(self):
        obj,_,_=make(tools=False)
        self.assertEqual(obj.derive_setup(ROOT)["plugins"],[])
        self.rejects(lambda:obj.derive_trace("module",ROOT))
        self.rejects(lambda:S.ToolFacts("wrong","4.35.0","x86_64-linux-gnu").check("4.35.0"))

    def test_independent_native_object_tree(self):
        obj,_,_=make(); f=facts(); a=0x6ccb214a796350f7
        lean=leaf("Lean 4.35.0, commit "+f.githash,ps(f.githash))
        c=fold("A.Root:c",[leaf("/hypothetical/p/./.lake/build/ir/A/Root.c",a),lean])
        trace=fold("<nil>",[c,lean,leaf("traceArgs: #[-O3, -DNDEBUG, -DLEAN_EXPORTING]",string_array(("-O3","-DNDEBUG","-DLEAN_EXPORTING"))),leaf(f.target,ps(f.target))])
        raw={"schemaVersion":"2025-09-10","synthetic":False,"log":[],"depHash":f"{trace[1]:016x}",
             "inputs":serial(trace),"outputs":"6ccb214a796350f7.o"}
        self.assertTrue(obj.check_trace("object",ROOT,encoded(raw))["dependency_trace_semantics_match"])
        bare=copy.deepcopy(raw);bare["inputs"][2][0]="traceArgs"
        self.rejects(lambda:obj.check_trace("object",ROOT,encoded(bare)))
        raw["inputs"][2]=["traceArgs",f'{string_array(("-O3","-DNDEBUG")):016x}']
        self.rejects(lambda:obj.check_trace("object",ROOT,encoded(raw)))

    def test_executable_order_and_fixed_synthetic_context(self):
        config=CONFIG+'\n[[lean_exe]]\nname="e2e-l"\nroot="A.Main"\n'
        sources={"A/Main.lean":"module\nprelude\nimport A.Left\nimport A.Right\n",
                 "A/Left.lean":"module\nprelude\nimport A.Deep\n",
                 "A/Right.lean":"module\nprelude\nimport A.Deep\n", "A/Deep.lean":"module\nprelude\n"}
        obj,_,_=make(sources,config,[("p","executable","e2e-l")])
        trace=obj.derive_trace("executable",("p","e2e-l")); link=trace.inputs[0]
        captions=[t.caption for t in link.inputs[0].inputs]
        self.assertEqual(captions,["/hypothetical/p/./.lake/build/ir/A/"+n+".c.o.export" for n in ["Main","Deep","Left","Right"]])
        self.assertEqual(obj.modules["p",("A","Main")].extra_caption,"Pkg/«e2e-l»:extraDep")
        self.assertEqual(obj.derive_outputs("executable",("p","e2e-l")),"6ccb214a796350f7")
        # Independent literal-caption oracle for the complete native link tree.
        f=facts(); a=0x6ccb214a796350f7
        expected_objects=[leaf("/hypothetical/p/./.lake/build/ir/A/"+n+".c.o.export",a)
                          for n in ("Main","Deep","Left","Right")]
        expected_link=fold("A.Main:linkInfo",[fold("Module.moreLinkObjs",expected_objects),
                           leaf("Module.moreLinkLibs",1723),leaf("Module.moreLinkArgs: #[]",1723)])
        expected=fold("<nil>",[expected_link,leaf("LeanExe.exeOnlyLinkArgs: #[]",1723),
                      leaf("Lean 4.35.0, commit "+f.githash,ps(f.githash)),leaf(f.target,ps(f.target))])
        raw={"schemaVersion":"2025-09-10","synthetic":False,"log":[],"depHash":f"{expected[1]:016x}",
             "inputs":serial(expected),"outputs":"6ccb214a796350f7"}
        self.assertTrue(obj.check_trace("executable",("p","e2e-l"),encoded(raw))["dependency_trace_semantics_match"])
        for edit in (lambda x:x["inputs"][0][1][2].__setitem__(0,"Module.moreLinkArgs"),
                     lambda x:x["inputs"][1].__setitem__(0,"LeanExe.exeOnlyLinkArgs")):
            bad=copy.deepcopy(raw);edit(bad)
            self.rejects(lambda bad=bad:obj.check_trace("executable",("p","e2e-l"),encoded(bad)))


    def test_root_dots_and_realpath_dependency_display_are_distinct(self):
        inputs={"p":package('name="P"\n[[lean_lib]]\nname="A"\n',{"A.lean":"module\nprelude\nimport B\n"},"stage/p"),
                "q":package('name="Q"\n[[lean_lib]]\nname="B"\n',{"B.lean":"module\nprelude\n"},"stage/p/.lake/packages/Q")}
        obj=S.Semantics("4.35.0",inputs,[("p","module","A")],{"p":"/hypothetical/p","q":"/hypothetical/p/.lake/packages/Q"})
        self.assertEqual(obj.source_path(("p",("A",))),"/hypothetical/p/./././A.lean")
        self.assertEqual(obj.source_path(("q",("B",))),"/hypothetical/p/.lake/packages/Q/././B.lean")
        self.assertEqual(obj.derive_setup(("p",("A",)))["importArts"]["B"][0][0],
                         "/hypothetical/p/.lake/packages/Q/.lake/build/lib/lean/B.olean")
        setup=obj.derive_setup(("p",("A",)))
        setup["importArts"]["B"][0][0]="/hypothetical/p/.lake/packages/Q/./.lake/build/lib/lean/B.olean"
        self.rejects(lambda:obj.check_setup(("p",("A",)),encoded(setup)))

    def test_buffers_owned_and_logs_not_accepted_as_warnings(self):
        obj,inputs,artifacts=make(); before=obj.derive_trace("module",ROOT).hash
        inputs["p"]["sources"]["A/Root.lean"]=b"changed";artifacts.clear()
        self.assertEqual(obj.derive_trace("module",ROOT).hash,before)
        raw=manual_module_trace();raw["log"]=[{"level":"warning","message":"synthetic warning"}]
        result=obj.check_trace("module",ROOT,encoded(raw))
        self.assertFalse(result["warnings_accepted"]);self.assertEqual(result["log"],raw["log"])

    def test_unselected_precompiled_branch_and_context_collision_rejected(self):
        self.rejects(lambda:make(config=CONFIG.replace('name="A"','name="A"\nprecompileModules=true')))
        config=CONFIG+'\n[[lean_exe]]\nname="run"\nroot="A.Main"\n'
        sources={"A/Root.lean":"module\nprelude\nimport A.Main\n","A/Main.lean":"module\nprelude\n"}
        self.rejects(lambda:make(sources,config,[("p","module","A.Root"),("p","executable","run")]))


if __name__ == "__main__":
    unittest.main()
