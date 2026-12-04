"""Repository-only source-spec records, full input rehash, and finite source anchors.

Never imports acquisition scripts or accesses their recorded external source paths.
"""
import difflib
import hashlib
import json
import os
from pathlib import Path
import stat
import sys
from source_spec_model import GRAMMAR, RECORDS, ENUMS, EXPECTED_AXIOMS

OUT = Path(__file__).resolve().parent
CLOUD = OUT.parents[1]
REPO = CLOUD.parent.parent
def sha(raw): return hashlib.sha256(raw).hexdigest()
def gitid(kind, raw): return hashlib.sha1(kind.encode()+b' '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def read(p):
    assert p.resolve(strict=True) == p and stat.S_ISREG(p.lstat().st_mode)
    return p.read_bytes()
def write(p, obj):
    with p.open('x') as f: json.dump(obj, f, indent=2, sort_keys=True, ensure_ascii=False); f.write('\n')
def deny(event, args):
    if event in ('subprocess.Popen', 'os.system', 'os.fork', 'os.posix_spawn'):
        raise AssertionError('no native/subprocess execution in metadata preparation')
    if event in ('open', 'os.listdir', 'os.scandir') and args and isinstance(args[0], (str, bytes, os.PathLike)):
        p = Path(os.path.abspath(os.fsdecode(args[0])))
        assert p == REPO or REPO in p.parents, 'repository-only access: ' + str(p)
sys.addaudithook(deny)

inputs = {}
def pin(p, expected=None):
    b = read(p); digest = sha(b)
    if expected is not None: assert digest == expected, str(p)
    inputs[str(p.relative_to(REPO))] = {'sha256': digest, 'bytes': len(b)}
    return b

top = {
 'NATIVE_EXPLICIT_TARGET_WORKFLOW_DESIGN_V1.md': 'b4450677cae7230363dcdd00889c2ef37acc4215d5d482332ef415565724b12e',
 'native-explicit-target-workflow-design-v1.json': 'df26a4aaaacf3660f2f39cd2fa1edf5d2992b304f7ab504c09214b659e78853e',
 'NATIVE_EXPLICIT_TARGET_WORKFLOW_INDEPENDENT_DESIGN_REVIEW_V1.md': 'c1e647a740fb06afad555ea6d7194efb07b9f192a8b7b0e8aa86fc56bd7260fd',
 'native-explicit-target-workflow-independent-design-review-v1.json': 'c2e8b6a694639b72f3916b28c5769064631f311a05837df4cf1a5a20193a2e07',
 'native-explicit-target-workflow-root-design-review-v1.json': 'd7d9922000fcbf2881297fb3335eb851fb660a75934f37076765de8f46897993',
 'native-extra-tools-plan-v1.json': 'd153cf79c660dd1fda64bb1f202687279b0cfd458dd9898c0f7ddc5d2921873c',
}
for rel, expected in top.items(): pin(CLOUD / rel, expected)
manifests = {
 'evidence/native-explicit-header-census-v1/manifest.json': '279e3e6b81022dfcb16046ac5a1024123ff0617429c74032ce9cd2b110652eb1',
 'evidence/native-tool-observer-interface-v1/manifest.json': '24d68326794955187d947ebec345ae9e4b91e1dff964bbdb1b3f123ba2288fd6',
 'evidence/native-explicit-target-workflow-design-v1/manifest.json': 'b47ce7146cd963972698a46ccd9599b9e44764c7ccad136acae82da158688841',
}
manifest_counts = {}
for rel, expected in manifests.items():
    p = CLOUD / rel; m = json.loads(pin(p, expected)); count = 0
    for name, record in m['files'].items():
        b = pin(p.parent / name, record['sha256']); assert len(b) == record['bytes']; count += 1
    manifest_counts[rel] = count

acquisitions = []
for number in range(1, 7):
    p = OUT / f'selected-source-acquisition-v{number}.json'
    record = json.loads(pin(p)); acquisitions.append(record)
    for source, row in record['files'].items():
        b = pin(REPO / row['snapshot'], row['sha256']); assert len(b) == row['bytes']
    inv = Path(record['inventory']['path']); pin(inv, record['inventory']['sha256'])
    old = Path(record['prior_source_provenance']['path']); pin(old, record['prior_source_provenance']['sha256'])

git_checks = []
for record_name in ['git-cli-source-acquisition-v2.json', 'git-cli-helper-source-acquisition-v1.json']:
    r = json.loads(pin(OUT / record_name))
    commit = pin(OUT / 'git-selected-commit.txt', r['commit_raw_sha256'])
    assert gitid('commit', commit) == r['commit'] == 'c260aee449e6bda694d253413ba713249803b4cb'
    assert commit.splitlines()[0] == ('tree ' + r['root_tree']).encode()
    oid = r['root_tree']; path = []
    for tree in r['tree_chain']:
        raw = bytes.fromhex(tree['raw_hex']); assert gitid('tree', raw) == tree['oid'] == oid
        pos = 0; entries = []
        while pos < len(raw):
            end = raw.index(b'\0', pos); mode, name = raw[pos:end].decode().split(' ', 1)
            assert end + 21 <= len(raw)
            entries.append({'mode': mode, 'name': name, 'oid': raw[end+1:end+21].hex()}); pos = end + 21
        selected = tree['selected_entry']; assert entries.count(selected) == 1
        path.append(selected['name']); oid = selected['oid']
        assert selected['mode'] == ('100644' if len(path) == len(r['tree_chain']) else '40000')
    assert '/'.join(path) == r['file']['git_path']
    blob = pin(Path(r['file']['snapshot']), r['file']['sha256'])
    assert len(blob) == r['file']['bytes'] and gitid('blob', blob) == oid == r['file']['git_blob']
    git_checks.append({'record': record_name, 'path': '/'.join(path), 'commit_tree_blob_verified': True})

anchor_requests = {
 'selected-nightly/Init/Prelude.lean': [(3780,3792),(4888,4910),(5025,5063),(5128,5175)],
 'selected-nightly/Lean/Level.lean': [(90,122)],
 'selected-nightly/Lean/Expr.lean': [(18,25),(71,81),(209,216),(257,265),(298,470)],
 'selected-nightly/Lean/Data/KVMap.lean': [(18,33),(70,75)],
 'selected-nightly/Lean/Data/SMap.lean': [(95,118)],
 'selected-nightly/Lean/Declaration.lean': [(46,50),(91,146),(239,280),(306,359),(389,414),(429,470)],
 'selected-nightly/Lean/Util/FoldConsts.lean': [(18,56),(64,74)],
 'selected-nightly/Lean/Util/CollectAxioms.lean': [(29,74),(101,154)],
 'selected-nightly/Lean/Compiler/ImplementedByAttr.lean': [(40,71)],
 'selected-nightly/Lean/Compiler/ExternAttr.lean': [(19,41),(61,76),(106,134)],
 'selected-nightly/Lean/Compiler/CSimpAttr.lean': [(18,69)],
 'selected-nightly/Lean/Compiler/InitAttr.lean': [(32,78),(88,144)],
 'selected-nightly/Lean/Elab/ComputedFields.lean': [(57,76),(142,173),(195,207)],
 'selected-nightly/Lean/Elab/Command.lean': [(314,330),(540,552)],
 'selected-nightly/Lean/Elab/BuiltinEvalCommand.lean': [(179,209),(261,280)],
 'selected-nightly/Lean/Elab/Eval.lean': [(15,30)],
 'selected-nightly/Lean/LoadDynlib.lean': [(27,54),(56,118)],
 'selected-nightly/Init/Util.lean': [(84,176)],
 'selected-nightly/Lean/Shell.lean': [(193,241),(284,300),(316,433),(458,472),(488,554)],
 'selected-nightly/Lean/Elab/Frontend.lean': [(270,314),(354,415)],
 'selected-nightly/Lean/Util/Trace.lean': [(176,215)],
 'selected-nightly/Lean/Util/Profile.lean': [(14,26)],
 'selected-nightly/Lean/Util/ProfilerServer.lean': [(24,65)],
 'selected-git/src/shell/lean.cpp': [(1,15)],
 'selected-git/src/util/shell.cpp': [(157,207),(284,365)],
}
anchors = []
def anchor(p, first, last):
    raw = pin(p); lines = raw.splitlines(keepends=True)
    last = min(last, len(lines)); assert 1 <= first <= last
    text = b''.join(lines[first-1:last])
    anchors.append({'path': str(p.relative_to(REPO)), 'source_sha256': sha(raw),
                    'first_line': first, 'last_line': last, 'span_sha256': sha(text), 'text': text.decode()})
for rel, spans in anchor_requests.items():
    for first, last in spans: anchor(OUT / rel, first, last)
env = CLOUD / 'evidence/native-tool-observer-interface-v1/sources/conagua/Lean/Environment.lean'
for first,last in [(76,81),(593,615),(985,1005),(2473,2565),(2715,2755),(3154,3187)]: anchor(env,first,last)

census = CLOUD / 'evidence/native-explicit-header-census-v1/sources'
main_paths = [census / 'conleche/ConLeche/MainTheorem.lean', census / 'conagua/vendor/con-leche/ConLeche/MainTheorem.lean']
main_raw = [pin(p,'92929b2954450df89c868ece10a7d66b14c8b50582cf69108dc0e1d7b56e689b') for p in main_paths]
assert main_raw[0] == main_raw[1]
for p in main_paths:
    anchor(p,96,101); anchor(p,109,119)
changed = []
for mod in ['Kernel/Expr','Kernel/Name','Verify/Cached/DiscC3','Verify/Cached/KnotC','Verify/Cached/ParInstall']:
    a=census/'conleche/ConLeche'/f'{mod}.lean'; b=census/'conagua/vendor/con-leche/ConLeche'/f'{mod}.lean'
    ar=pin(a);br=pin(b);assert ar!=br
    changed.append({'module':'ConLeche.'+mod.replace('/','.'),
      'standalone':{'path':str(a.relative_to(REPO)),'sha256':sha(ar)},
      'nightly':{'path':str(b.relative_to(REPO)),'sha256':sha(br)},
      'unified_diff':''.join(difflib.unified_diff(ar.decode().splitlines(keepends=True),br.decode().splitlines(keepends=True),fromfile='standalone',tofile='nightly'))})
ptr=census/'conagua/vendor/con-leche/ConLeche/Util/PtrEq.lean';ptrraw=pin(ptr)
anchor(ptr,1,len(ptrraw.splitlines()))

alias = OUT/'NativeExplicitAuditV1.lean'; aliasraw=pin(alias); aliastext=aliasraw.decode()
imports=[l[7:]for l in aliastext.splitlines()if l.startswith('import ')]
assert len(imports)==11 and not any(l.strip()=='module'for l in aliastext.splitlines())
assert '@ConLeche.model_exists.{w} V inst pins ds env accepted' in aliastext
assert '@ConLeche.no_False_declaration.{w} V inst pins chunks h' in aliastext
assert not any(l.lstrip().startswith(('run_cmd','#eval','#print')) for l in aliastext.splitlines())

write(OUT/'structural-grammar-v1.json', {'schema':'native_explicit_raw_constructor_grammar_v1',
 'representation':'tagged arrays and exact-key records; integer values are canonical ASCII strings',
 'types':GRAMMAR,'record_types':sorted(RECORDS),'enum_types':sorted(ENUMS),
 'transport_record_validator_implemented':False,'actual_acceptance':False,'full_port_complete':False})
write(OUT/'source-anchors.json', {'schema':'native_explicit_audit_source_anchors_v1','anchors':anchors,
 'anchor_count':len(anchors),'source_facts_only':True,'compiled_provider_authenticated':False})
write(OUT/'changed-dependency-source-facts.json', {'schema':'native_explicit_audit_changed_source_facts_v1',
 'changed_main_dependencies':changed,'additional_wrapper':{'path':str(ptr.relative_to(REPO)),
 'sha256':sha(ptrraw),'bytes':len(ptrraw),'source':ptrraw.decode()},
 'full_project_source_census_rehashed':True,'changes_are_not_runtime_correspondence':True,
 'nightly_proof_check_observed':False,'pointer_representation_obligations_closed':False})

spec={'schema':'native_explicit_theorem_audit_source_spec_v1',
 'status':'source_specification_and_uncompiled_alias_candidate_only',
 'document':'verification/cloud/NATIVE_EXPLICIT_THEOREM_AUDIT_SOURCE_SPEC_V1.md',
 'document_sha256':sha(pin(CLOUD/'NATIVE_EXPLICIT_THEOREM_AUDIT_SOURCE_SPEC_V1.md')),
 'alias_candidate':{'path':str(alias.relative_to(REPO)),'sha256':sha(aliasraw),'direct_imports':imports,
   'module_header':False,'expected_main_module':'NativeExplicitAuditV1','compiled':False,'contains_emitter':False},
 'roots':['ConLeche.model_exists','ConLeche.no_False_declaration',
   'ConLeche.NativeExplicitAuditV1.model_exists_checked','ConLeche.NativeExplicitAuditV1.no_False_declaration_checked'],
 'exact_axiom_names':EXPECTED_AXIOMS,
 'alias_binders':{'model_exists_checked':['V','inst','pins','ds','env','accepted'],
                 'no_False_declaration_checked':['V','inst','pins','chunks','h']},
 'universe_policy':'one ordered w binder; raw identity, alpha-only identity, and kernel definitional equality are distinct',
 'selected_expected_commit':'c260aee449e6bda694d253413ba713249803b4cb',
 'distributed_source_files':sum(len(r['files'])for r in acquisitions),
 'distributed_source_authority':'retained distribution inventory, not independent Git identity',
 'git_source_checks':git_checks,
 'cli_template':['<absolute pinned nightly lean>','--trust=0','--threads=1',
  '--root=<absolute fresh external audit directory>','-DElab.async=false','-Ddebug.skipKernelTC=false',
  '-Dprofiler=false','-Dtrace.profiler=false','-Dtrace.profiler.serve=false',
  '<absolute fresh external audit directory>/NativeExplicitAuditV1.lean'],
 'effective_options_required':{'Elab.async':False,'debug.skipKernelTC':False,'profiler':False,
  'trace.profiler':False,'trace.profiler.serve':False,'trace.profiler.output':{'state':'absent'}},
 'gate_status':{'independent_source_review':'pending','lean_emitter':'unimplemented',
  'closed_transport_consumer':'unimplemented','alias_elaboration':'unobserved',
  'kernel_judgments':'unobserved','raw_proof_axiom_graph':'unobserved',
  'E7_full_private_closure':'open','compiled_initializer_completeness':'open',
  'compiled_pointer_representation_correspondence':'open','actual_provider_correspondence':'open',
  'no_artifact_runtime_observation':'unobserved','root_launch_clearance':'not_granted',
  'original_D_both_successful_defaults':'unmet_retained_failure'},
 'independent_graph_required':True,'stock_cached_axioms_are_not_raw_proof_evidence':True,
 'initializer_getters_are_not_complete_imported_initializer_inventory':True,
 'proof_acceptance':False,'runtime_acceptance':False,'resource_acceptance':False,
 'full_port_complete':False,'execution_authorization':False}
write(CLOUD/'native-explicit-theorem-audit-source-spec-v1.json',spec)
write(OUT/'input-pins.json', {'schema':'native_explicit_audit_source_spec_inputs_v1','files':inputs,
 'manifest_entry_counts':manifest_counts,'source_only':True})
for rel,row in inputs.items():
    b=read(REPO/rel);assert sha(b)==row['sha256']and len(b)==row['bytes']
write(OUT/'input-rehash-results-v1.json', {'status':'all_retained_input_bytes_unchanged',
 'file_count':len(inputs),'manifest_entry_counts':manifest_counts,'source_anchor_count':len(anchors),
 'distributed_source_file_count':sum(len(r['files'])for r in acquisitions),
 'git_commit_tree_blob_checks':git_checks,'all_input_pins_rehashed_after':True,
 'native_tools_executed':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'input_files':len(inputs),'anchors':len(anchors),'manifest_entries':manifest_counts,
 'distributed_source_files':sum(len(r['files'])for r in acquisitions),'status':'source_spec_metadata_prepared'}))
