#!/usr/bin/env python3
"""Independent source/metadata review; never opens proof prefixes or artifacts."""
import sys
sys.dont_write_bytecode = True
import argparse
import ast
import copy
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[3]
C = ROOT / 'verification/cloud'
E = C / 'evidence/name-physical-reflag-launch-source-v2'
OUT = C / 'name-physical-reflag-launch-independent-review-v2.json'
seen = {}

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def blocked(*args, **kwargs):
    raise RuntimeError('process, proof audit, or lock forbidden in source review')

subprocess.Popen = blocked
os.system = blocked
fcntl.flock = blocked

def remember(path, expected=None):
    p = Path(path)
    p = p if p.is_absolute() else ROOT / p
    need(not p.is_symlink(), 'symlink input: ' + str(p))
    resolved = p.resolve(strict=True)
    need(resolved.is_relative_to(ROOT) or resolved.is_relative_to('/workspace/.proof-native/linux-generated'),
         'proof prefix/artifact or other external read forbidden: ' + str(p))
    need(p.suffix not in ('.vo', '.vos', '.vok', '.gz', '.tar'), 'proof/artifact/blob read forbidden')
    digest = hashlib.sha256(p.read_bytes()).hexdigest()
    need(expected is None or expected == digest, 'hash mismatch: ' + str(p))
    row = {'sha256': digest, 'resolved': str(resolved)}
    need(str(p) not in seen or seen[str(p)] == row, 'input changed: ' + str(p))
    seen[str(p)] = row
    return digest

def read(path, expected=None):
    remember(path, expected)
    def pairs(items):
        result = {}
        for k, v in items:
            need(k not in result, 'duplicate JSON field')
            result[k] = v
        return result
    return json.loads(Path(path).read_text(), object_pairs_hook=pairs,
                      parse_constant=lambda x: blocked('non-finite JSON'))

candidate_path = C / 'name-physical-reflag-launch-candidate-v2.json'
candidate = read(candidate_path, '317ba489b8e9be22f113ecbee44e84f44ad11ff0c0239da3e820c47efcfd6306')
manifest = read(E / 'manifest.json', '631a8cb22e2ca80e48ff3901e57a74601fde86d4b86457b220c06ac9954f48c4')
for path, digest in manifest['files'].items():
    remember(path, digest)
old_candidate = read(C / 'name-physical-reflag-launch-candidate-v1.json',
                     '2ccdfedfae21803113e5e1efe9abfd60a8a85709d815b3f3d84ef3f5c5188b96')
old_review = read(C / 'name-physical-reflag-launch-independent-review-v1.json',
                  'e5badd56ffe999dda8eb9c44606bf2cd1cdd677fbf1c3ec30e8f2e4ab5f3523c')
need(old_review['source_review_pass'] is True, 'old independent launch review not passed')
for path, digest in read(E / 'preserved-prior-plans-and-launches.json').items():
    remember(path, digest)
diagnosis = read(E / 'prior-controls/diagnosis.json',
                 'ee9c2657f73506c8403b8bad6b343c535bb179ef77a75c4535a234a181014c0e')
archive = read(E / 'prior-controls/archive-manifest.json',
               'cf4d8ea59e66cb615170d46087a1d3680000ea199faf3ec5f789c81243283534')
need(archive['archive']['sha256'] == '87beb5ab44282f24ab2a8bab0a95bf3de62bbd52752cf5340680198ad0c07a2c'
     and archive['whole_generation_included'] and archive['before_after_byte_and_identity_inventory_equal']
     and not archive['certificate_issued'] and not archive['new_recursive_kernel_executed'],
     'frozen failed-generation preservation metadata differs')

changes = {
 'AguaLArenaPoolCopy0Loop': [('Call[2]"pool_alloc0"', 'Call[2%nat]"pool_alloc0"'),
     ('| S count=>copy0Words', '| Datatypes.S count=>copy0Words'),
     ('=S(Z.to_nat(U length-U(add j(W 1)))))', '=Datatypes.S(Z.to_nat(U length-U(add j(W 1)))))')],
 'AguaLArenaPoolCopy0Memory': [('Copy0Room(S count)m q j', 'Copy0Room(Datatypes.S count)m q j')],
 'AguaLArenaPoolCopy0': [('exec p(S fuel)copy0Loop', 'exec p(Datatypes.S fuel)copy0Loop'),
     ('copy0_loop_success p(S fuel)ready', 'copy0_loop_success p(Datatypes.S fuel)ready'),
     ('exec p(S fuel)poolCopy0Body', 'exec p(Datatypes.S fuel)poolCopy0Body')],
}
source_edits = {}
for name, replacements in changes.items():
    before = E / 'before' / (name + '.v')
    after = E / 'after' / (name + '.v')
    current = ROOT / 'rocq' / (name + '.v')
    text = before.read_text()
    for old, new in replacements:
        need(text.count(old) == 1, 'repair site is not unique: ' + name)
        text = text.replace(old, new)
    need(text.encode() == after.read_bytes() == current.read_bytes(), 'more than seven authorized repairs')
    source_edits[name] = {'before_sha256': remember(before), 'after_sha256': remember(current),
                          'literal_qualification_count': len(replacements)}
    need(current.read_text().count('Proof.') == before.read_text().count('Proof.')
         and current.read_text().count('Qed.') == before.read_text().count('Qed.'), 'proof count changed')
classification = read(E / 'source-classification.json')
need(classification['edit_count'] == 7 and classification['definition_edits'] == 2
     and classification['theorem_statement_edits'] == 1 and classification['proof_local_edits'] == 4,
     'repair classification differs')
need(classification['nonproof_text_changed'] is True and classification['textual_identity_claimed'] is False
     and classification['kernel_established_definitional_equality_to_failed_old_source_claimed'] is False,
     'overstated repair equivalence')

planpath = C / 'name-physical-reflag-linux-dependencies-v2.json'
pinpath = C / 'name-physical-reflag-linux-source-pins-v2.json'
plan = read(planpath, '3634487922c10dde4324cc64e185cbd77136ff55a301393474d7de34ff98dee4')
pins = read(pinpath, '8145e657f18f48ad2c55dd696ed5218d9d39b7babd3bd064a8d4c20dfc0ec7ba')
oldplan = read(E / 'prior-controls/name-physical-reflag-linux-dependencies-v1.json')
oldpins = read(E / 'prior-controls/name-physical-reflag-linux-source-pins-v1.json')
expected_plan = copy.deepcopy(oldplan)
for name in changes:
    expected_plan['modules'][name]['sha256'] = source_edits[name]['after_sha256']
need(plan == expected_plan, 'source plan changes beyond three authorized hashes')
need(pins == {n: r['sha256'] for n, r in plan['modules'].items()}, 'incomplete source pins')
need(oldpins == {n: r['sha256'] for n, r in oldplan['modules'].items()}, 'old source pins incomplete')
need(len(plan['modules']) == len(plan['order']) == len(set(plan['order'])) == 628, 'wrong closure size')
remember(C / 'rocq_dependencies.py', 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c')
sys.path.insert(0, str(C))
import rocq_dependencies as deps
need(deps.plan(plan['targets'], extra_roots=[Path('/workspace/.proof-native/linux-generated')]) == plan,
     'regenerated complete source map differs')
visited = set()
for name in plan['order']:
    row = plan['modules'][name]
    path = Path(row['path']); path = path if path.is_absolute() else ROOT / path
    remember(path, row['sha256'])
    need(deps.imports(path) == row['imports'] and set(row['imports']) <= visited, 'imports/topology differ')
    visited.add(name)
reachable, todo = set(), list(plan['targets'])
while todo:
    name = todo.pop()
    if name not in reachable:
        reachable.add(name); todo.extend(plan['modules'][name]['imports'])
need(reachable == visited and sum(len(r['imports']) for r in plan['modules'].values()) == 5776,
     'unreachable sources or wrong edge count')

# Reuse is compared with the previously independently reviewed frozen selection.
# No current certificate, object, installation prefix or failed build is opened.
old_origin = read(C / 'evidence/name-physical-reflag-launch-source-v1/verified-origin-source-object-hashes.json')
new_origin = read(E / 'verified-origin-source-object-hashes.json')
need(old_origin == new_origin and len(new_origin) == 1154, 'original577 inventory changed')
reused = set(candidate['source_topology_reuse_candidates'])
need(candidate['source_topology_reuse_candidates'] == old_candidate['source_topology_reuse_candidates']
     and len(reused) == 577 and not reused.intersection(changes), 'original reuse selection changed')
fresh = [n for n in plan['order'] if n not in reused]
need(fresh == candidate['fresh_compile_in_order'] == old_candidate['fresh_compile_in_order']
     and len(fresh) == 51, 'fresh compilation selection changed')
origin = '/workspace/.proof-native/linux-push-writer-partial583-v1/'
need(set(new_origin) == {origin + n + suffix for n in reused for suffix in ('.v', '.vo')},
     'origin inventory names escape original partial583')
for name in reused:
    need(plan['modules'][name]['sha256'] == new_origin[origin + name + '.v']
         and set(plan['modules'][name]['imports']) <= reused, 'reuse source/closure changed')
for key in ('partial_certificate_sha256', 'origin_info_sha256', 'original_partial583_independent_review_sha256'):
    need(candidate[key] == old_candidate[key] == old_review.get(key, old_candidate[key]), 'origin anchor changed')

# Extract only frozen pure policy/parser definitions; do not import proof drivers.
driverpath = C / 'rocq_extend_partial_v3.py'
remember(driverpath, '0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417')
tree = ast.parse(driverpath.read_text())
names = {'EXCEPTION', 'LINUX_PENDING_SOURCE_PINS', 'PROFILE'}
functions = {'runner_policy', 'resource_contract', 'compile_policy'}
nodes = [n for n in tree.body if (isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id in names for t in n.targets))
         or (isinstance(n, ast.FunctionDef) and n.name in functions)]
def anchor(value):
    need(type(value) is str and re.fullmatch('[0-9a-f]{64}', value), 'invalid source anchor')
policy = {'linux_job': SimpleNamespace(GIB=1024**3), 'partial': SimpleNamespace(anchor=anchor),
          'ext': SimpleNamespace(fresh=SimpleNamespace(PUSH=deps.PUSH, WRITER=deps.WRITER))}
exec(compile(ast.Module(body=nodes, type_ignores=[]), '<frozen-pure-policy>', 'exec'), policy)
contract = policy['resource_contract']()
need(contract == candidate['resource_contract'] == old_candidate['resource_contract'], 'resource contract changed')
need(all(policy['compile_policy'](n, pins[n]) == policy['runner_policy'](300, 4 * 1024**3) for n in fresh),
     'fresh source receives wrong resource policy')
reviewpath = C / 'review_rocq_extension_v3.py'
remember(reviewpath, '35c6196546c0394ee37eb7136a9f73b9d28b31b411d77eb90c2d5aa242778281')
reviewtree = ast.parse(reviewpath.read_text())
key_names = {'NUMERIC', 'PATHS', 'BASE_KEYS', 'FULL_KEYS', 'PARTIAL_KEYS'}
pure = [n for n in reviewtree.body if (isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id in key_names for t in n.targets))
        or (isinstance(n, ast.FunctionDef) and n.name == 'parse_launch_argv')]
def driver_path_only(value, audit=None):
    need(value == str(driverpath), 'parser tried a non-driver path')
    return driverpath.resolve(strict=True)
parser_env = {'Path': Path, 'CLOUD': C, 'path_arg': driver_path_only,
              'partial': SimpleNamespace(resource_contract=policy['resource_contract']), 'fail': blocked}
exec(compile(ast.Module(body=pure, type_ignores=[]), '<frozen35c-pure-parser>', 'exec'), parser_env)
parsed = parser_env['parse_launch_argv'](candidate['command_argv'], True)
main = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'main')
parser_nodes = []
for node in main.body:
    if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'args' for t in node.targets):
        break
    parser_nodes.append(node)
arg_env = {'argparse': argparse, 'Path': Path, '__doc__': ast.get_docstring(tree)}
exec(compile(ast.Module(body=parser_nodes, type_ignores=[]), '<frozen-producer-argparse>', 'exec'), arg_env)
args = vars(arg_env['parser'].parse_args(candidate['command_argv'][2:]))
request = {k: str(v) if isinstance(v, Path) else [str(p) for p in v] if isinstance(v, list) else v for k,v in args.items()}
request['resource_contract'] = contract
need(request == parsed == candidate['outer_request_expected'], 'pure parser/expected request mismatch')
encoded = (json.dumps(request, indent=2, sort_keys=True)+'\n').encode()
requestpath = E / 'expected-request.json'
need(encoded == requestpath.read_bytes(), 'request exact bytes differ')
remember(requestpath, '6480bf80cf7ea72c1221a27b8d0b0290630c52a719a0918ff08228c76c98f234')
need(candidate['outer_request_expected_sha256'] == hashlib.sha256(encoded).hexdigest(), 'request anchor mismatch')
normal = copy.deepcopy(request)
for key in ('plan', 'source_pins', 'build'):
    normal[key] = old_candidate['outer_request_expected'][key]
need(normal == old_candidate['outer_request_expected'], 'unexpected launch request change')
need(request['build'] == '/workspace/.proof-native/linux-name-promotion-reflag-v2'
     and request['plan'] == str(planpath) and request['source_pins'] == str(pinpath), 'retry paths differ')
need(request['partial_result'] == origin + 'partial-result.json'
     and request['partial_result_sha256'] == '66f46c735d8d13b1565851f8d26a5ce6fa25e976f2dcf450d5b5e37cc2102ec3',
     'wrong origin or extension chaining')
need(candidate['driver_sha256'] == seen[str(driverpath)]['sha256']
     and candidate['plan_sha256'] == seen[str(planpath)]['sha256']
     and candidate['source_pins_sha256'] == seen[str(pinpath)]['sha256'], 'top-level launch anchors differ')
need(candidate['expected_reuse'] == 577 and candidate['expected_compile'] == 51
     and candidate['expected_recursive_kernel_modules'] == 628, 'launch scope counts differ')
need(candidate['fresh_compile_policy'] == policy['runner_policy'](300, 4 * 1024**3)
     and candidate['kernel_policy'] == policy['runner_policy'](3600, 4 * 1024**3), 'policy fields differ')
for key in ('ready','execution_authorization','actual_job_started','proof_acceptance','full_port_complete',
            'proof_tools_executed','proof_lock_acquired'):
    need(candidate[key] is False, 'candidate claims execution or acceptance')
remember(__file__)
for path, row in list(seen.items()):
    remember(path, row['sha256'])
report = {
 'schema': 'name-physical-reflag-launch-independent-source-review-v2',
 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'source_review_pass': True, 'blocking_findings': [], 'candidate_sha256': seen[str(candidate_path)]['sha256'],
 'plan_sha256': seen[str(planpath)]['sha256'], 'pins_sha256': seen[str(pinpath)]['sha256'],
 'manifest_sha256': seen[str(E/'manifest.json')]['sha256'],
 'review_script_sha256': seen[str(Path(__file__))]['sha256'],
 'expected_request_sha256': seen[str(requestpath)]['sha256'],
 'source_edits': source_edits, 'definition_edits': 2, 'theorem_premise_edits': 1, 'proof_local_edits': 4,
 'intended_semantics': ['Call destination is nat register2 because Call requires list nat.',
   'copy0Words count and Copy0Room count are nat; the successor pattern/premise and Z.to_nat successor assertion use Datatypes.S.',
   'exec fuel has O/Datatypes.S branches; three wrapper proof expressions explicitly select the same intended natural successor.'],
 'textual_identity_or_kernel_definitional_equality_claimed': False,
 'no_added_premise_or_weakened_endpoint': True,
 'module_count': 628, 'import_edges': 5776, 'only_three_map_hash_deltas': True,
 'same_paths_imports_order_targets_and625_other_rows': True,
 'all_current_source_hashes_imports_topology_reachability_checked': True,
 'original_partial583_only': True, 'reuse_selection_from_frozen_independent_v1_review_unchanged': True,
 'origin_source_object_inventory1154_exactly_unchanged': True,
 'expected_reuse': 577, 'expected_fresh_compiles': 51, 'expected_whole_recursive_kernel': 628,
 'pure_frozen35c_parser_and_producer_argparse_agree': True,
 'fixed_compile4GiB300s_kernel4GiB3600s_reserve7GiB': True,
 'current_origin_receipt_chain_or_object_bytes_reaudited': False,
 'failed_generation_archive_blob_or_build_read': False,
 'active_Main_native_or_installation_prefix_read': False,
 'source_tools_compiler_kernel_coqdep_executed': False, 'proof_lock_acquired': False,
 'prior_record_mutations': False, 'inputs_rehashed_before_after': len(seen), 'inputs': seen,
 'limits': ['Source review only; ordinary elaboration and recursive kernel checking remain pending.',
   'Failed-generation preservation is anchored metadata, not an independent archive readback in this review.',
   'Root must recheck absent destination, interpreter/PATH/environment and complete original certificate chain before launching.',
   'No actual completed check_launch invocation is possible before the fresh build exists; only frozen pure parsers were used.',
   'Root retains serial scheduling after native conagua default; this review grants no slot, launch, certificate, or acceptance.'],
 'execution_authorization': False, 'ready': False, 'proof_acceptance': False, 'full_port_complete': False,
}
with OUT.open('x') as out:
    out.write(json.dumps(report, indent=2, sort_keys=True)+'\n')
OUT.chmod(0o444)
print(json.dumps({'review': str(OUT), 'sha256': hashlib.sha256(OUT.read_bytes()).hexdigest(),
                  'inputs_rehashed': len(seen), 'status': 'source_review_passed'}, indent=2))
