#!/usr/bin/env python3
"""Source/metadata review only: no compiler, kernel, native program or lock."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
sys.path.insert(0, str(CLOUD))
import rocq_dependencies as dep
sys.path.insert(0, str(ROOT / 'verification'))
import check_rocq_tokens

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

pins = {
 'rocq/X64DeclineUnified.v': '53656916f17e86c9df199f59601cd27fd99650cf34c005e63a9a061ad2b336e9',
 'rocq/X64DeclineBytes.v': '2561ecbd08e81e07dbec2340d597db168d078917297345e9adbcfd87f0db399e',
 'verification/cloud/x64-decline-unified-linux-dependencies-v1.json': '0fa8a9c7371f5a7a1a97ab6b5cf2993729969bde3ebe47d5140b915c483f9f17',
 'verification/cloud/x64-decline-unified-linux-source-pins-v1.json': '6480093cf95585aeb16fe2fda9722010a2f9d20a521391147429ce53e61d84f7',
 'verification/cloud/x64-decline-unified-source-plan-v1.json': '23f69c6e8e4f9ab24c113f7dfcdd7eecf5439ad332053a3c673e634e271cf355',
 'verification/cloud/X64_DECLINE_UNIFIED_SCOPE_V1.md': 'd3a2cff3d4b2762d41e47ed4ef6464c8d17a69742a32c7b350f62f94fa183426',
 'verification/cloud/rocq_extend.py': 'd68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa',
 'verification/cloud/rocq_fresh.py': 'b640fdbc3a6027ef85de1561dd918f8cf225321e6c39f4fd38bc48d046ce826f',
 'verification/cloud/rocq_dependencies.py': 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c',
 'verification/cloud/linux_job.py': 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
}
for path, digest in pins.items():
    assert sha(ROOT / path) == digest, path
plan = json.loads((CLOUD / 'x64-decline-unified-linux-dependencies-v1.json').read_text())
assert dep.plan(['X64DeclineUnified']) == plan
source_pins = json.loads((CLOUD / 'x64-decline-unified-linux-source-pins-v1.json').read_text())
assert source_pins == {name: row['sha256'] for name, row in plan['modules'].items()}
assert plan['module_count'] == 8
for name, row in plan['modules'].items():
    assert sha(ROOT / row['path']) == row['sha256'], name
frozen_dir = CLOUD / 'evidence/x64-decline-unified-source-v1'
manifest = json.loads((frozen_dir / 'manifest.json').read_text())
for name, row in manifest.items():
    path = frozen_dir / name
    assert sha(path) == row['sha256'] and path.stat().st_size == row['bytes'], name
source = (ROOT / 'rocq/X64DeclineUnified.v').read_text()
assert source == (frozen_dir / 'frozen-X64DeclineUnified.v').read_text()
assert not check_rocq_tokens.forbidden_tokens(source)
assert not re.search(r'\b(?:admit|Admitted|Axiom|Axioms|Parameter|Parameters|Abort)\b', dep.uncomment(source))
proofs = source.count('Proof.')
assert proofs == source.count('Qed.')
origin_result = ROOT.parent / '.proof-native/linux-x64artifact-v1/kernel-result-62e19f957c424385b493ea376d8fb34a.json'
origin_identity = origin_result.parent / 'identity.json'
assert sha(origin_result) == 'a27fb2d04db2dccdde0c60ffd0783d3e7e79a8a035ba05a81c292594f3fdc02f'
assert sha(origin_identity) == '0a0fabf698e98a88fd091eb65f975ec2b0b26f6cb7a99ff4034ac724cf264ca8'
identity = json.loads(origin_identity.read_text())
old = identity['source_provenance']['source_sha256']
reused = sorted(set(old) & set(source_pins))
pending = sorted(set(source_pins) - set(old))
assert len(reused) == 6 and pending == ['X64DeclineBytes', 'X64DeclineUnified']
for name in reused:
    assert old[name] == source_pins[name], name
assert all(set(plan['modules'][name]['imports']) <= set(reused) for name in reused)
root_review = CLOUD / 'x64-decline-unified-root-source-review-v1.json'
report = {
 'schema': 1, 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'reviewer': '/root/worker_wait',
 'status': 'independent_source_scope_review_cleared_for_root_scheduled_compilation',
 'reviewed_inputs_sha256': pins, 'root_review_sha256': sha(root_review),
 'review_script_sha256': sha(__file__), 'proof_qed_pairs': proofs,
 'provisional_plan_recomputed_exactly': True, 'module_count': 8,
 'import_edges': sum(len(row['imports']) for row in plan['modules'].values()),
 'source_pin_map_exact': True, 'frozen_source_manifest_verified': True,
 'historical_full_origin_source_matches': reused, 'new_compile_targets': pending,
 'origin_result_sha256': sha(origin_result), 'origin_identity_sha256': sha(origin_identity),
 'origin_review_scope': 'Anchored metadata and six source hashes checked read-only here; full original receipt/toolchain/object chain was reviewed previously and must be revalidated by the frozen extension driver at launch. This review did not rerun that full origin validator.',
 'manual_review': [
  'CodeImage states exactly 140 literal bytes at actual PIE addresses in scalar dmem; it is a loading condition, not a decoded-instruction or execution endpoint premise.',
  'memoryBytes reads current optional byte memory; missing bytes return None. UB_B plus existing proved byte bounds establishes exact loaded bytes, not an arbitrary byte oracle.',
  'The fetch width is min(10,140-offset); all six source windows cover their concrete instruction length, including the one-byte RET window. Other encodings remain unsupported.',
  'ImageFits and existing image_pc_unsigned establish no-wrap address subtraction before the old decoder/resolver is invoked. Six window equalities are internal computational proofs.',
  'unifiedExecute uses the same current dmem for every fetch and the existing scalar interpreter for data operations/RET. No separately immutable fetch memory is carried in state.',
  'The All predicate preserves the original effect semantics: invalid and external memory operations cannot satisfy it, and access annotations are erased exactly as in the accepted model.',
  'ReadOnly covers only immediate register moves, register/register compare, conditional jump and return. Its frame proof preserves all dmem; a missing return word produces ExternalLoad and cannot satisfy All.',
  'The endpoint constructs actual six instruction steps and derives the taken branch from compared_below. Each fetch is justified by current-memory loading, which register/flag changes preserve definitionally.',
  'The retained DeclineResult includes actual return PC/SP, RAX=0,RDX=1 and register/data/vector frames. CodeImage also holds at the final state.',
  'No code/stack disjointness is silently assumed or proved; premises concern one consistent read-only memory. No loader existence theorem is claimed.',
  'Eight-source closure deliberately anchors the full artifact54 result and identity, reuses only the six closed unchanged prerequisites, and recompiles old byte target plus new target. It does not chain from the byte extension result.',
 ],
 'findings': [],
 'elaboration_status': 'No definite mathematical, syntax or elaboration blocker identified by source inspection; tactics, generated implicit arguments, actual assumptions and the recursive audit remain untested for this new source.',
 'remaining': [
  'Authoritative coqdep closure, two fresh compiles, full eight-module recursive kernel audit and actual receipt/source/object/toolchain review.',
  'Hardware ISA adequacy, canonical addressing, permissions, faults, ELF loading/relocation, cache coherence and concurrent/self-modifying code.',
  'All other encodings, the accepting path, C harness and full source/compiler/foundation checker correspondence.'
 ],
 'proof_tools_run': False, 'native_program_run': False, 'shared_proof_lock_used': False,
 'proof_acceptance': False, 'full_port_complete': False,
}
out = CLOUD / 'x64-decline-unified-independent-source-review-v1.json'
with out.open('x') as stream:
    json.dump(report, stream, indent=2, sort_keys=True)
    stream.write('\n')
print(json.dumps({'report': str(out.relative_to(ROOT)), 'sha256': sha(out), 'proof_qed_pairs': proofs, 'module_count': 8, 'edges': report['import_edges']}))
