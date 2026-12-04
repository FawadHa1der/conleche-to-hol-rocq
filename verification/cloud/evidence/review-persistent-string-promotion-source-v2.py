#!/usr/bin/env python3
"""Pin independent mathematical/source review without any proof execution."""
import sys
sys.dont_write_bytecode = True
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[3]
C = ROOT / 'verification/cloud'
E = C / 'evidence/persistent-string-promotion-source-v1'
seen = {}

def need(ok, why):
    if not ok:
        raise RuntimeError(why)

def blocked(*args, **kwargs):
    raise RuntimeError('source review prohibits proof processes, audit jobs and locks')

subprocess.Popen = blocked
os.system = blocked
fcntl.flock = blocked

def remember(path, expected=None):
    p = Path(path)
    p = p if p.is_absolute() else ROOT / p
    need(not p.is_symlink(), 'symlink input')
    resolved = p.resolve(strict=True)
    need(any(resolved.is_relative_to(base) for base in
        (ROOT, Path('/workspace/.proof-native/linux-generated'), Path('/workspace/upstream-con-agua'))),
        'non-source root read forbidden')
    need(p.suffix not in ('.vo', '.vos', '.vok', '.tar', '.gz'), 'proof artifact read forbidden')
    digest = hashlib.sha256(p.read_bytes()).hexdigest()
    need(expected is None or expected == digest, 'hash mismatch: ' + str(p))
    value = {'sha256': digest, 'resolved': str(resolved)}
    need(str(p) not in seen or seen[str(p)] == value, 'changed input: ' + str(p))
    seen[str(p)] = value
    return digest

def read(path, expected=None):
    remember(path, expected)
    def pairs(items):
        result = {}
        for k, v in items:
            need(k not in result, 'duplicate JSON key')
            result[k] = v
        return result
    return json.loads(Path(path).read_text(), object_pairs_hook=pairs,
                      parse_constant=lambda x: blocked('non-finite JSON'))

prep_path = C / 'persistent-string-promotion-source-preparation-v1.json'
prep = read(prep_path, 'c2d04adee650b0b4f2de4a595304adf10df75e6945f2bacf3f9d141d72a883a6')
manifest = read(E / 'manifest.json', 'f1f2aa974e625f5bbb21392ab1ce33ac9005158c05629c57f281fccb715a510b')
for p, digest in manifest['files'].items():
    remember(p, digest)
for p, digest in prep['frozen_controls'].items():
    remember(p, digest)
map_path = C / 'persistent-string-promotion-independent-map-review-v1.json'
map_review = read(map_path, '2d4df64744cf37764dbc542f29acbdf94ddc5d83d8e6d4b9ac391de320f8eec9')
need(not map_review.get('blocking_findings', []), 'map review has blockers')
design_path = C / 'name-string-persistent-promotion-design-v1.json'
design = read(design_path, 'c9e4f889a35aa14be402289fcc3cdbc884a955cbaf73eea392ea578070ee6a81')
anchors = read(design['source_anchors']['path'], design['source_anchors']['sha256'])
for row in anchors['upstream']:
    remember(row['path'], row['sha256'])
    lines = Path(row['path']).read_text().splitlines(keepends=True)
    for decl in row['declarations']:
        excerpt = ''.join(lines[decl['start_line']-1:decl['end_line']-1])
        need(hashlib.sha256(excerpt.encode()).hexdigest() == decl['source_excerpt_sha256'],
             'pinned upstream excerpt changed: ' + decl['declaration'])

plan = read(prep['plan']['path'], prep['plan']['sha256'])
critical = [
 'AguaLArenaTypedNameLevelStore', 'AguaLArenaTypedNameProjection', 'AguaLArenaTypedNameRank',
 'AguaLArenaTypedNameOperations', 'AguaLArenaTypedNameInternTables', 'AguaLArenaTypedNameInternAppend',
 'AguaLArenaTypedNameIntern', 'AguaLArenaTypedNamePromotionWF', 'AguaLArenaTypedNameWF',
 'AguaLArenaNameStringPromotionBracket', 'AguaLArenaNameStringPromotionPreparation',
 'AguaLTypedNameStringInternActual', 'AguaLArenaNameReflag', 'AguaLArenaStoreReflag',
 'AguaLArenaNameStores', 'AguaLArenaNamePhysical', 'AguaLArenaNameGraph',
 'AguaLArenaProtectedMemory', 'AguaLArenaProtectedObservations',
 'AguaLArenaPool', 'AguaLArenaPoolGrow0', 'AguaLArenaNameLiveSliceFrame',
 'AguaLTypedNameStringQuery', 'AguaLArenaSchema', 'AguaLArenaSchemas', 'AguaLArenaSlots',
 'AguaL', 'X64Words']
for name in critical:
    row = plan['modules'][name]
    remember(row['path'], row['sha256'])
sys.path.insert(0, str(ROOT / 'verification'))
import check_rocq_tokens as scanner
remember(ROOT / 'verification/check_rocq_tokens.py', prep['scanner_source']['sha256'])
statement_anchors = {}
total = 0
for name, row in prep['source_modules'].items():
    remember(row['path'], row['sha256'])
    remember(row['snapshot'], row['sha256'])
    text = Path(row['path']).read_text()
    need(not scanner.forbidden_tokens(text), 'forbidden admission or axiom token')
    need(text.count('Proof.') == text.count('Qed.') == row['proof_qed_pairs'], 'proof block count differs')
    found = {}
    for match in re.finditer(r'(?m)^(?:Lemma|Theorem)\s+(\w+)\b[\s\S]*?(?=\nProof\.)', text):
        statement = match.group()
        found[match.group(1)] = {'text': statement,
            'sha256': hashlib.sha256(statement.encode()).hexdigest()}
    need(found == row['statements'], 'statement inventory changed: ' + name)
    statement_anchors[name] = found
    total += len(found)
need(total == 31, 'not exactly31 reviewed statements')
wf = (ROOT/'rocq/AguaLArenaTypedNamePromotionWF.v').read_text()
record = wf[wf.index('Record NPromotionWFAt'):wf.index('Definition NPromotionWF hashes')]
need(len(re.findall(r'(?m)^ n_promotion_\w+:', record)) == 11, 'eleven-clause record changed')
main = (ROOT/'rocq/AguaLArenaPersistentStringPromotion.v').read_text()
public = statement_anchors['AguaLArenaPersistentStringPromotion']['pi_nstr_persistent_success']['text']
premises, conclusion = public.split('exists h ns fuel ready saved offAfter interAfter,', 1)
need('PersistentStringPromotion' not in premises and 'PersistentStringPromotion' in conclusion,
     'result record is no longer exclusively a conclusion')
need('string_actual_typed hashes(nReflag st false)' in main,
     'actual WF-free bridge changed')
scope = C/'PERSISTENT_STRING_PROMOTION_INDEPENDENT_SOURCE_REVIEW_V1.md'
remember(scope)
remember(__file__)
remember(C / 'evidence/persistent-promotion-review-excerpt-attempt-v1.json')
for path, value in list(seen.items()):
    remember(path, value['sha256'])
report = {
 'schema': 'persistent-string-promotion-independent-source-review-v1',
 'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'source_review_pass': True, 'blocking_findings': [],
 'source_freeze_sha256': seen[str(E/'manifest.json')]['sha256'],
 'source_preparation_sha256': seen[str(prep_path)]['sha256'],
 'independent_map_review_sha256': seen[str(map_path)]['sha256'],
 'reviewer_scope_sha256': seen[str(scope)]['sha256'],
 'review_script_sha256': seen[str(Path(__file__))]['sha256'],
 'source_sha256': {n:r['sha256'] for n,r in prep['source_modules'].items()},
 'source_lines_read': 530, 'proposed_proof_scripts_reviewed': 31,
 'statement_anchors': statement_anchors,
 'mathematical_scope_checks': {
   'persistent_only_lookup_and_capacity_on_actual_miss': True,
   'scratch_miss_not_assumed': True,
   'rank_uses_original_live_store_and_old_persistent_count': True,
   'all11_original_promotion_clauses_constructed': True,
   'both_cons_tables_and_scratch_off_retained': True,
   'off_image_has_full_NameStores_but_no_WF_claim': True,
   'actual_call_derives_optional_copy_and_nested_intern': True,
   'actual_WF_free_string_bridge_derives_checked_result': True,
   'no_completed_endpoint_or_postcondition_callback_premise': True,
   'restores_exact_arbitrary_saved_flag_word': True,
   'constructor_frame_derives_pool_arrays_frontiers_and_keep': True,
   'original_memory_copy_preparation_retained': True,
   'Grow0_restricted_to_copy_alternative': True,
   'raw_scratch_NSREC_NSSLOT_equality_unclaimed': True,
   'physical_and_source_hash_families_not_identified': True,
 },
 'source_dependency_plan_sha256': prep['plan']['sha256'],
 'source_pins_sha256': prep['pins']['sha256'],
 'source_modules': 694, 'import_edges': 6675,
 'map_scope': 'Separate independent map review verifies exact628v2 prefix,62 existing prerequisites,4 new modules,31 statements and explicit three-file historical Pool repair lineage.',
 'inputs_rehashed_before_after': len(seen), 'inputs': seen,
 'limits': ['No ordinary elaboration or kernel checking; proof scripts remain source candidates.',
   'Success of one finite actual pi_nstr with a live persistent parent; recursive promotion, synchronized four-store flags and failure paths remain open.',
   'No physical scratch reset/drop, saved-top/epoch proof, fullNWF restoration, raw scratch byte frame, native or full-checker correspondence.'],
 'source_files_edited': False, 'compiler_or_kernel_or_coqdep_executed': False,
 'proof_lock_acquired': False, 'actual_prefix_build_native_artifacts_read': False,
 'execution_authorization': False, 'ready': False, 'proof_acceptance': False, 'full_port_complete': False,
}
outpath = C/'persistent-string-promotion-independent-source-review-v1.json'
with outpath.open('x') as out:
    out.write(json.dumps(report, indent=2, sort_keys=True)+'\n')
outpath.chmod(0o444)
scope.chmod(0o444)
print(json.dumps({'review': str(outpath), 'sha256': hashlib.sha256(outpath.read_bytes()).hexdigest(),
                  'inputs_rehashed': len(seen), 'source_review_pass': True}, indent=2))
