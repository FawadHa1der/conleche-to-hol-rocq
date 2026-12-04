#!/usr/bin/env python3
"""Source audit only: new design records, immutable sources, no proof tools."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
UPSTREAM = Path('/workspace/upstream-con-agua')
GENERATED = Path('/workspace/.proof-native/linux-generated')
DEST = CLOUD / 'evidence/recursive-name-promotion-design-v1'
DOC = CLOUD / 'RECURSIVE_NAME_PROMOTION_DESIGN_V1.md'
PROPOSAL = CLOUD / 'recursive-name-promotion-design-v1.json'


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def read(path):
    return json.loads(Path(path).read_bytes())


def write(path, value):
    with Path(path).open('xb') as stream:
        stream.write((json.dumps(value, indent=2, sort_keys=True) + '\n').encode())
        stream.flush()
        os.fsync(stream.fileno())


def ref(path):
    return {'path': str(path), 'sha256': sha(path)}


ROCQ = {
    'AguaLArenaPersistentStringPromotion.v': ['PersistentStringPromotion', 'pi_nstr_persistent_success'],
    'AguaLArenaTypedNamePersistentOps.v': ['nPersistentInternChecked', 'nPersistentAppendRank', 'nPersistentInternRank', 'n_persistent_rank_old', 'n_persistent_checked_from_off'],
    'AguaLArenaTypedNamePersistentWF.v': ['n_persistent_append_wf_at', 'n_persistent_checked_spec'],
    'AguaLArenaPersistentStringPoolFrame.v': ['string_constructor_pool_arrays', 'string_constructor_pool_keep', 'string_constructor_pool_ok'],
    'AguaLArenaTypedNamePromotionWF.v': ['NPromotionWFAt', 'n_promotion_rank', 'n_promotion_drop_full'],
    'AguaLArenaTypedNameRank.v': ['NLive', 'NRankAt', 'n_denote_unfold', 'n_denote_aux_rank_canonical', 'n_denote_live'],
    'AguaLArenaTypedNameDenotation.v': ['nDenoteAux', 'nDenote'],
    'AguaLArenaTypedNameStringBytes.v': ['NStoreStringsValid', 'n_store_string_valid'],
    'AguaLArenaTypedNameProjection.v': ['NameNumberFits', 'NStoreNumbersFit', 'n_store_number_fits'],
    'AguaLArenaTypedNameNumberKeys.v': ['NumberEntriesFit', 'word_number_fits', 'number_entries_fit_persistent', 'number_entries_fit_scratch'],
    'AguaLArenaTypedNameNumberProjection.v': ['number_table_find_projection', 'number_table_push_projection', 'number_rows_push_projection', 'number_table_fit_push'],
    'AguaLTypedNameNumberInternModel.v': ['number_after_typed_capacity', 'number_after_typed_projection'],
    'AguaLTypedNameNumberInternActual.v': ['number_outcome_typed', 'number_actual_typed'],
    'AguaLTypedNameNumberInternExecution.v': ['NumberActualOutcome', 'number_invoke_actual'],
    'AguaLArenaNullaryInternOutcome.v': ['NullaryInternOutcome'],
    'AguaLArenaNullaryInternInvoke.v': ['nullary_intern_invoke'],
    'AguaLArenaNullaryInternModel.v': ['nullaryInternModel', 'nullary_intern_model'],
    'AguaLArenaAnonCallStores.v': ['anon_call_stores_persistent'],
    'AguaLArenaAnonInternInvoke.v': ['anon_intern_invoke'],
    'AguaLArenaNameStores.v': ['NameStores', 'name_stores_anon_after', 'name_stores_number_after'],
    'AguaLArenaNameStringSlices.v': ['NameStringSlices', 'SourceStringRecord', 'other_constructor_name_string_slices'],
    'AguaLTypedNameStringFind.v': ['string_hit_source_record'],
    'AguaLTypedNameStringQuery.v': ['StringQuery'],
    'AguaLArenaNamePhysicalView.v': ['physicalNameView', 'name_view_physical'],
    'AguaLArenaNameMemoryReadback.v': ['name_node_readback'],
    'AguaLArenaNameReflag.v': ['nReflag', 'typed_name_stores_reflag'],
    'AguaLArenaPool.v': ['poolTop', 'poolSavedTop', 'poolRead', 'PoolOK'],
    'AguaLArenaPoolGrow0.v': ['PoolCopyFrame', 'PoolSlKeep', 'slkeep_trans'],
    'AguaLArenaMemoRelation.v': ['memoCodec', 'MemoAt', 'MemoRelation'],
    'AguaLArenaMemoFindFunction.v': ['memoFindModel', 'memo_find_invoke'],
    'AguaLArenaMemoLogicalHit.v': ['memo_model_hit'],
    'AguaLArenaMemoLogicalMiss.v': ['memo_model_miss'],
    'AguaLArenaMemoPutHit.v': ['memo_put_hit_invoke'],
    'AguaLFrontIdSparseRelation.v': ['frontIdCodec', 'FrontHandleValue', 'FrontSparseRelation'],
    'AguaLFrontMemoPutInvoke.v': ['front_memo_put_fresh_invoke'],
    'AguaLArenaMemoFrameRelation.v': ['memo_frame_relation'],
    'AguaLArenaProtectedMemos.v': ['MemoFrame', 'protected_memo_frame'],
    'AguaLArenaInitialMemos.v': ['walkMemos'],
    'AguaLArenaMemoClearInvoke.v': ['memo_clear_invoke_empty'],
}
LEAN = {
    'ConAgua/Arena/Promote.lean': ['piNAnon', 'piNStr', 'piNNum', 'pnArm', 'promoteNL', 'plArm', 'promoteLL', 'promoteClear'],
    'ConAgua/Arena/PromoteN.lean': ['pnW', 'pnArmW', 'promoteN_spec', 'pnArm_spec'],
    'ConAgua/Arena/PromoteNRef.lean': ['pnArmT', 'pnStepT', 'PNOk', 'toNat_pred', 'pn_rel', 'promoteN_refines'],
    'ConAgua/Arena/PromoteL.lean': ['plW', 'plK', 'plArmW', 'plsW'],
    'ConAgua/Arena/PromoteLRef.lean': ['plArmT', 'pl_rel'],
    'ConAgua/Arena/PromoteMemo.lean': ['hKey', 'VP', 'PMemoR'],
    'ConAgua/Arena/PromotePi.lean': ['piNAnon_rel', 'piNNum_rel', 'piNStr_rel'],
    'ConAgua/Arena/PromoteTwin.lean': ['internPersistentN_eq'],
    'vendor/con-ron/ConRon/Arena/Promote.lean': ['promoteN', 'promoteL', 'promoteLs'],
    'vendor/con-ron/ConRon/Arena/Store.lean': ['NStore.internPersistent'],
    'vendor/con-ron/ConRon/Arena/Monad.lean': ['internPersistentN'],
}


def main():
    assert not DEST.exists() and not PROPOSAL.exists()
    plan_path = CLOUD / 'persistent-string-promotion-linux-dependencies-v1.json'
    pins_path = CLOUD / 'persistent-string-promotion-linux-source-pins-v1.json'
    assert sha(plan_path) == '14148af783dbc1a0e3ba20bba62814054593725bce09fa2fd44030deb24d2fcb'
    assert sha(pins_path) == 'b9e253015bb7cc778edb6a4f19435ff458835f933da23ce9b14c5a23e1fdd73e'
    plan, pins = read(plan_path), read(pins_path)
    assert len(plan['modules']) == plan['module_count'] == 694
    before = {}
    for name, row in plan['modules'].items():
        path = (ROOT / row['path']).resolve(strict=True)
        assert path.is_relative_to(ROOT) or (path.is_relative_to(GENERATED) and path.suffix == '.v')
        assert sha(path) == row['sha256'] == pins[name], name
        before[str(path)] = row['sha256']
    controls = {str(plan_path): sha(plan_path), str(pins_path): sha(pins_path)}
    for name, expected in {
        'evidence/persistent-string-promotion-source-v1/manifest.json': 'f1f2aa974e625f5bbb21392ab1ce33ac9005158c05629c57f281fccb715a510b',
        'evidence/persistent-string-promotion-launch-source-v1/manifest.json': 'a04b0120b44e29cd75a0bbea6e987cc52b72123c6ad8415ec16d0eae54a41f6c',
    }.items():
        path = CLOUD / name
        assert sha(path) == expected
        controls[str(path)] = expected
        for relative, digest in read(path)['files'].items():
            member = ROOT / relative
            assert member.is_relative_to(ROOT) and sha(member) == digest
            controls[str(member)] = digest
    for name in ['UPSTREAM.lock.json', 'verification/CLOUD_HANDOFF.json', 'verification/RESULTS.json',
                 'verification/STATUS.md', 'verification/cloud/CONTINUE.md',
                 'verification/cloud/persistent-string-promotion-root-source-review-v1.json',
                 'verification/cloud/persistent-string-promotion-root-launch-review-v1.json',
                 'verification/cloud/persistent-string-promotion-launch-independent-review-v1.json']:
        path = ROOT / name
        controls[str(path)] = sha(path)
    anchors = []
    for filename, names in ROCQ.items():
        path = ROOT / 'rocq' / filename
        text = path.read_text()
        before[str(path)] = sha(path)
        for name in names:
            match = re.search(r'(?m)^(?:Definition|Fixpoint|Record|Theorem|Lemma) ' + re.escape(name) + r'\b', text)
            assert match, filename + ':' + name
            start = match.start()
            if text[start:].startswith(('Theorem', 'Lemma')):
                end = text.index('Proof.', start)
            else:
                end = start + re.search(r'\.(?=\s*(?:\n|$))', text[start:]).end()
            excerpt = text[start:end].strip()
            anchors.append({'path': str(path), 'file_sha256': sha(path), 'declaration': name,
                'start_line': text.count('\n', 0, start) + 1, 'end_line': text.count('\n', 0, end) + 1,
                'statement_sha256': hashlib.sha256(excerpt.encode()).hexdigest(), 'statement': excerpt})
    lock = read(ROOT / 'UPSTREAM.lock.json')
    commit = lock['con-agua']['commit']
    upstream = []
    for relative, names in LEAN.items():
        path = UPSTREAM / relative
        data = path.read_bytes()
        # Read-only Git source extraction; never a compiler/kernel/native job.
        result = subprocess.run(['git', '-C', str(UPSTREAM), 'show', commit + ':' + relative],
                                check=True, capture_output=True)
        assert data == result.stdout, 'upstream differs from pin: ' + relative
        before[str(path)] = sha(path)
        text = data.decode()
        entries = []
        for name in names:
            match = re.search(r'(?m)^(?:@\[[^\]]+\]\s*)?(?:def|theorem|structure) ' + re.escape(name) + r'(?=[ (:{])', text)
            assert match, relative + ':' + name
            start = match.start()
            following = re.search(r'(?m)^(?:@\[[^\]]+\]\s*)?(?:def|theorem|structure|namespace|end) ', text[match.end():])
            end = match.end() + following.start() if following else len(text)
            excerpt = text[start:end]
            entries.append({'declaration': name, 'start_line': text.count('\n', 0, start) + 1,
                'end_line': text.count('\n', 0, end) + 1, 'source_excerpt_sha256': hashlib.sha256(excerpt.encode()).hexdigest(),
                'source_excerpt': excerpt})
        upstream.append({'path': str(path), 'sha256': sha(path), 'checkout_equals_pinned_git_blob': True,
                         'con_agua_commit': commit, 'declarations': entries})
    generated = []
    wanted = {'pi_nanon', 'pi_nnum', 'pi_nstr', 'pn_arm', 'pn_find', 'pn_put', 'promote_n', 'pl_arm'}
    for part in (40, 42):
        path = GENERATED / ('AguaCheckerSourcePart%03d.v' % part)
        text = path.read_text()
        before[str(path)] = sha(path)
        entries = []
        for name, declaration in re.findall(r'\("([^"]+)",(AguaCheckerSourceFn\d+)\)', text):
            if name not in wanted:
                continue
            match = re.search(r'^Definition ' + declaration + r'\b.*?\n(?=Definition|\Z)', text, re.M | re.S)
            assert match, declaration
            entries.append({'source_name': name, 'declaration': declaration,
                'start_line': text.count('\n', 0, match.start()) + 1,
                'source_excerpt_sha256': hashlib.sha256(match.group().encode()).hexdigest(),
                'source_excerpt': match.group()})
        generated.append({'path': str(path), 'sha256': sha(path), 'declarations': entries})
    assert {e['source_name'] for row in generated for e in row['declarations']} == wanted
    DEST.mkdir(exist_ok=False)
    write(DEST / 'source-anchors.json', {'schema': 'recursive_name_promotion_source_audit_v1',
        'rocq_declarations': anchors, 'upstream': upstream, 'generated_source': generated,
        'upstream_lock': ref(ROOT / 'UPSTREAM.lock.json'), 'con_agua_commit': commit,
        'vendor_con_ron_commit_from_lock': lock['con-agua-vendor']['con-ron'],
        'vendored_blob_scope': 'Vendor source bytes are checked against the pinned con-agua Git tree; no independent vendor HEAD assertion.',
        'generated_scope': 'Current generated .v text and declaration/chunk mapping only; no new serializer/compiler/native correspondence or actual source lookup theorem is proved.',
        'proof_tools_executed': False, 'proof_acceptance': False, 'full_port_complete': False})
    write(DEST / 'inputs-before.json', {'source_sha256': before, 'control_sha256': controls})
    after = {path: sha(path) for path in before}
    control_after = {path: sha(path) for path in controls}
    assert before == after and controls == control_after
    write(DEST / 'inputs-after.json', {'source_sha256': after, 'control_sha256': control_after})
    frontier = [
        ('F1', 'Promotion denotation and representation overlays', [],
         'Concrete persistent operations preserve old views/ranks/canonical denotation, numbers-fit and strings-valid; all three constructors.',
         ['AguaLArenaTypedNamePersistentOps', 'AguaLArenaTypedNamePersistentWF', 'AguaLArenaTypedNameRank']),
        ('F2', 'Persistent numeric projection and actual bracket', ['F1'],
         'Original eleven-clause cons derives entry fit; WF-free actual numeric outcome yields off-image checked result/capacity; exact saved flag restoration and pool/slice frame.',
         ['AguaLTypedNameNumberInternExecution', 'AguaLArenaTypedNameNumberKeys', 'AguaLArenaTypedNameNumberProjection', 'AguaLArenaNameReflag']),
        ('F3', 'Anonymous exact-store bracket', ['F1'],
         'Actual nullary branches/full NameStores, persistent miss implies anonymous count zero, checked persistent result, flag/pool/slice frame.',
         ['AguaLArenaNullaryInternInvoke', 'AguaLArenaNullaryInternModel', 'AguaLArenaAnonCallStores', 'AguaLArenaNameStores']),
        ('F4', 'Promotion memo codec, actual hit/update/growth and frames', ['F1'],
         'Schema146/control140; separate physical representation and semantic soundness; actual second probe and both put branches; other stores/pool/memos framed.',
         ['AguaLArenaMemoRelation', 'AguaLArenaMemoFindFunction', 'AguaLArenaMemoLogicalHit', 'AguaLArenaMemoLogicalMiss', 'AguaLArenaMemoPutHit', 'AguaLFrontMemoPutInvoke', 'AguaLArenaMemoFrameRelation']),
        ('F5', 'Eleven-clause exact name-arm record reader', ['F1'],
         'All actual width/tier/tag/count guards; valid string query and numeric exact roundtrip from explicit overlays; child liveness and saved-query transport.',
         ['AguaLArenaNamePhysicalView', 'AguaLArenaNameMemoryReadback', 'AguaLArenaNameStringSlices', 'AguaLArenaTypedNameStringBytes', 'AguaLArenaTypedNameProjection']),
        ('F6', 'Typed name-only recursive checked computation', ['F1'],
         'Exact source fuel/persistent/memo/view/three-arm/update order; empty-memo initialization and soundness preservation; option-success projection only.',
         ['AguaLArenaTypedNamePersistentOps', 'AguaLArenaTypedNamePersistentWF']),
        ('F7', 'Literal promote_n and pn_arm execution decomposition', [],
         'Fn1347/Fn1307 exact bodies; separate interpreter and source word fuels; actual nested calls and second probe; no semantic callback.',
         ['AguaL', 'AguaLStage', 'AguaCheckerSourcePart040', 'AguaCheckerSourcePart042']),
        ('F8', 'Simultaneous actual recursive name success theorem', ['F2', 'F3', 'F4', 'F5', 'F6', 'F7'],
         'Derived live persistent parent and canonical denotation equality; complete successful name-only endpoint shown in design.',
         ['AguaLArenaPersistentStringPromotion']),
        ('F9', 'Actual empty-memo entry and later level/AState lift', ['F4', 'F8'],
         'Actual promote_clear initializes memo; PromoteL parameter branch consumes names; full four-store flags and level/list/expression invariants still need separate proofs.',
         ['AguaLArenaMemoClearInvoke']),
    ]
    proposal = {
        'schema': 'recursive_name_promotion_source_design_v1', 'status': 'proposed_bounded_interfaces_and_source_audit_no_implementation',
        'recorded_utc': datetime.now(timezone.utc).isoformat(), 'design': ref(DOC),
        'source_audit': ref(DEST / 'source-anchors.json'), 'input_inventory_before': ref(DEST / 'inputs-before.json'),
        'input_inventory_after': ref(DEST / 'inputs-after.json'), 'preparation_script': ref(Path(__file__)),
        'frozen694_plan': ref(plan_path), 'frozen694_pins': ref(pins_path),
        'frozen694_sources_unchanged': True, 'all_bound_source_and_control_hashes_unchanged': True,
        'rocq_declaration_anchors': len(anchors), 'upstream_files_checked_against_pinned_source': len(upstream),
        'generated_source_declarations_anchored': sum(len(r['declarations']) for r in generated),
        'proposed_endpoint': 'Successful finite actual promote_n constructs a live persistent typed name and preserves canonical denotation, eleven-clause WF, sound memo, exact scratch tables/mode/flag, full physical names, pool and query context.',
        'recommended_first_increment': ['F1', 'F2', 'F3'],
        'dependency_frontier': [{'id': i, 'title': title, 'requires_new_groups': required, 'missing_work': work,
                                 'existing_source_interfaces': interfaces, 'new_group_status': 'not_implemented_or_proved'}
                                for i, title, required, work, interfaces in frontier],
        'explicit_initial_premises': ['NPromotionWFAt hashes st rank', 'NLive st h', 'NameStores(nStoreGraph st)m',
            'NStoreNumbersFit st', 'NStoreStringsValid st', 'NameStringSlices m', 'PoolOK m',
            'NamePromotionMemoPhysical m memo (proposed transparent initial representation)',
            'NamePromotionMemoSound st memo (proposed initial structural invariant; empty-map specialization required)',
            'Exact source declarations/constructor bases', 'Successful actual outer invoke with finite interpreter fuel'],
        'memo_warning': 'Upstream PMemoR/VP alone does not establish liveness or equal denotation. Initial soundness is explicit and must be constructed from empty and preserved by actual calls; recursive endpoint assumptions are forbidden.',
        'numeric_warning': 'Existing number_actual_typed needs full NWFAt and cannot be applied on the flag-cleared image. Use a new original-eleven-WF persistent projection around WF-free number_invoke_actual.',
        'fuel_boundary': 'Simultaneous interpreter-fuel induction gives successful-run partial correctness. Source word fuel is decremented once before pn_arm; no totality/sufficient native execution-fuel theorem is claimed.',
        'name_level_boundary': 'PromoteL level-param calls promote_n then pi_param. Name-only proof does not preserve complete nested L/Ls/E/AState by itself.',
        'open_obligations': ['All new implementation and real kernel checks', 'Full source AM/error identity and synchronized four-store relation',
            'Sufficient fuel and allocating successful-run construction', 'Physical scratch drop/reset and saved-top restoration',
            'Scratch slot generations and epoch wrap', 'Actual native compiler/ABI/ISA execution refinement', 'Final integrated audits and full-port gate'],
        'new_v_files_created': False, 'existing_sources_edited': False, 'live_build_prefix_or_object_reads': False,
        'proof_coqdep_compiler_kernel_native_tools_executed': False, 'proof_lock_acquired': False,
        'source_git_blob_reads_only': True, 'execution_authorization': False, 'ready': False,
        'proof_acceptance': False, 'full_port_complete': False,
    }
    write(PROPOSAL, proposal)
    files = [DOC, PROPOSAL, Path(__file__), *sorted(p for p in DEST.iterdir() if p.is_file())]
    write(DEST / 'manifest.json', {'schema': 'recursive_name_promotion_design_source_freeze_v1',
        'files': {str(p.relative_to(ROOT)): sha(p) for p in files},
        'proof_tools_executed': False, 'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False})
    for p in [*files, DEST / 'manifest.json']:
        p.chmod(0o444)
    print(json.dumps({'design': ref(DOC), 'proposal': ref(PROPOSAL), 'manifest': ref(DEST / 'manifest.json'),
        'source_audit': ref(DEST / 'source-anchors.json'), 'rocq_anchors': len(anchors), 'upstream_files': len(upstream),
        'frozen694_unchanged': True, 'proof_tools_executed': False, 'full_port_complete': False}, indent=2))


if __name__ == '__main__':
    main()
