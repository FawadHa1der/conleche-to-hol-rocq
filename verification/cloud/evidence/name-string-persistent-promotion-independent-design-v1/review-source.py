#!/usr/bin/env python3
"""Independent source/anchor review only; no proof process or runtime evidence."""
import datetime
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path('/workspace/conleche-to-hol-rocq')
UPSTREAM = Path('/workspace/upstream-con-agua')
CLOUD = ROOT / 'verification/cloud'
SOURCE = CLOUD / 'evidence/name-string-persistent-promotion-design-v1'
OUT = CLOUD / 'name-string-persistent-promotion-independent-design-review-v1.json'
PINS = {
    CLOUD / 'NAME_STRING_PERSISTENT_PROMOTION_DESIGN_V1.md':
        '0184b4929850c01c1cdba78840308bfe19711aad0472cee73391add7fd193cef',
    CLOUD / 'name-string-persistent-promotion-design-v1.json':
        'c9e4f889a35aa14be402289fcc3cdbc884a955cbaf73eea392ea578070ee6a81',
    SOURCE / 'manifest.json':
        'e58890aabb0051d1fc73867bc0bc5770210d26bcbe5046cf5fd86e73d3b9812b',
    SOURCE / 'source-anchors.json':
        '06fc6ed98a3a9baf0fe4f46a4ba0aafb2d75bc1acb0f58b2ca36245bead964d5',
    SOURCE / 'preserved-prior-inputs.json':
        '7ceb10939ec9a4217437134e3348db485361c3edde047c031e1f536852267959',
    CLOUD / 'evidence/prepare-name-string-persistent-promotion-design-v1.py':
        '827978da4220bc965816e44c5598fe9c0455111e792f6edcdbc0cf78d115bcc4',
}
READS = {}


def source_bytes(path):
    path = Path(path)
    assert path.is_relative_to(ROOT) or path.is_relative_to(UPSTREAM), path
    assert '/.proof-' not in str(path), path
    assert path.suffix in {'.v', '.lean', '.md', '.json', '.py'}, path
    data = path.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    if path in READS:
        assert READS[path] == digest, ('source changed during review', str(path))
    READS[path] = digest
    return data


def check(path, expected):
    data = source_bytes(path)
    assert hashlib.sha256(data).hexdigest() == expected, str(path)
    return data


def load(path):
    return json.loads(source_bytes(path))


def main():
    assert not OUT.exists(), 'preserve previous review; choose a new version'
    for path, digest in PINS.items():
        check(path, digest)
    own_digest = hashlib.sha256(source_bytes(Path(__file__))).hexdigest()
    design = load(CLOUD / 'name-string-persistent-promotion-design-v1.json')
    manifest = load(SOURCE / 'manifest.json')
    anchors = load(SOURCE / 'source-anchors.json')
    preserved = load(SOURCE / 'preserved-prior-inputs.json')
    for key in ('execution_authorization', 'proof_acceptance', 'ready', 'full_port_complete',
                'actual_completed_audit_performed', 'actual_native_or_main_evidence_accessed',
                'proof_tools_executed', 'proof_lock_acquired', 'coqdep_executed',
                'rocq_implementation_added'):
        assert design[key] is False, key
    for row in manifest['files']:
        check(row['path'], row['sha256'])
    assert len(preserved['sha256']) == design['preserved_paths'] == 1179
    for path, digest in preserved['sha256'].items():
        check(path, digest)
    assert preserved['external_generated_source_content_rehashed'] is False
    assert [row['module_count'] for row in preserved['plans']] == [628, 492, 1216, 1216]
    for row in preserved['plans']:
        plan = json.loads(check(row['path'], row['sha256']))
        assert plan['module_count'] == row['module_count']
        assert plan['targets'] == row['targets']

    assert len(anchors['rocq_declarations']) == 80
    assert len({row['path'] for row in anchors['rocq_declarations']}) == 25
    for row in anchors['rocq_declarations']:
        text = check(row['path'], row['file_sha256']).decode()
        statement = row['statement']
        assert hashlib.sha256(statement.encode()).hexdigest() == row['statement_sha256']
        # Check anchored exact text at its recorded line without using the producer's extractor.
        start = sum(len(s) for s in text.splitlines(keepends=True)[:row['start_line'] - 1])
        assert text.startswith(statement, start), (row['path'], row['declaration'])
        assert text.count(statement) == 1, (row['path'], row['declaration'])

    lock = load(ROOT / 'UPSTREAM.lock.json')
    commit = lock['con-agua']['commit']
    assert commit == anchors['con_agua_commit'] == '25e131275d8e9df910c725eb770326f10a25a04e'
    assert lock['con-agua-vendor']['con-ron'] == anchors['vendor_con_ron_commit_from_lock'] == \
        '97eead2d5b496f1017da5d11fe08bb1cb328eb7d'
    assert len(anchors['upstream']) == 8
    excerpts = 0
    for row in anchors['upstream']:
        path = Path(row['path'])
        data = check(path, row['sha256'])
        assert row['pinned_con_agua_commit'] == commit
        # This is a read-only source-object query, not a proof/native subprocess.
        git = subprocess.run(['/usr/bin/git', '-C', str(UPSTREAM), 'show',
                              commit + ':' + str(path.relative_to(UPSTREAM))],
                             check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        assert data == git.stdout, path
        lines = data.decode().splitlines(keepends=True)
        for item in row['declarations']:
            excerpt = ''.join(lines[item['start_line'] - 1:item['end_line'] - 1])
            assert hashlib.sha256(excerpt.encode()).hexdigest() == item['source_excerpt_sha256']
            excerpts += 1
    assert excerpts == 14

    # Include whole supporting files whose declarations exceed the producer's statement anchors.
    for filename in ('AguaLArenaNameStringPromotionPreparation.v',
                     'AguaLArenaNameStringPromotionBracket.v', 'AguaLArenaNameReflag.v',
                     'AguaLArenaStoreReflag.v', 'AguaLArenaTypedNamePromotionWF.v',
                     'AguaLArenaTypedNameInternWF.v', 'AguaLArenaTypedNameInternTables.v',
                     'AguaLArenaTypedNameOperations.v', 'AguaLTypedNameStringInternActual.v',
                     'AguaLArenaProtectedObservations.v', 'AguaLArenaPoolGrow0.v'):
        source_bytes(ROOT / 'rocq' / filename)
    # A finite final source observation; no assertion of atomicity against write-and-restore.
    for path, digest in list(READS.items()):
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, ('final source hash', str(path))

    report = {
        'schema': 'name_string_persistent_promotion_independent_design_review_v1',
        'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'reviewer': '/root/hol_audit',
        'status': 'source_design_review_no_blocking_issue_identified',
        'design_pins': {str(path): digest for path, digest in PINS.items()},
        'review_script': {'path': str(Path(__file__)), 'sha256': own_digest},
        'source_checks': {
            'preserved_prior_paths_rehashed': 1179,
            'all_observed_paths_rehashed_before_and_after': len(READS),
            'rocq_declarations_exact_text_and_hash': 80,
            'rocq_anchor_files': 25, 'upstream_files_equal_pinned_git_blobs': 8,
            'upstream_exact_excerpt_hashes': excerpts,
            'con_agua_commit': commit,
            'vendor_con_ron_revision_is_lock_metadata_not_independent_checkout': True,
            'external_generated_paths_in_old_plans_read_as_metadata_only': True,
        },
        'findings': [
            'Pinned pi_nstr performs optional pool_copy0 before save/clear, calls intern_nstr with W0, then restores the identical arbitrary saved raw word. Existing literal-success/preparation statements expose those actual calls and states.',
            'Upstream NStore.internPersistent itself has persistent-only lookup. Ordinary enabled nStoreIntern has the scratch-hit shortcut. Proposed new operation correctly matches the former; no scratch-miss premise is added.',
            'The persistent fresh rank is the old persistent count; the update tests liveness in the original store and preserves original live scratch ranks. Child liveness and child persistence are explicit and support the strict rank argument.',
            'Exactly eleven transient clauses are retained, omitting cross-tier freshness only. Neither full NWFAt nor NPromotionWFAt is asserted on the flag-cleared store with retained scratch rows. The proposed persistent append and checked lemmas remain to be proved.',
            'Capacity is needed only on persistent miss. The public theorem obtains checked success and miss capacity from actual string execution through the WF-free string_actual_typed theorem, not a callback or supplied endpoint.',
            'The flag-image equality uses persistent-child derived transport. Source NameHashPrimitives remain distinct from physical FNV/query hashes; no injectivity, source/physical hash equality, or final hash oracle is introduced.',
            'NameStores gives address room for CTL[1]; NameObserved identifies only the nonzero Boolean observation. Restoring saved needs no canonical W0/W1 premise. The separate reflag_count restriction is on tier t, not stored word w.',
            'CStr ConstructorFrame preserves both pool arrays, PT0, CTL[0] and sizes, supporting PoolOK, both queries and SlKeep when composed with original copy preservation. Grow0 is retained only for the actual copy intermediate, not for the counter-mutating final state.',
            'Complete typed scratch tables and final both-tier NameStores are preserved in the proposed statement. Broad CStr frame permits both string tiers and cannot prove raw scratch record/slot byte equality; a separate actual W0-branch tier frame is explicitly deferred.',
            'The local successful-call result assumes an already-live persistent parent. Actual recursive promoteN, synchronized four-store flags, failure restoration, physical scratch reset, saved-top restoration, generation invalidation and epoch wrap remain open.',
        ],
        'blocking_findings': [],
        'remaining_work': [
            'Implement independently named persistent operations and their exact off-image equation.',
            'Construct and kernel-check eleven-clause persistent append/checked preservation with original-store rank.',
            'Derive pool-frame helper and compose actual prepared copy/flag/interner/restoration states.',
            'Review a fresh exact source/dependency closure before any authorized compiler/kernel replay.',
            'Prove any optional raw scratch byte frame from selected-tier execution before adding it to a result.',
        ],
        'proof_acceptance': False, 'execution_authorization': False, 'ready': False,
        'full_port_complete': False, 'implementation_added': False,
        'proof_tools_executed': False, 'coqdep_executed': False, 'proof_lock_acquired': False,
        'actual_completed_audit_performed': False, 'actual_native_or_main_evidence_accessed': False,
        'subprocess_scope': 'Eight read-only git show queries of pinned upstream source blobs only.',
        'source_hash_observation_limit': 'Finite before/after content checks, not an atomic concurrent-write guarantee.',
    }
    with OUT.open('x') as stream:
        json.dump(report, stream, indent=2, sort_keys=True)
        stream.write('\n')
    print(json.dumps({'report': str(OUT), 'sha256': hashlib.sha256(OUT.read_bytes()).hexdigest(),
                      'observed_source_paths': len(READS), 'status': report['status']}))


if __name__ == '__main__':
    main()
