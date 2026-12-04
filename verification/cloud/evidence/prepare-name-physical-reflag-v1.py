#!/usr/bin/env python3
"""Freeze additive exact physical reflag transport; never run proof tools."""
import hashlib
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
DEST = CLOUD / 'evidence/name-physical-reflag-source-v1'
NAMES = ['AguaLArenaStoreReflag', 'AguaLArenaNameReflag']

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def read(path):
    return json.loads(Path(path).read_bytes())

def write(path, value):
    with Path(path).open('x') as f:
        json.dump(value, f, indent=2, sort_keys=True)
        f.write('\n')

def main():
    sys.path.insert(0, str(CLOUD))
    sys.path.insert(0, str(ROOT / 'verification'))
    import rocq_dependencies as deps
    import check_rocq_tokens as scanner
    need(sha(CLOUD / 'rocq_dependencies.py') == 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c', 'source parser changed')
    prior = CLOUD / 'name-string-promotion-bracket-linux-dependencies-v1.json'
    prior_pins = CLOUD / 'name-string-promotion-bracket-linux-source-pins-v1.json'
    need(sha(prior) == 'c8655618e176b72e06a72e8c28e4ab13716dff1894d63a31cd07e0d1ff4e3a9e', 'frozen626 plan changed')
    need(sha(prior_pins) == 'f3a97cbba76197a0e8722f0b6fc77f3495130ebe857dc8e46c5d75765b8f0b82', 'frozen626 pins changed')
    freezes = {
        'evidence/name-string-promotion-bracket-source-v1/manifest.json': '9549bc56c5c82ab2612608dabb67b1981e53b4b64cd62bbd4bb3d73e4f17d57b',
        'evidence/pool-alloc0-selector-repair-v4/manifest.json': '4e2b5d723b054a76fa5e5d87726648413a939c584fa51a52e87c93983c80f661',
    }
    for name, digest in freezes.items():
        manifest = CLOUD / name
        need(sha(manifest) == digest, 'old freeze changed')
        for member, h in read(manifest)['files'].items():
            need(sha(ROOT / member) == h, 'old frozen member changed')
    old = read(prior)
    plan = deps.plan(old['targets'] + NAMES, extra_roots=[Path('/workspace/.proof-native/linux-generated')])
    need(plan['module_count'] == len(plan['order']) == len(plan['modules']) == 628, 'wrong complete source closure')
    need(sum(len(r['imports']) for r in plan['modules'].values()) == 5776, 'unexpected edge count')
    need(set(plan['modules']) - set(old['modules']) == set(NAMES), 'unexpected new dependency')
    need(all(plan['modules'][n] == row for n, row in old['modules'].items()), 'existing626 source row changed')
    seen = set()
    for name in plan['order']:
        row = plan['modules'][name]
        path = (ROOT / row['path']).resolve(strict=True)
        need(path.is_relative_to(ROOT) or path.is_relative_to('/workspace/.proof-native/linux-generated'), 'unexpected source root')
        need(sha(path) == row['sha256'] and deps.imports(path) == row['imports'], 'source/import mismatch')
        need(set(row['imports']) <= seen, 'non-topological source closure')
        seen.add(name)
    DEST.mkdir(exist_ok=False)
    files = [Path(__file__)]
    sources = {}
    for name, expected in zip(NAMES, [21, 26]):
        path = ROOT / 'rocq' / (name + '.v')
        text = path.read_text()
        need(not scanner.forbidden_tokens(text), 'forbidden source token')
        lexical = deps.uncomment(text)
        need(lexical.count('Proof.') == lexical.count('Qed.') == expected, 'unexpected proof count')
        headers = re.findall(r'(?m)^((?:Theorem|Lemma)\s+(\w+)\b.*?)(?=\nProof\.)', text, re.S)
        need(len(headers) == expected, 'unexpected statement inventory')
        snapshot = DEST / path.name
        with snapshot.open('xb') as f:
            f.write(path.read_bytes())
        files.append(snapshot)
        sources[name] = {'path': str(path.relative_to(ROOT)), 'sha256': sha(path), 'proof_qed_pairs': expected,
                         'snapshot': str(snapshot.relative_to(ROOT)),
                         'statements': {n: {'text': h, 'sha256': hashlib.sha256(h.encode()).hexdigest()} for h, n in headers}}
    pp = CLOUD / 'name-physical-reflag-linux-dependencies-v1.json'
    sp = CLOUD / 'name-physical-reflag-linux-source-pins-v1.json'
    write(pp, plan)
    write(sp, {n: row['sha256'] for n, row in plan['modules'].items()})
    files.extend([pp, sp])
    observed = ['AguaLArenaStoreObservation', 'AguaLArenaStoreReadFrame', 'AguaLArenaRelation', 'AguaLArenaSchema',
                'AguaLArenaSchemas', 'AguaLArenaSlots', 'AguaLArenaNameStores', 'AguaLArenaNamePhysical',
                'AguaLArenaNameStringRelation', 'AguaLArenaNameNumberRelation', 'AguaLArenaNameStringSlices',
                'AguaLArenaPool', 'AguaLArenaPoolPrefix', 'AguaLTypedNameStringQuery',
                'AguaLArenaTypedNameLevelStore', 'AguaLArenaTypedNameProjection', 'AguaLArenaTypedNameWF', 'AguaLArenaTypedNamePromotionWF']
    upstream = [Path('/workspace/upstream-con-agua/ConAgua/Arena') / n
                for n in ['ConsLibRel.lean', 'PromoteFlag.lean', 'PromoteTwin.lean']]
    report = {
        'schema': 'name_physical_reflag_source_preparation_v1',
        'status': 'additive_source_frozen_for_independent_review_no_proof_execution', 'sources': sources,
        'upstream_pins': {str(p): sha(p) for p in upstream},
        'unchanged_observed_definition_pins': {str((ROOT / 'rocq' / (n + '.v')).relative_to(ROOT)): sha(ROOT / 'rocq' / (n + '.v')) for n in observed},
        'footprint': {
            'whole_control_array_helpers': ['StoreObservation', 'NameArrayFrame'],
            'existing_narrow_helper': 'StoreReadFrame already observes only size/generation/counts/arrays but requires unchanged CTL[1]. It is not edited or applied across a changed flag.',
            'full_store_control_observations': ['CTL array length', 'CTL[62] generation base', 'CTL[1] Boolean mode', 'schema countAddress and countAddress+1'],
            'name_count_cells': {'anonymous': [34, 35], 'string': [36, 37], 'number': [38, 39]},
            'name_record_slot_arrays': {'anonymous': [33, 34], 'string': [35, 36], 'number': [37, 38]},
            'other_observations': ['Both tiers of record and slot arrays', 'Both pool arrays for string data', 'CTL[0] top and PT0[0] saved top for slice liveness'],
            'new_generic_relation': 'StoreReflagObservation preserves CTL length/62, precisely two count cells, and all separate record/slot arrays. The final mode equation is separate.',
            'arbitrary_count_tier_word_frame_claimed': False,
        },
        'mapping': {
            'exact_reflag_store': 'ConsLibRel.lean:431 ConsR.setFlag; full two-tier relation with concrete R/hash/key frames discharged by callers',
            'name_stores_reflag': 'PromoteFlag.lean:36 ArenaR.flag restricted to the three complete name stores, not full ArenaR/ArenaD',
            'nReflag': 'PromoteTwin.lean:32 setOn / :37 onA, NStore component only, retaining both tables',
            'n_reflag_persistent_derived': 'Persistent-parent case needed by PromoteTwin.lean:51 nder_off; full view/internPersistent equation remains open'},
        'exact_public_scope': {
            'name_store_premise': 'Original unchanged full NameStores graph m only; actual CTL[1] bound is derived from its room clause.',
            'result': 'Full NameStores on the same two tables at the explicitly new flag mode, for exact set64 CTL[1] w.',
            'query_and_slice_premises': 'Original NameStringSlices / StringQuery are explicit and preserved through flag-independent cells and arrays.',
            'pool_facts': 'PoolOK, full PoolSlKeep, both pool arrays, pool words/bytes, top/saved top/capacity are preserved; raw memory bytes/globals follow exact set64.',
            'typed_facts': 'nReflag retains nPers/nScr, its graph is exactly nameGraphReflag, restoring the original mode returns the original store, and persistent derived reads are unchanged.',
            'not_assumed': ['Final NameStores', 'Final invariant or endpoint equivalence', 'CTL[1] bound at the NameStores entry point', 'Arbitrary-tier count separation'],
            'not_claimed': ['NWF or NPromotionWF for off plus retained scratch rows', 'CoreModeOK under flag clear with high top',
                            'Full ArenaD or four nested-store flag synchrony', 'Actual typed interner composition/persistent preservation',
                            'Recursive promotion or epoch-aware scratch reset/dropScratch', 'Native correspondence or proof acceptance']},
        'plan': {'path': str(pp.relative_to(ROOT)), 'sha256': sha(pp), 'modules': 628, 'local_import_edges': 5776,
                 'pins_path': str(sp.relative_to(ROOT)), 'pins_sha256': sha(sp), 'pin_count': 628,
                 'previous626_rows_identical': True, 'only_added_modules': NAMES},
        'preserved_freezes': freezes, 'prior626_plan_sha256': sha(prior), 'prior626_pins_sha256': sha(prior_pins),
        'proof_tools_executed': False, 'coqdep_executed': False, 'proof_lock_acquired': False,
        'execution_authorization': False, 'ready': False, 'proof_acceptance': False, 'full_port_complete': False,
    }
    rp = CLOUD / 'name-physical-reflag-source-preparation-v1.json'
    write(rp, report)
    files.append(rp)
    write(DEST / 'manifest.json', {'schema': 'name_physical_reflag_freeze_v1',
                                 'files': {str(p.relative_to(ROOT)): sha(p) for p in files},
                                 'ready': False, 'proof_acceptance': False, 'full_port_complete': False})
    print(json.dumps({'sources': {n: r['sha256'] for n, r in sources.items()}, 'plan_sha256': sha(pp),
                      'pins_sha256': sha(sp), 'preparation_sha256': sha(rp), 'manifest_sha256': sha(DEST / 'manifest.json')}, indent=2))

if __name__ == '__main__':
    main()
