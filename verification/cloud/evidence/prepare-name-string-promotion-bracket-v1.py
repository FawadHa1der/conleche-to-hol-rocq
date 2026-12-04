#!/usr/bin/env python3
"""Source-only exact pi_nstr constructor check and complete additive map."""
import hashlib
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
DEST = CLOUD / 'evidence/name-string-promotion-bracket-source-v1'
NAMES = ['AguaLArenaNameStringPromotionBracket', 'AguaLArenaNameStringPromotionPreparation']

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def read(path):
    return json.loads(Path(path).read_bytes())

def write(path, obj):
    with Path(path).open('x') as f:
        json.dump(obj, f, indent=2, sort_keys=True)
        f.write('\n')

def constructor_tree(text):
    text = re.sub(r'\b(?:AguaL|X64Words|X64CompilerBin)\.', '', text)
    text = re.sub(r'%(?:nat|Z)', '', text)
    tokens = re.findall(r'[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[^\s]', text)
    pos = 0
    def expression(stop):
        nonlocal pos
        terms = []
        while pos < len(tokens) and tokens[pos] not in stop:
            token = tokens[pos]
            pos += 1
            if token == '(':
                item = expression({')'})
                need(pos < len(tokens) and tokens[pos] == ')', 'unclosed constructor group')
                pos += 1
            elif token == '[':
                items = []
                while pos < len(tokens) and tokens[pos] != ']':
                    items.append(expression({';', ']'}))
                    if pos < len(tokens) and tokens[pos] == ';':
                        pos += 1
                need(pos < len(tokens) and tokens[pos] == ']', 'unclosed constructor list')
                pos += 1
                item = ('list', *items)
            else:
                need(token not in (')', ']', ';'), 'unexpected constructor punctuation')
                item = token
            terms.append(item)
        return terms[0] if len(terms) == 1 else ('apply', *terms)
    result = expression(set())
    need(pos == len(tokens), 'unconsumed constructor tokens')
    return result

def main():
    prior = CLOUD / 'pool-copy0-string-query-linux-dependencies-v4.json'
    prior_pins = CLOUD / 'pool-copy0-string-query-linux-source-pins-v4.json'
    need(sha(prior) == 'b2001a663326fe1641f41361068f33db1003a4a136f5d42564a264a31243b6a3', 'frozen623 changed')
    need(sha(prior_pins) == 'b649d3447e0f425eb438f294cd30fa4631f6aded1d7b55bda4898adfa21a0575', 'frozen623 pins changed')
    frozen = CLOUD / 'evidence/pool-alloc0-selector-repair-v4/manifest.json'
    need(sha(frozen) == '4e2b5d723b054a76fa5e5d87726648413a939c584fa51a52e87c93983c80f661', 'pool v4 freeze changed')
    for name, digest in read(frozen)['files'].items():
        need(sha(ROOT / name) == digest, 'pool v4 frozen member changed')
    generated = Path('/workspace/.proof-native/linux-generated/AguaCheckerSourcePart040.v')
    need(sha(generated) == '718e738513c726d4e6960f9c14d9a1034e0074b37a1b068a73cdf7555d44be8d', 'generated Fn1282 source changed')
    text = (ROOT / 'rocq' / (NAMES[0] + '.v')).read_text()
    head = text.split('Definition piNStrCopyHead :=', 1)[1].split('Definition piNStrTail :=', 1)[0].strip().removesuffix('.')
    tail = text.split('Definition piNStrTail :=', 1)[1].split('Definition piNStrBody :=', 1)[0].strip().removesuffix('.')
    need('Definition piNStrBody := Seq piNStrCopyHead piNStrTail.' in text
         and 'Definition exactPiNStr := FunDecl 3 5 piNStrBody.' in text, 'unexpected body aliases or arity')
    literal = generated.read_text().split('Definition AguaCheckerSourceFn1282 : AguaL.fundecl := AguaL.FunDecl 3%nat 5%nat', 1)[1].split('Definition AguaCheckerSourceFn1283', 1)[0].strip().removesuffix('.')
    tree = constructor_tree('Seq (' + head + ') (' + tail + ')')
    need(tree == constructor_tree(literal), 'exact generated Fn1282 constructor mismatch')
    sys.path.insert(0, str(CLOUD))
    sys.path.insert(0, str(ROOT / 'verification'))
    import rocq_dependencies as deps
    import check_rocq_tokens as scanner
    need(sha(CLOUD / 'rocq_dependencies.py') == 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c', 'source parser changed')
    plan = deps.plan(NAMES, extra_roots=[generated.parent])
    old = read(prior)
    need(plan['module_count'] == len(plan['modules']) == len(plan['order']) == 626, 'wrong complete closure')
    need(sum(len(row['imports']) for row in plan['modules'].values()) == 5735, 'wrong edge count')
    need(all(plan['modules'][name] == row for name, row in old['modules'].items()), 'an existing623 row changed')
    need(set(plan['modules']) - set(old['modules']) == set(NAMES) | {'AguaCheckerSourcePart040'}, 'unexpected new prerequisite')
    seen = set()
    for name in plan['order']:
        row = plan['modules'][name]
        path = (ROOT / row['path']).resolve(strict=True)
        need(path.is_relative_to(ROOT) or path.is_relative_to(generated.parent), 'unexpected source root')
        need(sha(path) == row['sha256'] and deps.imports(path) == row['imports'], 'source/import mismatch')
        need(set(row['imports']) <= seen, 'non-topological source plan')
        seen.add(name)
    DEST.mkdir(exist_ok=False)
    files = [Path(__file__)]
    sources = {}
    for name, expected_proofs in zip(NAMES, [7, 4]):
        p = ROOT / 'rocq' / (name + '.v')
        source = p.read_text()
        need(not scanner.forbidden_tokens(source), 'forbidden lexical token')
        lexical = deps.uncomment(source)
        need(lexical.count('Proof.') == lexical.count('Qed.') == expected_proofs, 'unexpected proof count')
        headers = re.findall(r'(?m)^((?:Theorem|Lemma)\s+(\w+)\b.*?)(?=\nProof\.)', source, re.S)
        need(len(headers) == expected_proofs, 'unexpected statement inventory')
        snapshot = DEST / p.name
        with snapshot.open('xb') as f:
            f.write(p.read_bytes())
        files.append(snapshot)
        sources[name] = {'path': str(p.relative_to(ROOT)), 'sha256': sha(p), 'proof_qed_pairs': expected_proofs,
                         'snapshot': str(snapshot.relative_to(ROOT)),
                         'statements': {n: {'text': h, 'sha256': hashlib.sha256(h.encode()).hexdigest()} for h, n in headers}}
    treepath = DEST / 'exact-fn1282-constructor-tree.json'
    write(treepath, tree)
    files.append(treepath)
    pp = CLOUD / 'name-string-promotion-bracket-linux-dependencies-v1.json'
    sp = CLOUD / 'name-string-promotion-bracket-linux-source-pins-v1.json'
    write(pp, plan)
    write(sp, {name: row['sha256'] for name, row in plan['modules'].items()})
    files.extend([pp, sp])
    upstream = [Path('/workspace/upstream-con-agua/ConAgua/Arena') / name
                for name in ['Promote.lean', 'PromotePi.lean', 'PromoteFlag.lean', 'PromoteTwin.lean', 'ScratchRefine.lean']]
    report = {
        'schema': 'name_string_promotion_bracket_source_preparation_v1',
        'status': 'additive_source_frozen_for_independent_review_not_executed', 'sources': sources,
        'generated_entry': {'path': str(generated), 'sha256': sha(generated), 'function': 'AguaCheckerSourceFn1282',
                            'entry': 'pi_nstr', 'parameters': 3, 'locals': 5,
                            'constructor_application_list_tree_matches': True,
                            'normalization': 'Expand the two named statement definitions; remove only exact namespaces, nat/Z scope suffixes and redundant grouping. Every constructor, literal, name, argument and list entry is retained.'},
        'upstream_pins': {str(p): sha(p) for p in upstream},
        'mapping': {
            'piNStrBody': 'Promote.lean:141 piNStr; exact generated Fn1282',
            'pi_nstr_literal_success': 'PromotePi.lean:133 piNStr_spec successful direction; directly retains actual calls instead of assuming the pcW endpoint',
            'pi_nstr_tail_success': 'PromotePi.lean:63 piK and :69 piW; exact actual save/clear/call/restore sequence',
            'pi_nstr_copy_name_context': 'PromotePi.lean:290 pc_cases; scoped complete name stores/query and original-memory copy facts, not full ArenaD',
            'pi_nstr_literal_prepared': 'Successful Fn1282 preparation and raw saved-word restoration; typed interner and physical reset remain separate'},
        'premises': {
            'raw_literal': ['Exact pi_nstr lookup', 'Actual successful invoke at arbitrary fuel'],
            'prepared_literal_additions': ['Exact pool_copy0 and pool_alloc0 lookups', 'Original PoolOK', 'Original valid StringQuery',
                                          'Original NameStringSlices', 'Original complete two-tier NameStores'],
            'not_premises': ['Callee success/postcondition contract', 'Copied payload or output query', 'Header store bounds', 'Final heap/readback/endpoint equivalence',
                             'Final Grow0 or SlKeep', 'Full or transient WF on the flag-cleared image']},
        'derived_scope': [
            'Optional actual copy executes before CTL[1] is saved or cleared.',
            'Every nested call uses exec fuel from one outer successor; arbitrary return lists use the real headD-0 behavior.',
            'Actual saved load, both store bounds, actual cleared-state interner invocation, caller locals and exact restore heap are conclusions.',
            'Copy preparation retains the original payload, same complete name graph and slices, and a derived low query before clearing.',
            'No-copy uses identity and SlKeep; scratch-copy uses full ScratchCopy0Result/Grow0/SlKeep from the ORIGINAL memory.',
            'The exact saved raw word equals the original flag via the copy frame; a successful final store restores that word.'],
        'open_obligations': [
            'Physical CTL[1] reflag transport must retain both name tables; existing whole-control-array StoreObservation is insufficient.',
            'Apply actual string_actual_typed to the physically related flag-only image, without assuming NWF or NPromotionWF there.',
            'Construct the independent typed internPersistent operation equation and preservation of every one of the eleven NPromotionWFAt clauses after restoring the flag.',
            'Actual recursive promote_n and epoch-aware scratch_reset/dropScratch, including wraparound slot invalidation, are not proved.',
            'Only after actual physical reset and transient preservation can existing n_promotion_drop_full restore full twelve-clause NWF.',
            'Whole ArenaD, termination/fuel sufficiency, abort restoration, native correspondence and full-port completion remain open.'],
        'plan': {'path': str(pp.relative_to(ROOT)), 'sha256': sha(pp), 'modules': 626, 'local_import_edges': 5735,
                 'pins_path': str(sp.relative_to(ROOT)), 'pins_sha256': sha(sp), 'pin_count': 626,
                 'existing623_rows_byte_identical': True, 'only_added_modules': sorted(set(plan['modules']) - set(old['modules']))},
        'preserved_pool_v4_freeze_sha256': sha(frozen), 'prior623_plan_sha256': sha(prior), 'prior623_pins_sha256': sha(prior_pins),
        'validation': {'source_hashes_and_imports': True, 'exact_constructor_tree': True, 'lexical_preflight': True,
                       'compiler': False, 'coqdep': False, 'kernel': False, 'proof_lock_acquired': False},
        'execution_authorization': False, 'ready': False, 'proof_acceptance': False, 'full_port_complete': False,
    }
    rp = CLOUD / 'name-string-promotion-bracket-source-preparation-v1.json'
    write(rp, report)
    files.append(rp)
    write(DEST / 'manifest.json', {'schema': 'name_string_promotion_bracket_freeze_v1',
                                 'files': {str(p.relative_to(ROOT)): sha(p) for p in files},
                                 'ready': False, 'proof_acceptance': False, 'full_port_complete': False})
    print(json.dumps({'sources': {n: r['sha256'] for n, r in sources.items()}, 'plan_sha256': sha(pp),
                      'pins_sha256': sha(sp), 'preparation_sha256': sha(rp), 'manifest_sha256': sha(DEST / 'manifest.json')}, indent=2))

if __name__ == '__main__':
    main()
