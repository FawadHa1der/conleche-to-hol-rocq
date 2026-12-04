#!/usr/bin/env python3
"""Independent frozen-source review. Does not execute a proof/native tool."""
import datetime
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
NAMES = ['AguaLArenaNameStringPromotionBracket', 'AguaLArenaNameStringPromotionPreparation']

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def read(path):
    return json.loads(Path(path).read_bytes())

def syntax_tree(source):
    """Parse the small fixed-arity constructor language, independently of author."""
    source = re.sub(r'\b(?:AguaL|X64Words|X64CompilerBin)\.', '', source)
    source = re.sub(r'%(?:nat|Z)', '', source)
    pattern = r'"[^"\\]*"|[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[()\[\];]'
    tokens = re.findall(pattern, source)
    need(re.sub(r'\s', '', ''.join(tokens)) == re.sub(r'\s', '', source), 'unrecognized constructor text')
    arities = {'FunDecl': 3, 'Seq': 2, 'Ite': 3, 'Compare': 3, 'Ne': 0,
               'Binary': 3, 'BShr': 0, 'Var': 1, 'Const': 1, 'W': 1,
               'Call': 3, 'Skip': 0, 'Assign': 2, 'Ld64': 2, 'St64': 3, 'Return': 1}
    pos = 0
    def parse():
        nonlocal pos
        need(pos < len(tokens), 'missing constructor argument')
        token = tokens[pos]
        pos += 1
        if token == '(':
            node = parse()
            need(pos < len(tokens) and tokens[pos] == ')', 'unclosed/extra grouped constructor')
            pos += 1
            return node
        if token == '[':
            items = []
            if pos < len(tokens) and tokens[pos] != ']':
                items.append(parse())
                while pos < len(tokens) and tokens[pos] == ';':
                    pos += 1
                    items.append(parse())
            need(pos < len(tokens) and tokens[pos] == ']', 'unclosed constructor list')
            pos += 1
            return ['list', *items]
        if token in arities:
            return [token, *(parse() for _ in range(arities[token]))]
        need(token.isdecimal() or (token.startswith('"') and token.endswith('"')), 'unknown constructor: ' + token)
        return token
    tree = parse()
    need(pos == len(tokens), 'extra constructor terms')
    return tree

def main():
    manifest_path = CLOUD / 'evidence/name-string-promotion-bracket-source-v1/manifest.json'
    need(sha(manifest_path) == '9549bc56c5c82ab2612608dabb67b1981e53b4b64cd62bbd4bb3d73e4f17d57b', 'freeze changed')
    manifest = read(manifest_path)
    need(len(manifest['files']) == 7, 'wrong frozen membership')
    for name, digest in manifest['files'].items():
        need(sha(ROOT / name) == digest, 'frozen member changed: ' + name)
    prep_path = CLOUD / 'name-string-promotion-bracket-source-preparation-v1.json'
    prep = read(prep_path)
    deps_path = CLOUD / 'rocq_dependencies.py'
    need(sha(deps_path) == 'e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c', 'source parser changed')
    spec = importlib.util.spec_from_file_location('pinned_source_dependencies', deps_path)
    deps = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(deps)
    statements = {}
    for name, count in zip(NAMES, [7, 4]):
        source_path = ROOT / 'rocq' / (name + '.v')
        row = prep['sources'][name]
        need(sha(source_path) == row['sha256'] == sha(ROOT / row['snapshot']), 'current/snapshot discrepancy')
        text = source_path.read_text()
        lexical = deps.uncomment(text)
        need(not re.search(r'\b(?:Admitted|admit|Axioms?|Parameters?|Abort)\b', lexical), 'forbidden proof declaration')
        need(lexical.count('Proof.') == lexical.count('Qed.') == count, 'proof delimiter count changed')
        headers = re.findall(r'(?m)^((?:Theorem|Lemma)\s+(\w+)\b.*?)(?=\nProof\.)', text, re.S)
        actual = {n: {'text': header, 'sha256': hashlib.sha256(header.encode()).hexdigest()} for header, n in headers}
        need(len(actual) == count and actual == row['statements'], 'statement text/hash changed')
        statements[name] = {n: r['sha256'] for n, r in actual.items()}
    generated = Path('/workspace/.proof-native/linux-generated/AguaCheckerSourcePart040.v')
    need(sha(generated) == '718e738513c726d4e6960f9c14d9a1034e0074b37a1b068a73cdf7555d44be8d', 'generated entry changed')
    source = (ROOT / 'rocq' / (NAMES[0] + '.v')).read_text()
    head = source.split('Definition piNStrCopyHead :=', 1)[1].split('Definition piNStrTail :=', 1)[0].strip().removesuffix('.')
    tail = source.split('Definition piNStrTail :=', 1)[1].split('Definition piNStrBody :=', 1)[0].strip().removesuffix('.')
    need('Definition piNStrBody := Seq piNStrCopyHead piNStrTail.' in source and 'Definition exactPiNStr := FunDecl 3 5 piNStrBody.' in source, 'alias or arity changed')
    entry = generated.read_text().split('Definition AguaCheckerSourceFn1282 : AguaL.fundecl :=', 1)[1].split('Definition AguaCheckerSourceFn1283', 1)[0].strip().removesuffix('.')
    tree = syntax_tree('FunDecl 3 5 (Seq (' + head + ') (' + tail + '))')
    need(tree == syntax_tree(entry), 'literal constructor tree differs from Fn1282')
    plan_path = CLOUD / 'name-string-promotion-bracket-linux-dependencies-v1.json'
    pins_path = CLOUD / 'name-string-promotion-bracket-linux-source-pins-v1.json'
    plan = read(plan_path)
    old_path = CLOUD / 'pool-copy0-string-query-linux-dependencies-v4.json'
    need(sha(old_path) == 'b2001a663326fe1641f41361068f33db1003a4a136f5d42564a264a31243b6a3', 'prior623 changed')
    old = read(old_path)
    need(plan == deps.plan(NAMES, extra_roots=[generated.parent]), 'complete regenerated source plan differs')
    need(plan['module_count'] == len(plan['modules']) == len(plan['order']) == len(set(plan['order'])) == 626, 'closure size changed')
    need(plan['targets'] == NAMES and sum(len(row['imports']) for row in plan['modules'].values()) == 5735, 'targets/edge count changed')
    need(read(pins_path) == {n: row['sha256'] for n, row in plan['modules'].items()}, 'source pins incomplete')
    need(all(plan['modules'][n] == row for n, row in old['modules'].items()), 'existing623 source row altered')
    need(set(plan['modules']) - set(old['modules']) == set(NAMES) | {'AguaCheckerSourcePart040'}, 'unexpected new dependency')
    seen = set()
    source_paths = {}
    for name in plan['order']:
        row = plan['modules'][name]
        path = (ROOT / row['path']).resolve(strict=True)
        need(path.is_relative_to(ROOT) or path.is_relative_to(generated.parent), 'unexpected source root')
        need(sha(path) == row['sha256'] and deps.imports(path) == row['imports'], 'current source/import mismatch: ' + name)
        need(set(row['imports']) <= seen, 'incomplete/non-topological source map')
        seen.add(name)
        source_paths[str(path)] = row['sha256']
    for name, digest in prep['upstream_pins'].items():
        need(sha(name) == digest, 'upstream file changed')
    correction_path = CLOUD / 'name-string-promotion-bracket-source-reference-correction-v1.json'
    correction = read(correction_path)
    need(correction['original_preparation_sha256'] == sha(prep_path) and correction['source_and_plan_bytes_changed'] is False, 'reference correction not bound to reviewed preparation')
    promote = Path('/workspace/upstream-con-agua/ConAgua/Arena/Promote.lean').read_text().splitlines()
    promote_pi = Path('/workspace/upstream-con-agua/ConAgua/Arena/PromotePi.lean').read_text().splitlines()
    need('def piNStr' in promote[140] and 'theorem piNStr_spec' in promote_pi[131] and 'theorem pc_cases' in promote_pi[291], 'corrected upstream line references differ')
    for name, digest in manifest['files'].items():
        need(sha(ROOT / name) == digest, 'frozen member changed during review')
    for path, digest in source_paths.items():
        need(sha(path) == digest, 'source changed during review')
    report = {
        'schema': 'name_string_promotion_bracket_independent_source_review_v1',
        'reviewer': '/root/toolchain', 'reviewed_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'status': 'source_and_metadata_review_passed_pending_ordinary_elaboration_and_actual_kernel',
        'source_review_pass': True, 'review_script_sha256': sha(__file__), 'freeze_sha256': sha(manifest_path),
        'source_sha256': {name: prep['sources'][name]['sha256'] for name in NAMES},
        'statement_headers_sha256': statements, 'proof_qed_pairs': [7, 4],
        'exact_entry': {'generated_source_sha256': sha(generated), 'function': 'AguaCheckerSourceFn1282',
                        'independent_fixed_arity_constructor_parse_equal': True,
                        'parsed_tree_sha256': hashlib.sha256(json.dumps(tree, separators=(',', ':')).encode()).hexdigest()},
        'source_plan': {'sha256': sha(plan_path), 'pins_sha256': sha(pins_path), 'module_count': 626, 'edge_count': 5735,
                        'all_current_sources_imports_topology_rechecked': True, 'regenerated_complete_plan_equal': True,
                        'all_prior623_rows_byte_equal': True, 'additional_modules': sorted(set(plan['modules']) - set(old['modules']))},
        'upstream_pins': prep['upstream_pins'], 'source_reference_correction_sha256': sha(correction_path),
        'control_flow_review': [
            'Exact Fn1282 has the optional high-offset actual pool_copy0 call before CTL[1] load and clear; the model retains that invocation as a conclusion.',
            'The tail success proof derives the actual saved load, both successful store bounds and the actual intern_nstr invocation on the physically cleared state.',
            'invoke restores caller locals, so the saved local survives the actual interner call; arbitrary callee return lists are preserved and the real setLocs/Return behavior selects headD zero.',
            'The whole invocation derives a successor outer fuel, and both nested calls use exec at that predecessor fuel; no invocation success or endpoint is assumed in addition to the original actual successful call.',
            'Low copy-head branch is identity and SlKeep; high branch uses original-memory PoolOK, StringQuery, NameStores and NameStringSlices plus the derived actual pool_copy0 invocation to obtain ScratchCopy0Result.',
            'The source-high query derives scratch applicability through the existing copy facts, and the original flag is preserved by the copy frame before being saved; successful final checked store restores the exact raw word.'
        ],
        'premise_review': 'No Grow0, SlKeep, copied payload, output query, decoded endpoint, callee contract, saved-word equation or checked-store bound is supplied as a new endpoint premise. The original PoolOK, valid StringQuery, full two-tier NameStores and NameStringSlices and the three exact source lookups remain explicit.',
        'scope_limits': [
            'Successful-execution decomposition and pre-clear copy preparation only; not the full upstream ArenaD or typed internPersistentN correspondence.',
            'No NameStores, NWF or NPromotionWF is asserted for the cleared image or final interner result.',
            'Physical reflag transport, actual typed interner application, all eleven transient preservation clauses and epoch-aware scratch reset remain open.',
            'No failure restoration, termination, compiler/ISA correspondence or hardware execution claim.',
            'No Rocq elaboration or kernel check was run. Ordinary elaboration remains a separate gate, including opaque reductions and explicit-argument/tactic inference.'
        ],
        'proof_sources_modified': False, 'proof_tools_executed': False, 'proof_lock_acquired': False,
        'execution_authorization': False, 'ready': False, 'proof_acceptance': False, 'full_port_complete': False
    }
    dest = CLOUD / 'name-string-promotion-bracket-independent-source-review-v1.json'
    with dest.open('x') as stream:
        json.dump(report, stream, indent=2, sort_keys=True)
        stream.write('\n')
    print(json.dumps({'report': str(dest.relative_to(ROOT)), 'sha256': sha(dest), 'source_review_pass': True}))

if __name__ == '__main__':
    main()
