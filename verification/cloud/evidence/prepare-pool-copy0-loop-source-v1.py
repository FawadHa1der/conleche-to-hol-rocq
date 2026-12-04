#!/usr/bin/env python3
"""Freeze an additive source candidate; never launch a proof or native tool."""
import hashlib
import importlib.util
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'
EVIDENCE = CLOUD / 'evidence/pool-copy0-loop-source-v1'

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def require(value, message):
    if not value:
        raise ValueError(message)

def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result

def write(path, value):
    with path.open('x') as out:
        out.write(json.dumps(value, indent=2, sort_keys=True) + '\n')

def main():
    source = ROOT / 'rocq/AguaLArenaPoolCopy0Loop.v'
    require(sha(source) == 'e9d0edfab091d1dba89a70c6a66de10c9c12016ec36fb52534305796f4cbd00a', 'source changed')
    plan_path = CLOUD / 'pool-copy0-loop-linux-dependencies-v1.json'
    plan = json.loads(plan_path.read_text())
    deps = module('source_dependencies', CLOUD / 'rocq_dependencies.py')
    parser = module('constructor_parser', CLOUD / 'evidence/pool-alloc0-independent-source-review-v1.py')
    pins = {name: row['sha256'] for name, row in plan['modules'].items()}
    require(len(pins) == 211 and plan['targets'] == ['AguaLArenaPoolCopy0Loop'], 'unexpected closure')
    seen = set()
    for name in plan['order']:
        row = plan['modules'][name]
        path = ROOT / row['path']
        require(sha(path) == pins[name], f'source changed: {name}')
        require(deps.imports(path) == row['imports'], f'imports changed: {name}')
        require(set(row['imports']) <= seen, f'missing/non-topological import: {name}')
        seen.add(name)
    text = source.read_text()
    lexical = deps.uncomment(text)
    require(not re.search(r'\b(?:Admitted|admit|Axioms?|Parameters?)\b', lexical), 'unsafe source declaration')
    require(lexical.count('Proof.') == lexical.count('Qed.') == 8, 'unexpected proof count')
    def definition(name, following):
        return text.split(f'Definition {name} :=', 1)[1].split(f'Definition {following}', 1)[0].strip().removesuffix('.')
    body = definition('copy0Body', 'copy0Loop')
    loop = definition('copy0Loop', 'poolCopy0Body').replace('copy0Body', '(' + body + ')')
    enclosing = definition('poolCopy0Body', 'exactPoolCopy0').replace('copy0Loop', '(' + loop + ')')
    generated = Path('/workspace/.proof-native/linux-generated/AguaCheckerSourcePart041.v')
    require(sha(generated) == '9d0b9861f395ab48ac7342f0a442c700a31249a1396a62524ab90a7136c36044', 'generated source changed')
    literal = generated.read_text().split('Definition AguaCheckerSourceFn1314 : AguaL.fundecl := AguaL.FunDecl 2%nat 4%nat', 1)[1].split('Definition AguaCheckerSourceFn1315', 1)[0].strip().removesuffix('.')
    require(parser.tree(enclosing) == parser.tree(literal), 'literal constructor tree mismatch')
    require('Definition exactPoolCopy0 := FunDecl 2 4 poolCopy0Body.' in text, 'arity/locals changed')
    EVIDENCE.mkdir(exist_ok=False)
    with (EVIDENCE / source.name).open('xb') as out:
        out.write(source.read_bytes())
    pins_path = CLOUD / 'pool-copy0-loop-linux-source-pins-v1.json'
    write(pins_path, pins)
    statements = {m[1]: hashlib.sha256(m[0].removesuffix('\nProof.').encode()).hexdigest()
                  for m in re.finditer(r'\b(?:Theorem|Lemma)\s+(\w+)\b.*?\nProof\.', text, re.S)}
    require(len(statements) == 8, 'statement extraction mismatch')
    upstream = {str(p): sha(p) for p in [Path('/workspace/upstream-con-agua/ConAgua/Arena/Promote.lean'),
                                       Path('/workspace/upstream-con-agua/ConAgua/Arena/PromoteCopy.lean')]}
    report = {
        'schema': 'pool_copy0_loop_source_preparation_v1',
        'status': 'frozen_source_candidate_pending_independent_review_and_ordinary_elaboration',
        'ready': False, 'proof_acceptance': False, 'full_port_complete': False,
        'coqdep_executed': False, 'compiler_executed': False, 'kernel_executed': False,
        'source': {'path': str(source.relative_to(ROOT)), 'sha256': sha(source)},
        'source_snapshot': str((EVIDENCE / source.name).relative_to(ROOT)),
        'plan': {'path': str(plan_path.relative_to(ROOT)), 'sha256': sha(plan_path), 'modules': len(pins),
                 'local_import_edges': sum(len(r['imports']) for r in plan['modules'].values()),
                 'current_hashes_and_imports_match': True, 'scope': 'provisional source analysis; actual coqdep pending'},
        'pins': {'path': str(pins_path.relative_to(ROOT)), 'sha256': sha(pins_path), 'count': len(pins)},
        'generated_literal': {'path': str(generated), 'sha256': sha(generated), 'function': 'AguaCheckerSourceFn1314',
                              'parameters': 2, 'locals': 4, 'expanded_constructor_tree_matches': True},
        'upstream_commit': '25e131275d8e9df910c725eb770326f10a25a04e', 'upstream': upstream,
        'mapping': {'copy0Loop': 'Promote.lean copy0Loop, embedded in poolCopy0/Fn1314',
                    'cp0W': 'PromoteCopy.lean:46 recursive cp0W; remaining-natural-count presentation of the same ordered current-heap recurrence',
                    'copy0_loop_success': 'PromoteCopy.lean:74 copy0Loop_spec; successful execution direction, all non-counter locals preserved'},
        'statement_sha256': statements,
        'premises': {'body': 'actual successful step of exact embedded copy body',
                     'loop': 'actual successful exec of exact embedded loop at arbitrary fuel'},
        'derived': ['exact checked read/current-heap store effect', 'nonwrapping loop increment under true guard',
                    'entire ordered cp0W final heap', 'normal signal', 'every local except counter 3 preserved'],
        'not_assumed': ['final heap/model equality', 'read or destination bound', 'source/destination disjointness',
                        'successful callee contract', 'decoded instruction or endpoint'],
        'open': ['independent source review', 'ordinary elaboration/coqdep/kernel audit', 'whole allocator-plus-loop call composition',
                 'copied payload/slice/UTF8/StringQuery validity', 'termination/fuel sufficiency',
                 'persistent interning', 'promotion/reset', 'native correspondence'],
        'execution_authorization': False,
        'preparation_script_sha256': sha(__file__),
        'constructor_parser_sha256': sha(CLOUD / 'evidence/pool-alloc0-independent-source-review-v1.py'),
        'dependency_parser_sha256': sha(CLOUD / 'rocq_dependencies.py'),
    }
    report_path = CLOUD / 'pool-copy0-loop-source-preparation-v1.json'
    write(report_path, report)
    files = [source, EVIDENCE / source.name, plan_path, pins_path, report_path,
             CLOUD / 'POOL_COPY0_LOOP_SCOPE_V1.md', Path(__file__)]
    write(EVIDENCE / 'manifest.json', {'schema': 'pool_copy0_loop_source_freeze_v1',
          'proof_acceptance': False, 'full_port_complete': False,
          'files': {str(p.relative_to(ROOT)): sha(p) for p in files}})
    print(json.dumps({'source': sha(source), 'report': sha(report_path), 'plan': sha(plan_path),
                      'pins': sha(pins_path), 'manifest': sha(EVIDENCE / 'manifest.json'), 'modules': len(pins)}, indent=2))

if __name__ == '__main__':
    main()
