#!/usr/bin/env python3
"""Source-only allocator closure and exact generated-constructor comparison."""
import datetime
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[4]
CLOUD = ROOT / 'verification/cloud'
EVIDENCE = Path(__file__).resolve().parent
sys.path.insert(0, str(CLOUD))
import rocq_dependencies as dependencies
import rocq_extend as extension
import rocq_partial as partial

def sha(path):
    with Path(path).open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()

def read(path):
    return json.loads(Path(path).read_text())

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
                assert tokens[pos] == ')'
                pos += 1
            elif token == '[':
                items = []
                while tokens[pos] != ']':
                    items.append(expression({';', ']'}))
                    if tokens[pos] == ';':
                        pos += 1
                pos += 1
                item = ('list', *items)
            else:
                assert token not in (')', ']', ';')
                item = token
            terms.append(item)
        return terms[0] if len(terms) == 1 else ('apply', *terms)
    result = expression(set())
    assert pos == len(tokens)
    return result

def main():
    source = ROOT / 'rocq/AguaLArenaPoolAlloc0.v'
    generated = Path('/workspace/.proof-native/linux-generated/AguaCheckerSourcePart041.v')
    assert sha(source) == '2fc0a09e4ad5d3a51780182a24ecc58aee97fbc7f412a82372f234738d305cf6'
    assert sha(generated) == '9d0b9861f395ab48ac7342f0a442c700a31249a1396a62524ab90a7136c36044'
    text, literal = source.read_text(), generated.read_text()
    body = text.split('Definition poolAlloc0Body :=', 1)[1].split('Definition exactPoolAlloc0', 1)[0].strip().removesuffix('.')
    reference = literal.split('Definition AguaCheckerSourceFn1312 : AguaL.fundecl := AguaL.FunDecl 1%nat 3%nat', 1)[1].split('Definition AguaCheckerSourceFn1313', 1)[0].strip().removesuffix('.')
    assert 'Definition exactPoolAlloc0 := FunDecl 1 3 poolAlloc0Body.' in text
    assert constructor_tree(body) == constructor_tree(reference)
    lexical = dependencies.uncomment(text)
    assert not re.search(r'\b(?:Admitted|Axiom|Axioms|Parameter|Parameters|admit)\b', lexical)
    assert lexical.count('Proof.') == lexical.count('Qed.') == 6
    plan = dependencies.plan(['AguaLArenaPoolAlloc0'], extra_roots=[generated.parent])
    extension.validate_plan(plan)
    pins = {n: row['sha256'] for n, row in plan['modules'].items()}
    for n, row in plan['modules'].items():
        path = ROOT / row['path']
        assert sha(path) == row['sha256'] and dependencies.imports(path) == row['imports']
    checkpoint = ROOT / 'verification/x64/checker-typed-name-string-projection-checkpoint.json'
    assert sha(checkpoint) == '29e092855e613083e25bba4efc3be18712504b3565cddda538dd30a835b925b5'
    accepted = read(checkpoint)
    accepted = {n: row['source_sha256'] for n, row in {**accepted['dependencies'], **accepted['targets']}.items()}
    pending = [n for n in plan['order'] if accepted.get(n) != pins[n]]
    assert set(pending) == {'AguaLArenaPoolAlloc0', 'AguaLArenaPoolGrow0'}
    earlier = read(CLOUD / 'typed-string-followon11-linux-source-pins-v1.json')
    assert pins['AguaLArenaPoolGrow0'] == earlier['AguaLArenaPoolGrow0']
    plan_path = CLOUD / 'pool-alloc0-linux-dependencies-v1.json'
    pins_path = CLOUD / 'pool-alloc0-linux-source-pins-v1.json'
    partial.write_json(plan_path, plan)
    partial.write_json(pins_path, pins)
    provenance = extension.fresh.source_provenance(plan['modules'], pins_path)
    extension.copy_checked(source, EVIDENCE / source.name, sha(source))
    info = read('/workspace/.proof-native/linux-push-writer-partial583-v1/origin-info.json')
    reuse = extension.select_reuse(info['modules'], plan)
    upstream = [Path('/workspace/upstream-con-agua/ConAgua/Arena/Promote.lean'),
                Path('/workspace/upstream-con-agua/ConAgua/Arena/PromoteCopy.lean')]
    preserved = [CLOUD / n for n in ['rocq_fresh.py', 'rocq_dependencies.py', 'linux_job.py', 'rocq_extend.py',
                                    'rocq_partial.py', 'rocq_extend_partial.py', 'rocq_extend_partial_v2.py',
                                    'rocq_extend_partial_v3.py', 'typed-name-promotion-wf-source-review-v2.json',
                                    'typed-string-followon11-linux-dependencies-v1.json',
                                    'typed-string-followon11-linux-dependencies-v2.json',
                                    'typed-string-followon11-linux-source-pins-v1.json',
                                    'typed-string-followon11-linux-source-pins-v2.json']]
    report = {
        'schema': 'pool_alloc0_source_preparation_v1',
        'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'status': 'frozen_source_only_candidate_awaiting_independent_review_and_elaboration',
        'ready': False, 'proof_acceptance': False, 'full_port_complete': False,
        'compiler_executed': False, 'kernel_executed': False, 'coqdep_executed': False,
        'source': {'path': str(source.relative_to(ROOT)), 'sha256': sha(source),
                   'proof_qed_pairs': 6, 'direct_imports': plan['modules']['AguaLArenaPoolAlloc0']['imports'],
                   'snapshot': str((EVIDENCE / source.name).relative_to(ROOT))},
        'generated_entry': {'path': str(generated), 'sha256': sha(generated), 'entry': 'pool_alloc0',
                            'function': 'AguaCheckerSourceFn1312', 'parameters': 1, 'locals': 3,
                            'normalized_constructor_application_list_tree_matches': True,
                            'normalization': 'remove exact namespace/scoping annotations and redundant grouping only; retain every constructor, argument, number and list element'},
        'upstream': {str(p): sha(p) for p in upstream},
        'mapping': {'poolAlloc0Body': 'Promote.lean:95 poolAlloc0 and exact generated Fn1312',
                    'alloc0Q/alloc0Mem': 'PromoteCopy.lean:37 alloc0Q and :40 alloc0Mem',
                    'pool_alloc0_success': 'PromoteCopy.lean:99 poolAlloc0_spec; successful-call direction with actual checked loads/store bound',
                    'pool_alloc0_geometry': 'derive nonwrapping persistent interval from the two actual guards and initial PoolSmall',
                    'pool_alloc0_scratch_growth': 'allocation-only PT0 update yields existing PoolGrow0/SlKeep; does not copy cells'},
        'proof_structure': [
            'Literal constructor-tree equality fixes the exact code with one parameter and three initialized locals.',
            'Both branches inspect actual ld64 results, both capacity guards and actual St64 bound, derive returned point and single header write, and restore caller locals.',
            'Initial PoolSmall and successful guards imply unwrapped point+length, physical capacity and persistent-tier point/end.',
            'Initial PoolOK and scratch top select PT0; the exact derived write preserves both pool arrays, CTL, lengths, bytes and globals.',
            'Saved top rises without wrap inside capacity, yielding PoolGrow0; existing source lemmas yield PoolSlKeep and PoolOK, and the fresh interval is a persistent RecordSliceLive.'
        ],
        'public_scope': {
            'general_success_premises': ['lookup of exact function', 'actual successful invoke at arbitrary fuel'],
            'scratch_wrapper_additional_premises': ['initial PoolOK', 'initial top >= 2^40'],
            'not_assumed': ['final memory', 'final pool capacity', 'successful-readback equivalence', 'PT0 header store bound', 'whole final Growth or SlKeep'],
            'not_claimed': ['termination or fuel sufficiency', 'whole checker program lookup discharge', 'new cell contents/bytes/UTF8/StringQuery',
                            'embedded copy0Loop execution or callable loop entry', 'pool_copy0 result', 'persistent interning',
                            'whole promotion or scratch reset', 'native x64 simulation', 'compiled theorem or kernel acceptance']},
        'plan': {'path': str(plan_path.relative_to(ROOT)), 'sha256': sha(plan_path), 'modules': len(plan['modules']),
                 'historical_source_hash_matches': len(plan['modules']) - len(pending), 'pending': pending,
                 'local_import_edges': sum(len(row['imports']) for row in plan['modules'].values()),
                 'generated_modules': [n for n, row in plan['modules'].items() if Path(row['path']).is_absolute()]},
        'complete_source_pins': {'path': str(pins_path.relative_to(ROOT)), 'sha256': sha(pins_path), 'count': len(pins)},
        'source_provenance': provenance,
        'source_only_reuse_calculation': {'partial583_intersection_reusable': len(reuse),
                                         'would_compile': len(plan['modules']) - len(reuse),
                                         'not_an_execution_authorization': True},
        'preserved_files': {str(p.relative_to(ROOT)): sha(p) for p in preserved},
        'gate': {'open': False, 'requires': ['Independent source review of exact candidate.',
                                          'Current scheduled proofs finish and coordinator assigns serial slot.',
                                          'Actual dependency reconciliation, compilation, whole recursive kernel audit and result review.']},
    }
    partial.write_json(CLOUD / 'pool-alloc0-source-preparation-v1.json', report)
    print(json.dumps({'source': sha(source), 'plan': sha(plan_path), 'pins': sha(pins_path),
                      'report': sha(CLOUD / 'pool-alloc0-source-preparation-v1.json'),
                      'modules': len(plan['modules']), 'reusable_source_rows': len(reuse), 'ready': False}, indent=2))

if __name__ == '__main__':
    main()
