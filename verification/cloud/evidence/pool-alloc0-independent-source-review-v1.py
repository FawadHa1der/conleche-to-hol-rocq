#!/usr/bin/env python3
"""Read-only source/plan checks; does not launch proof tools or alter inputs."""
import hashlib
import importlib.util
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[3]
CLOUD = ROOT / 'verification/cloud'

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def require(value, message):
    if not value:
        raise ValueError(message)

def load(name):
    return json.loads((CLOUD / name).read_text())

def tree(text):
    text = re.sub(r'\b(?:AguaL|X64CompilerBin|X64Words)\.', '', text)
    text = re.sub(r'%(?:Z|nat)\b', '', text)
    tokens = re.findall(r'[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[^\s]', text)
    index = 0
    def expr(stops):
        nonlocal index
        terms = []
        while index < len(tokens) and tokens[index] not in stops:
            t = tokens[index]
            index += 1
            if t == '(':
                t = expr({')'})
                require(index < len(tokens) and tokens[index] == ')', 'unbalanced group')
                index += 1
            elif t == '[':
                items = []
                while index < len(tokens) and tokens[index] != ']':
                    items.append(expr({';', ']'}))
                    if index < len(tokens) and tokens[index] == ';':
                        index += 1
                require(index < len(tokens) and tokens[index] == ']', 'unbalanced list')
                index += 1
                t = ('list', *items)
            else:
                require(t not in [')', ']', ';'], 'unexpected delimiter')
            terms.append(t)
        require(bool(terms), 'empty application')
        return terms[0] if len(terms) == 1 else ('apply', *terms)
    result = expr(set())
    require(index == len(tokens), 'unparsed tokens')
    return result

def main():
    plan = load('pool-alloc0-linux-dependencies-v1.json')
    pins = load('pool-alloc0-linux-source-pins-v1.json')
    preparation = load('pool-alloc0-source-preparation-v1.json')
    freeze = load('evidence/pool-alloc0-source-v1/freeze.json')
    for name, expected in freeze['files'].items():
        require(sha(ROOT / name) == expected, f'frozen file changed: {name}')
    spec = importlib.util.spec_from_file_location('reviewed_dependencies', CLOUD / 'rocq_dependencies.py')
    deps = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(deps)
    modules = plan['modules']
    require(set(modules) == set(pins) == set(plan['order']), 'plan/pin/order set mismatch')
    require(len(modules) == len(plan['order']) == 585, 'unexpected closure size')
    require(plan['targets'] == ['AguaLArenaPoolAlloc0'], 'unexpected target')
    seen = set()
    for name in plan['order']:
        row = modules[name]
        path = ROOT / row['path']
        require(sha(path) == row['sha256'] == pins[name], f'source changed: {name}')
        require(deps.imports(path) == row['imports'], f'import mismatch: {name}')
        require(set(row['imports']) <= seen, f'non-topological or missing import: {name}')
        seen.add(name)
    reachable = set()
    def visit(name):
        if name in reachable:
            return
        reachable.add(name)
        for dep in modules[name]['imports']:
            visit(dep)
    visit('AguaLArenaPoolAlloc0')
    require(reachable == set(modules), 'extraneous closure module')
    source = (ROOT / 'rocq/AguaLArenaPoolAlloc0.v').read_text()
    lexical = deps.uncomment(source)
    require(not re.search(r'\b(?:Admitted|admit|Axioms?|Parameters?)\b', lexical), 'unsafe source declaration')
    require(lexical.count('Proof.') == lexical.count('Qed.') == 6, 'unexpected proof structure')
    generated = Path(preparation['generated_entry']['path']).read_text()
    body = source.split('Definition poolAlloc0Body :=', 1)[1].split('Definition exactPoolAlloc0', 1)[0].strip().removesuffix('.')
    literal = generated.split('Definition AguaCheckerSourceFn1312 : AguaL.fundecl := AguaL.FunDecl 1%nat 3%nat', 1)[1].split('Definition AguaCheckerSourceFn1313', 1)[0].strip().removesuffix('.')
    require(tree(body) == tree(literal), 'literal constructor tree mismatch')
    require('Definition exactPoolAlloc0 := FunDecl 1 3 poolAlloc0Body.' in source, 'arity/locals changed')
    for path, expected in preparation['upstream'].items():
        require(sha(path) == expected, f'upstream changed: {path}')
    checkpoint_path = ROOT / 'verification/x64/checker-typed-name-string-projection-checkpoint.json'
    checkpoint = json.loads(checkpoint_path.read_text())
    historical = {name: row['source_sha256'] for name, row in {**checkpoint['dependencies'], **checkpoint['targets']}.items()}
    pending = sorted(n for n in modules if historical.get(n) != pins[n])
    require(pending == ['AguaLArenaPoolAlloc0', 'AguaLArenaPoolGrow0'], 'historical source mismatch')
    statements = {}
    for match in re.finditer(r'\b(?:Theorem|Lemma)\s+(\w+)\b.*?\nProof\.', source, re.S):
        statement = match.group(0).removesuffix('\nProof.')
        statements[match[1]] = hashlib.sha256(statement.encode()).hexdigest()
    require(len(statements) == 6, 'statement extraction mismatch')
    print(json.dumps({
        'schema': 'pool_alloc0_independent_source_review_v1',
        'reviewer': '/root/toolchain',
        'source_review_passed': True,
        'proof_acceptance': False, 'full_port_complete': False, 'ready': False,
        'compiler_executed': False, 'coqdep_executed': False, 'kernel_executed': False,
        'source': {'path': 'rocq/AguaLArenaPoolAlloc0.v', 'sha256': pins['AguaLArenaPoolAlloc0']},
        'plan': {'sha256': sha(CLOUD / 'pool-alloc0-linux-dependencies-v1.json'), 'modules': 585,
                 'edges': sum(len(r['imports']) for r in modules.values()), 'closed_and_topological': True,
                 'current_sources_and_imports_match': True, 'historical_source_matches': 583,
                 'not_historically_accepted': pending},
        'pins_sha256': sha(CLOUD / 'pool-alloc0-linux-source-pins-v1.json'),
        'freeze_sha256': sha(CLOUD / 'evidence/pool-alloc0-source-v1/freeze.json'),
        'preparation_sha256': sha(CLOUD / 'pool-alloc0-source-preparation-v1.json'),
        'mapping_correction_sha256': sha(CLOUD / 'pool-alloc0-source-mapping-v2.json'),
        'review_script_sha256': sha(__file__),
        'dependency_parser_sha256': sha(CLOUD / 'rocq_dependencies.py'),
        'upstream': preparation['upstream'],
        'mapping': {'literal': 'Promote.lean:95 poolAlloc0 / generated Fn1312; exact constructor tree, parameter count 1 and locals 3',
                    'alloc0Q': 'PromoteCopy.lean:39', 'alloc0Mem': 'PromoteCopy.lean:42',
                    'success': 'PromoteCopy.lean:99 poolAlloc0_spec; successful-call direction'},
        'statement_sha256': statements,
        'mathematical_review': [
            'Both real execution branches derive checked control/header loads, both guards, actual store bound, exact returned point/final heap and caller-local restoration.',
            'PoolSmall plus the two derived guards makes len64/sub/add nonwrapping and places both endpoints below 2^40.',
            'Initial PoolOK and top >= 2^40 select the saved-top branch; only PT0[0] changes, with bytes/globals and all other array sizes preserved.',
            'The derived write establishes every PoolGrow0 field; existing Grow0 lemmas preserve old-live slices and PoolOK. The new RecordSliceLive claim does not assert payload contents.'
        ],
        'not_assumed': ['final heap', 'final capacity', 'header store bound', 'PoolGrow0 or PoolSlKeep endpoint'],
        'open': ['ordinary Rocq elaboration', 'actual coqdep reconciliation', 'fresh recursive kernel audit and assumptions',
                 'termination/fuel sufficiency', 'whole program lookup discharge', 'pool_copy0 embedded loop/payload copying',
                 'copied UTF8/StringQuery validity', 'persistent interning', 'whole promotion/reset', 'native x64 correspondence'],
        'authorization': 'Source review only; coordinator assigns actual execution slot and profile separately.'
    }, indent=2, sort_keys=True))

if __name__ == '__main__':
    main()
