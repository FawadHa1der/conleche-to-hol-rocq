"""Independent F5 source/metadata audit; no producer or proof tool imports."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import traceback

ROOT = Path('/workspace/conleche-to-hol-rocq')
BASE = ROOT / 'verification/cloud'
OUT = BASE / 'evidence/name-promotion-reader-f5-independent-source-v1/audit-attempt02'
checked = {}
buffers = {}


def need(value, message):
    if not value:
        raise RuntimeError(message)


def read(path, expected=None):
    path = Path(path)
    if not path.is_absolute(): path = ROOT / path
    need(path.is_absolute(), 'absolute source path required')
    # Every outside-repository read is an explicitly selected source buffer.
    need(path.is_relative_to(ROOT) or path.suffix in ('.v', '.lean'), 'non-source external read refused')
    need(path.resolve(strict=True) == path, 'source path alias refused')
    data = path.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    need(expected is None or digest == expected, 'source digest differs: ' + str(path))
    need(str(path) not in checked or checked[str(path)] == digest, 'input changed during review')
    checked[str(path)] = digest
    buffers[str(path)] = data
    return data


def record(path, expected=None):
    return json.loads(read(path, expected))


def save(name, value):
    with (OUT / name).open('x') as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write('\n')


def strip_comments(text):
    result = []; pos = 0; depth = 0; quoted = False
    while pos < len(text):
        pair = text[pos:pos+2]; char = text[pos]
        if depth:
            if pair == '(*': depth += 1; result.extend('  '); pos += 2; continue
            if pair == '*)': depth -= 1; result.extend('  '); pos += 2; continue
            result.append('\n' if char == '\n' else ' '); pos += 1; continue
        if not quoted and pair == '(*': depth = 1; result.extend('  '); pos += 2; continue
        if char == '"':
            if quoted and pair == '""': result.extend(pair); pos += 2; continue
            quoted = not quoted
        result.append(char); pos += 1
    need(depth == 0 and not quoted, 'unfinished comment/string')
    return ''.join(result)


def imports(text):
    clean = strip_comments(text)
    out = set()
    pattern = re.compile(r'(?m)^\s*(?:From\s+([A-Za-z0-9_.]+)\s+)?Require\s+(?:(?:Import|Export)\s+)?(.*?)\.(?=\s|$)', re.S)
    for match in pattern.finditer(clean):
        prefix, names = match.groups()
        for name in names.split():
            need(re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*', name), 'unrecognized import token')
            full = (prefix + '.' if prefix else '') + name
            if full.startswith('ConLeche.'):
                local = full.removeprefix('ConLeche.')
                need('.' not in local, 'unexpected nested local module')
                out.add(local)
    return sorted(out)


def definition(text, name):
    clean = strip_comments(text)
    match = re.search(r'(?m)^Definition\s+' + re.escape(name) + r'\b[^\n]*?:=\s*(.*?)\.(?=\s|$)', clean, re.S)
    need(match is not None, 'missing definition ' + name)
    return match.group(1)


def ast(text):
    # Consume every non-whitespace character; do not silently discard tokens.
    token = re.compile(r'"(?:""|[^"])*"|[A-Za-z_][A-Za-z_0-9\']*(?:\.[A-Za-z_][A-Za-z_0-9\']*)*|[0-9]+|%(?:nat|Z)\b|[()\[\];]')
    tokens = []; cursor = 0
    while cursor < len(text):
        if text[cursor].isspace(): cursor += 1; continue
        match = token.match(text, cursor)
        need(match is not None, 'unsupported literal syntax at ' + text[cursor:cursor+40])
        value = match.group(); cursor = match.end()
        if value.startswith('%'): continue
        if '.' in value and not value.startswith('"'):
            namespace, value = value.rsplit('.', 1)
            need(namespace in ('AguaL', 'X64CompilerBin'), 'unknown qualified literal symbol')
        tokens.append(value)
    position = 0
    def sequence(stops):
        nonlocal position
        parts = []
        while position < len(tokens) and tokens[position] not in stops:
            value = tokens[position]; position += 1
            if value == '(':
                term = sequence({')'}); need(position < len(tokens) and tokens[position] == ')', 'missing close paren'); position += 1; parts.append(term)
            elif value == '[':
                items = []
                while position < len(tokens) and tokens[position] != ']':
                    items.append(sequence({';', ']'}))
                    if tokens[position] == ';': position += 1
                need(position < len(tokens) and tokens[position] == ']', 'missing close list'); position += 1
                parts.append(tuple(['__list__', *items]))
            else:
                need(value not in (')', ']', ';'), 'unexpected literal delimiter'); parts.append(value)
        need(parts, 'empty literal application')
        return parts[0] if len(parts) == 1 else tuple(parts)
    result = sequence(set()); need(position == len(tokens), 'unconsumed literal input'); return result


def descendants(tree):
    yield tree
    if isinstance(tree, tuple):
        for child in tree: yield from descendants(child)


def flattened_statements(tree):
    return flattened_statements(tree[1]) + flattened_statements(tree[2]) if isinstance(tree, tuple) and tree[0] == 'Seq' else [tree]


def audit():
    prep = record(BASE / 'name-promotion-reader-f5-source-preparation-v1.json', 'e499c2cc7e2337cac4561af600ac5a1001743bb0a26f4766a824dbe111cf3b09')
    manifest = record(BASE / 'evidence/name-promotion-reader-f5-source-v1/manifest.json', '8b8d799e8d42b69282445af4ea49dae2c1b2f5c48bce87c2784cd0dfb7721de8')
    for path, digest in manifest['files'].items(): read(ROOT / path, digest)
    auth = record(prep['root_authorization']['path'], prep['root_authorization']['sha256'])
    need(len(auth['checked_files']) == 1017, 'wrong inherited root coverage')
    for path, digest in auth['checked_files'].items(): read(path, digest)
    before = record(BASE / 'evidence/name-promotion-reader-f5-source-v1/bound-controls-before.json')
    after = record(BASE / 'evidence/name-promotion-reader-f5-source-v1/bound-controls-after.json')
    need(before == after and len(before) == 1025, 'author bound controls differ')
    for path, digest in before.items(): read(path, digest)
    plan = record(prep['plan']['path'], prep['plan']['sha256'])
    pins = record(prep['source_pins']['path'], prep['source_pins']['sha256'])
    old = record(BASE / 'name-promotion-memo-f4-linux-dependencies-v1.json', '8afbaf4a54929c7f9b24d43b98fbbdc2a5b481586347f7ce417c7d43cbbac7d5')
    repaired = record(BASE / 'name-promotion-memo-f4-linux-dependencies-v2.json', '0c47f87c28455b988cfeeec01dc2b312976509fc8b25d7c93991b9a7750c6d1e')
    repaired_pins = record(BASE / 'name-promotion-memo-f4-linux-source-pins-v2.json', 'ec0542dfa0aed3ce579c991fbd0afc6763818daf6aa61129c58099766b2f3246')
    delta = record(prep['historical_current_delta']['path'], prep['historical_current_delta']['sha256'])
    historic_source = read(delta['historical']['path'], delta['historical']['sha256'])
    current_source = read(delta['current']['path'], delta['current']['sha256'])
    replacement = delta['only_source_text_replacement']
    need(historic_source.count(replacement['before'].encode()) == 1, 'old header not unique')
    need(historic_source.replace(replacement['before'].encode(), replacement['after'].encode()) == current_source, 'more than authorized source annotation')
    need(old['order'] == repaired['order'] and old['targets'] == repaired['targets'], '855 order/targets changed')
    need(len(old['modules']) == len(repaired['modules']) == 855, 'wrong855 rows')
    changed = [name for name in old['modules'] if old['modules'][name] != repaired['modules'][name]]
    need(changed == ['AguaLArenaNameLiveSliceFrame'], 'unauthorized855 row changes')
    row0, row1 = old['modules'][changed[0]], repaired['modules'][changed[0]]
    need({k:v for k,v in row0.items() if k != 'sha256'} == {k:v for k,v in row1.items() if k != 'sha256'}, 'non-hash row change')
    need(row0['sha256'] == delta['historical']['sha256'] and row1['sha256'] == delta['current']['sha256'], 'repair hash linkage')
    need(repaired_pins == {name: row['sha256'] for name, row in repaired['modules'].items()}, 'repaired pins differ')
    need(plan['module_count'] == len(plan['modules']) == len(plan['order']) == 861, 'wrong861 rows')
    need(len(set(plan['order'])) == 861 and set(plan['order']) == set(plan['modules']), 'wrong complete order')
    need(plan['order'][:855] == repaired['order'] and plan['targets'][:len(repaired['targets'])] == repaired['targets'], '855 prefix not preserved')
    need(all(plan['modules'][name] == row for name, row in repaired['modules'].items()), '855 row changed in861')
    additions = set(plan['modules']) - set(repaired['modules'])
    need(additions == set(prep['added_existing_prerequisites'] + prep['added_new_modules_in_order']) and len(additions) == 6, 'unexpected861 additions')
    positions = {name: i for i, name in enumerate(plan['order'])}; edge_count = 0
    for name, row in plan['modules'].items():
        data = read(row['path'], row['sha256']); source_imports = imports(data.decode())
        need(source_imports == row['imports'], 'imports differ: ' + name)
        need(all(d in positions and positions[d] < positions[name] for d in source_imports), 'not topological: ' + name)
        edge_count += len(source_imports)
    need(edge_count == 8464 and pins == {n:r['sha256'] for n,r in plan['modules'].items()}, 'edge count or source pins differ')
    closure = set()
    def visit(name):
        if name in closure: return
        need(name in plan['modules'], 'missing target/prerequisite'); closure.add(name)
        for child in plan['modules'][name]['imports']: visit(child)
    for target in plan['targets']: visit(target)
    need(closure == set(plan['modules']), 'not exact full target closure')
    frozen_statements = record(prep['source_statements_frozen']['path'], prep['source_statements_frozen']['sha256'])
    scripts = lines = 0; declarations = {}
    for name, row in prep['sources'].items():
        text = read(row['path'], row['sha256']).decode(); clean = strip_comments(text)
        need(not re.search(r'\b(?:Admitted|admit|Abort|Axiom|Axioms|Parameter|Parameters|native_cast_no_check|vm_cast_no_check|exact_no_check|functional_extensionality)\b', clean), 'forbidden proof escape in newsource')
        found = {}
        for match in re.finditer(r'(?m)^((?:Theorem|Lemma)\s+(\w+)\b[\s\S]*?)(?=\nProof\.)', text):
            statement = match.group(1).strip(); found[match.group(2)] = {'text': statement, 'sha256': hashlib.sha256(statement.encode()).hexdigest()}
        printed = re.findall(r'(?m)^Print Assumptions ([A-Za-z0-9_.]+)\.', clean)
        count = len(re.findall(r'\bProof\.', clean))
        need(count == len(found) == len(re.findall(r'\bQed\.', clean)), 'new proof coverage differs')
        need(sorted(printed) == sorted(name + '.' + decl for decl in found), 'new Print Assumptions coverage differs')
        need(found == row['statements'] == frozen_statements[name]['statements'], 'frozen declaration differs')
        need(row == frozen_statements[name] and imports(text) == row['direct_imports'], 'frozen source description differs')
        need(len(text.splitlines()) == row['line_count'] and count == row['proof_qed_pairs'], 'newsource count differs')
        scripts += count; lines += len(text.splitlines()); declarations[name] = found
    need(scripts == 22 and lines == 376 and len(declarations) == 3, 'F5 counts differ')
    expr = read(ROOT / 'rocq/AguaLArenaNamePromotionReaderExpr.v').decode()
    handles = read(ROOT / 'rocq/AguaLArenaLevelColumnCode.v').decode()
    readback = read(ROOT / 'rocq/AguaLArenaNamePromotionReadback.v').decode()
    need(re.sub(r'\s+', '', definition(readback, 'nameArmConstructor')) == 'matchnodewith|NodeAnon=>CAnon|NodeStr__=>CStr|NodeNum__=>CNumend', 'name constructor mapping changed')
    schemas = read(ROOT / 'rocq/AguaLArenaSchemas.v').decode()
    layout = {}
    for name in ('CAnon', 'CStr', 'CNum'):
        match = re.search(r'\|\s*' + name + r'\s*=>\s*Schema\s+(\d+)\s+(\d+)\s+\(W\s+(\d+)\)\s+\(W\s+(\d+)\)\s+\(HW\s+(\d+)\)\s+false', schemas)
        need(match is not None, 'missing concrete schema'); layout[name] = list(map(int, match.groups()))
    need(layout == {'CAnon':[33,34,1,34,0], 'CStr':[35,36,4,36,1], 'CNum':[37,38,2,38,2]}, 'name layouts changed')
    macros = {name: (['u'], ast(definition(handles, name))) for name in ('handleTagExpr','handleTierExpr','handleIndexExpr')}
    names = ['pnArmTagRead','pnArmTierRead','pnArmIndexRead','pnArmWidthGuard','pnArmClosedGuard','pnArmStringParent','pnArmStringOffset','pnArmStringLength','pnArmNumberParent','pnArmNumberValue','pnArmCountRead','pnArmCountGuard']
    for name in names: macros[name] = (['node'] if name in ('pnArmCountRead','pnArmCountGuard') else [], ast(definition(expr, name)))
    def replace(tree, env):
        if isinstance(tree, str): return env.get(tree, tree)
        return tuple(replace(item, env) for item in tree)
    def expand(tree):
        if isinstance(tree, str):
            if tree in macros:
                parameters, body = macros[tree]; need(not parameters, 'unapplied macro'); return expand(body)
            return tree
        head, *args = tree
        if isinstance(head, str) and head in macros:
            parameters, body = macros[head]; need(len(parameters) == len(args), 'macro arity'); return expand(replace(body, dict(zip(parameters,args))))
        args = [expand(arg) for arg in args]
        if head == 'nameArmConstructor':
            node = args[0]; return {'NodeAnon':'CAnon','NodeStr':'CStr','NodeNum':'CNum'}[node if isinstance(node,str) else node[0]]
        if head == 'constructorSchema': return ('schema', args[0])
        if head == 'countAddress': return ('W', str(layout[args[0][1]][3]))
        return tuple([head, *args])
    source_path = Path('/workspace/.proof-native/linux-generated/AguaCheckerSourcePart040.v')
    source = read(source_path, plan['modules']['AguaCheckerSourcePart040']['sha256']).decode()
    literal = ast(definition(source, 'AguaCheckerSourceFn1307'))
    need(literal[:3] == ('FunDecl','2','9'), 'wrong literal argument/local arity')
    terms = {name:expand(name) for name in names[:10]}
    for name in ('pnArmCountRead','pnArmCountGuard'):
        for label, node in [('anon','NodeAnon'),('string',('NodeStr','parent','payload')),('number',('NodeNum','parent','number'))]: terms[name+':'+label] = expand((name,node))
    matches = {name: sum(child == term for child in descendants(literal)) for name,term in terms.items()}
    need(len(matches) == 16 and all(matches.values()), 'missing literal source subtree')
    statements = flattened_statements(literal[3]); need(len(statements) == 9, 'unexpected Fn1307 entry shape')
    for index, name in enumerate(('pnArmTagRead','pnArmTierRead','pnArmIndexRead')):
        need(statements[index] == ('Assign',str(index+2),terms[name]), 'reader local assignment differs')
    need(statements[3][0] == statements[4][0] == 'Ite' and statements[3][1] == terms['pnArmWidthGuard'] and statements[4][1] == terms['pnArmClosedGuard'], 'entry guard context differs')
    for index, label in enumerate(('anon','string','number')):
        branch = statements[5+index]
        need(branch[0] == 'Ite' and branch[1] == ('Compare','Eq',('Var','2'),('Const',('W',str(index)))) and branch[3] == 'Skip', 'tag branch differs')
        body = flattened_statements(branch[2]); need(body[0][0] == 'Ite' and body[0][1] == terms['pnArmCountGuard:'+label], 'count guard context differs')
        for offset, name in enumerate({'anon':[], 'string':['pnArmStringParent','pnArmStringOffset','pnArmStringLength'], 'number':['pnArmNumberParent','pnArmNumberValue']}[label]):
            need(body[1+offset] == ('Assign',str(5+offset),terms[name]), 'record reader assignment differs')
    save('literal-context-audit.json', {'schema':'name_promotion_reader_f5_independent_literal_context_audit_v1','source_sha256':checked[str(source_path)],'subtree_matches':matches,'expanded_terms':terms,'entry_and_branch_locations_checked':True,'scope':'Pure restricted source syntax, not Rocq elaboration or complete execution decomposition.','proof_tools_executed':False,'proof_acceptance':False,'full_port_complete':False})
    save('checked-inputs-before.json', checked)
    after = {}
    for path, expected in checked.items():
        digest = hashlib.sha256(Path(path).read_bytes()).hexdigest(); need(digest == expected, 'input changed before publication: ' + path); after[path] = digest
    save('checked-inputs-after.json', after)
    result = {'schema':'name_promotion_reader_f5_independent_source_audit_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_integrity_passed':True,'checked_inputs':len(checked),'inherited_root_inputs':1017,'source_modules':861,'local_import_edges':8464,'new_sources':3,'new_source_lines':376,'new_proof_scripts':22,'print_assumptions_declarations':22,'new_source_statement_hashes_checked':True,'one_approved_annotation_only':True,'repaired855_rows_and_prefix_preserved':True,'full_target_closure_checked':True,'literal_subtrees':16,'literal_assignment_and_guard_contexts_checked':True,'before_after_equal':True,'proof_tools_executed':False,'actual_compile_kernel_or_assumption_evaluation':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    save('audit.json', result); return result


if __name__ == '__main__':
    OUT.mkdir()
    try:
        print(json.dumps(audit(), sort_keys=True))
    except BaseException:
        save('audit-failure.json', {'exception':traceback.format_exc(),'checked_inputs':checked,'candidate_or_proof_failure_claimed':False,'proof_tools_executed':False,'proof_acceptance':False,'full_port_complete':False})
        raise
