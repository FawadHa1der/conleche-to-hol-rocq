#!/usr/bin/env python3
"""Pure source AST-subtree audit. Not Rocq parsing, elaboration or proof checking."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[3]
GENERATED = Path('/workspace/.proof-native/linux-generated')


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def definition(path, name):
    text = Path(path).read_text()
    match = re.search(r'(?m)^Definition\s+' + re.escape(name) + r'\b[^\n]*?:=\s*(.*?)(?:\.\s*(?=\n|$))', text, re.S)
    assert match, (path, name)
    return match.group(1), text[:match.start()].count('\n') + 1


def parse(text):
    text = re.sub(r'%(?:Z|nat)\b', '', text)
    tokens = re.findall(r'"(?:""|[^"])*"|[A-Za-z_][\w.\']*|[0-9]+|[()\[\];]', text)
    pos = 0

    def seq(end=None):
        nonlocal pos
        out = []
        while pos < len(tokens) and tokens[pos] != end:
            token = tokens[pos]
            pos += 1
            if token == '(':
                out.append(seq(')'))
                assert tokens[pos] == ')'
                pos += 1
            elif token == '[':
                items = []
                while tokens[pos] != ']':
                    items.append(seq(';or]'))
                    if tokens[pos] == ';':
                        pos += 1
                pos += 1
                out.append(['__list__', *items])
            elif token in (']', ';') and end == ';or]':
                pos -= 1
                break
            else:
                assert token not in (')', ']', ';'), token
                out.append(token.split('.')[-1])
        assert out
        return out[0] if len(out) == 1 else out
    tree = seq()
    assert pos == len(tokens), tokens[pos:]
    return tree


def subst(tree, env):
    if isinstance(tree, str):
        return env.get(tree, tree)
    return [subst(item, env) for item in tree]


def walk(tree):
    yield tree
    if isinstance(tree, list):
        for child in tree:
            yield from walk(child)


def audit():
    expr = ROOT / 'rocq/AguaLArenaNamePromotionReaderExpr.v'
    handles = ROOT / 'rocq/AguaLArenaLevelColumnCode.v'
    original = GENERATED / 'AguaCheckerSourcePart040.v'
    source, line = definition(original, 'AguaCheckerSourceFn1307')
    literal = parse(source)
    defs = {}
    for name in ('handleTagExpr', 'handleTierExpr', 'handleIndexExpr'):
        defs[name] = (['u'], parse(definition(handles, name)[0]))
    names = ['pnArmTagRead', 'pnArmTierRead', 'pnArmIndexRead', 'pnArmWidthGuard', 'pnArmClosedGuard',
             'pnArmCountRead', 'pnArmCountGuard', 'pnArmStringParent', 'pnArmStringOffset',
             'pnArmStringLength', 'pnArmNumberParent', 'pnArmNumberValue']
    for name in names:
        defs[name] = (['node'] if name in ('pnArmCountRead', 'pnArmCountGuard') else [],
                      parse(definition(expr, name)[0]))

    def expand(tree):
        if isinstance(tree, str):
            if tree in defs:
                args, body = defs[tree]
                assert not args, tree
                return expand(body)
            return tree
        head, *args = tree
        if isinstance(head, str) and head in defs:
            params, body = defs[head]
            assert len(params) == len(args), head
            return expand(subst(body, dict(zip(params, args))))
        args = [expand(arg) for arg in args]
        if head == 'nameArmConstructor':
            node = args[0]
            return {'NodeAnon': 'CAnon', 'NodeStr': 'CStr', 'NodeNum': 'CNum'}[node if isinstance(node, str) else node[0]]
        if head == 'constructorSchema':
            return 'schema_' + args[0]
        if head == 'countAddress':
            return ['W', {'schema_CAnon': '34', 'schema_CStr': '36', 'schema_CNum': '38'}[args[0]]]
        return [head, *args]

    cases = [(name, name) for name in names if name not in ('pnArmCountRead', 'pnArmCountGuard')]
    for name in ('pnArmCountRead', 'pnArmCountGuard'):
        cases += [(name + ':' + label, [name, node]) for label, node in
                  [('anon', 'NodeAnon'), ('string', ['NodeStr', 'parent', 'payload']), ('number', ['NodeNum', 'parent', 'number'])]]
    checks = []
    for label, term in cases:
        expanded = expand(term)
        matches = sum(node == expanded for node in walk(literal))
        assert matches > 0, (label, expanded)
        checks.append({'reader': label, 'expanded_source_ast': expanded, 'literal_subtree_matches': matches})
    return {'schema': 'name_promotion_reader_f5_literal_source_audit_v1',
            'reader_source': {'path': str(expr), 'sha256': sha(expr)},
            'handle_expression_source': {'path': str(handles), 'sha256': sha(handles)},
            'literal_source': {'path': str(original), 'sha256': sha(original), 'declaration': 'AguaCheckerSourceFn1307', 'line': line},
            'checks': checks, 'exact_subtree_checks': len(checks),
            'scope': 'Local0 fuel, local1 input, local2 tag, local3 tier, local4 index, local5 parent, local6 offset/number, local7 length. Pure syntactic subtree matching only.',
            'count_reduction': 'Explicit constructor/schema/countAddress cases CAnon34, CStr36, CNum38; source theorem pn_arm_literal_count_reads separately freezes these equations.',
            'not_claimed': ['Rocq parsing/elaboration', 'proof acceptance', 'full Fn1307 statement/call decomposition', 'recursive execution', 'load totality'],
            'proof_tools_executed': False, 'full_port_complete': False}


if __name__ == '__main__':
    print(json.dumps(audit(), indent=2, sort_keys=True))
