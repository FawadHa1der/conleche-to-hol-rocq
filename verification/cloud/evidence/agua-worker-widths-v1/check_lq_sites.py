#!/usr/bin/env python3
"""Independent static cross-check of the level reply and site classifiers.

Pass the directory containing the generated AguaCheckerSourcePartNNN.v files.
Checks only the exact generated term shapes. Does not invoke the proof checker.
"""
from collections import Counter
from pathlib import Path
import re
import sys


def parse(src):
    tokens = iter(re.findall(r'[\[\]()]|"[^"]*"|[^()\[\] ;\n]+', src))

    def term(token):
        if token not in ('[', '('):
            return token.strip('"')
        out = []
        for item in tokens:
            if item in (']', ')'):
                assert (token, item) in (('[', ']'), ('(', ')'))
                return out
            out.append(term(item))
        raise ValueError('unterminated generated term')

    head, _, _, body = [term(t) for t in tokens]
    assert head == 'FunDecl'
    return body


def program(root):
    files = sorted(root.glob('AguaCheckerSourcePart[0-9][0-9][0-9].v'))
    assert files
    text = '\n'.join(path.read_text() for path in files)
    bodies = dict(re.findall(
        r'Definition (AguaCheckerSourceFn\d+) : AguaL.fundecl := (.*?\n.*?)\.\n', text))
    pairs = re.findall(r'\("([^"]+)",(AguaCheckerSourceFn\d+)\)', text)
    functions = {}
    for name, key in pairs:
        assert name not in functions
        src = bodies[key].replace('AguaL.', '').replace('X64CompilerBin.', '')
        functions[name] = src.replace('%Z', '').replace('%nat', '')
    assert len(functions) == len(bodies)
    return functions


FAMILY = {'lvl_eq', 'lv_equiv', 'lv_leq', 'lv_rest', 'lv_imax', 'lv_imax_l',
          'lv_imax_r', 'lv_cases', 'lv_cases_at'}


def mark(c):
    if c[0] == 'Call' and len(c[1]) == 1 and c[2] in FAMILY:
        return c[1][0]
    return None


def accepts(c, count, slot=None):
    if c == 'Skip' or c[0] in ('Call', 'St64'):
        return
    if c[0] == 'Seq':
        accepts(c[1], count, slot)
        accepts(c[2], count, mark(c[1]))
    elif c[0] == 'Ite':
        accepts(c[2], count, slot)
        accepts(c[3], count, slot)
    elif c[0] == 'Return':
        count[c[1][0][0]] += 1
        constants = [[['Const', ['W', v]]] for v in ['0', '1', '2']]
        assert c[1] in constants + [[['Var', slot]]], (slot, c[1])
    else:
        raise ValueError(c)


def closure(functions, root):
    seen = set()
    pending = [root]
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        pending.extend(re.findall(r'Call [^"]+"([^"]+)"', functions[name]))
    return seen


def sites(c):
    if c[0] in ('Seq', 'Ite'):
        yield from sites(c[-2])
        yield from sites(c[-1])
    elif c[0] == 'While':
        yield from sites(c[-1])
    elif c[0] == 'Call' and c[2] == 'lvl_eq_c':
        yield c[3]


def row(i):
    return ['Ld64', '136', ['Binary', 'BAdd', ['Var', i], ['Const', ['W', '8']]]]


def main(root):
    functions = program(root)
    count = Counter()
    for name in sorted(FAMILY):
        accepts(parse(functions[name]), count)
    assert count == Counter(Var=22, Const=12)
    print(len(FAMILY), 'comparison functions, returns', dict(count))
    used = closure(functions, 'infer')
    assert used == closure(functions, 'whnf') == closure(functions, 'defeq')
    print(len(used), 'functions reachable from each of infer, whnf, defeq')
    result = {}
    for name in sorted(used):
        if '"lvl_eq_c"' in functions[name]:
            args, = sites(parse(functions[name]))
            result[name] = args
    expected = {
        'fire_ok': [row('0'), ['Var', '3']],
        'infer_proj_at': [row('7'), ['Var', '13']],
        'proof_irrel_half': [['Var', '9'], ['Var', '10']],
        'quick_sort': [['Var', '3'], ['Var', '4']],
    }
    assert result == expected, result
    for name, args in result.items():
        print(name, args)


if __name__ == '__main__':
    main(Path(sys.argv[1]))
