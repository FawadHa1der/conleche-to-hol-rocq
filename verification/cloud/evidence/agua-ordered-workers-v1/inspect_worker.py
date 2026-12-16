"""Check the generated worker's argument order and both guard paths."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'agua-worker-widths-v1'))
from check_lq_sites import parse, program

if not __debug__:
    raise RuntimeError('Enable assertions')
functions = program(Path('/workspace/.proof-native/linux-generated'))
assert len(functions) == 1819


def calls(stmt):
    if stmt[0] == 'Call':
        return [stmt[1:]]
    if stmt[0] == 'Seq':
        return calls(stmt[1]) + calls(stmt[2])
    if stmt[0] == 'Ite':
        return calls(stmt[2]) + calls(stmt[3])
    assert stmt == 'Skip' or stmt[0] in ('Assign', 'Return', 'Stop'), stmt
    return []


def var(n):
    return ['Var', str(n)]


def word(n):
    return ['Const', ['W', str(n)]]


def add(i, n):
    return ['Binary', 'BAdd', var(i), word(n)]


def check(name, expected):
    actual = calls(parse(functions[name]))
    assert actual == [[[str(slot)],callee,args] for slot,callee,args in expected], name
    print(name, [row[1] for row in actual])


check('check_pending', [
    (4, 'scratch_enter', []), (4, 'check_value_group', [var(3),var(2)]), (4, 'scratch_drop', [])])
worker = parse(functions['check_value_group'])
assert worker[2][1] == ['Assign','3',['Ld64','136',add(1,4)]]
assert worker[2][2][1] == ['Assign','4',['Ld64','136',add(1,5)]]
guard = worker[2][2][2][2][2][1]
assert guard[:2] == ['Ite',['Compare','Eq',['Ld64','136',var(1)],word(1)]]
assert guard[3] == 'Skip'
assert [x[1] for x in calls(guard[2])] == ['pin_word','lvl_eq_c','install_value_guards']
check('check_value_group', [
    (2, 'iw_reset', []),
    (5, 'infer_type_core', [var(0),word(0),var(3)]),
    (6, 'ensure_sort_core', [var(0),word(0),var(5)]),
    (7, 'pin_word', [word(53)]),
    (8, 'lvl_eq_c', [var(6),var(7)]),
    (2, 'install_value_guards', [var(0),add(1,1),var(4)]),
    (9, 'infer_type_core', [var(0),word(0),var(4)]),
    (10, 'is_def_eq_core', [var(0),word(0),var(9),var(3)])])
for wrapper, op, n in [('infer_type_core','infer',3),('ensure_sort_core','ensure_sort',3),
                       ('is_def_eq_core','defeq',4)]:
    check(wrapper, [(n, op, [word(0)] + [var(i) for i in range(n)])])
check('ensure_sort', [(4, 'whnf', [var(i) for i in range(4)])])
print('Static call inspection only. No proof execution.')
