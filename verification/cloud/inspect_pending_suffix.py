"""Check where the installation suffix can write EREC in the pinned source."""
import json

from inspect_install_data import PLAN, ROOT, check, check_list, graph


def reachable(root, calls):
    todo, seen = [root], set()
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(calls[name] - seen)
    return seen


def inspect(source, writes, calls):
    roots = ('par_compact', 'install_decl_step', 'and_pin_ok', 'check_decl', 'check_value_group')
    work = {name: reachable(name, calls) for name in roots}
    compact = ['par_compact'] + [f'fz_{i}' for i in range(61)]
    check_list(source, r'Definition compact name := existsb \(String.eqb name\)\s*\[([^\]]+)\]', compact)
    check(work['par_compact'] == set(compact), 'compaction calls')
    targets = set().union(*(writes[n] for n in compact))
    check(targets == {240}, 'unexpected compaction write')
    for array in (1, 136):
        check(f'arrayProgramSafeb {array} compact AguaCheckerSourceProgram = true' in source,
              'missing safety check')
    writers = {name: sorted(n for n in visited if 136 in writes[n]) for name, visited in work.items()}
    check(not writers['check_value_group'], 'unexpected phase B write')
    check(work['and_pin_ok'] | work['check_decl'] <= work['install_decl_step'], 'missing branch')
    return {'functions': len(calls), 'calls_including_root': {k: len(v) for k, v in work.items()},
            'compaction_arrays': sorted(targets), 'erec_writers': writers,
            'proof_job_run': False, 'proof_acceptance': False, 'full_port_complete': False}


def inputs():
    source = (ROOT / 'rocq/AguaLPendingCompact.v').read_text()
    return source, *graph(json.loads(PLAN.read_bytes())['modules'])


if __name__ == '__main__':
    print(json.dumps(inspect(*inputs()), indent=2, sort_keys=True))
