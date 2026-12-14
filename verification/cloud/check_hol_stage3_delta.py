#!/usr/bin/env python3
"""Check the registration bodies in an authenticated stage 3 replay."""
import argparse
import json
from pathlib import Path
import re
import sys

from check_hol_stage2_delta import check_declaration
from replay_hol_stage3 import (CLOUD, PLAN, PINS, audit_delta, audit_run, checked_bytes,
                               extension, require, s2, sha, state_from_log)

PREDECESSOR = CLOUD / 'evidence/hol-linux-stage2-single-v5/component-review.json'
REVIEW_SHA = 'ffb6bcd374e1281411ead32de05a5ce4206ffc6834475faf6397ab7174c7a1be'


def source_bindings(build, plan):
    for table in ('expected_exact_exports', 'expected_exact_declaration_bindings'):
        for row in plan[table]:
            unit, local = row['unit'], row['local_name']
            source = (build / (unit.lower() + '.ml')).read_text()
            pattern = r'^let\s+' + re.escape(local) + r'\s*=\s*([^\x60]+)\x60([^\x60]*)\x60'
            matches = list(re.finditer(pattern, source, re.M))
            require(row['name'] == unit + '.' + local and len(matches) == 1
                    and matches[0][2] == row['quotation'], 'original binding mismatch ' + local)
            form = matches[0][1].strip()
            if table == 'expected_exact_exports':
                require(re.fullmatch(r'prove\s*\(', form), 'unexpected proof form ' + local)
            else:
                require(form.split()[0] == row['kind'], 'changed declaration kind ' + local)


def check(build):
    plan = json.loads(checked_bytes(PLAN, PINS[PLAN]))
    result = json.loads((build / 'stage3-result.json').read_text())
    require(result['status'] == 'stage3_mathematical_replay_passed_pending_review'
            and len(result['commands']) == 40, 'incomplete stage 3 replay')
    audit = json.loads(checked_bytes(build / 'stage3-audit.json', result['audit_sha256']))
    cache = {}
    receipts = [s2.hol_evidence.verify_command(row, s2.RUNNER_SHA, cache)
                for row in result['commands']]
    s2.hol_evidence.verify_input_chain(receipts, result['inputs'])
    source_bindings(build, plan)
    log = Path(result['commands'][-1]['attempt']) / 'command.log'
    review = json.loads(checked_bytes(PREDECESSOR, REVIEW_SHA))
    prefix = tuple(review['command_log_prefix'])
    hashes = review['review_hashes']
    prior_result, = [Path(k) for k in hashes if k.endswith('/stage2-result.json')]
    prior = json.loads(checked_bytes(prior_result, hashes[str(prior_result)]))
    prior_log = Path(prior['commands'][-1]['attempt']) / 'command.log'
    require(sha(prior_log) == hashes[str(prior_log)] and
            result['stage2_result_sha256'] == hashes[str(prior_result)], 'wrong stage 2 replay')
    linked, loaded = prior['baseline_units'], prior['loaded_units']
    units, sources, _ = extension(plan, {}, set(linked + loaded))
    for unit, source in sources.items():
        require((build / (unit.lower() + '.ml')).read_bytes() == source, 'changed unit ' + unit)
    require(linked == result['baseline_units'] and loaded + units == result['loaded_units']
            and audit_run(log, prior_log, linked, loaded, units, prefix, plan) == audit,
            'recorded audit does not reproduce from the raw log')
    with log.open('rb') as stream:
        require(s2.prefix_digest(stream) == prefix, 'changed command prefix')
        text = stream.read().decode()
    before = state_from_log(text, 'POSTAUDIT')
    after = state_from_log(text, 'TERMINAL')
    state, definitions, constants = audit_delta(before, after, plan)
    require(audit['new_constants'] == constants and
            [row['hex'] for row in definitions] == [row['hex'] for row in audit['new_definitions']],
            'delta differs from the recorded audit')
    rhs = {}
    for term in definitions:
        equation = term['alpha']
        _, name, ty = equation[1][2]
        require(ty == state['constants'][name] and name not in rhs,
                'duplicate or specialized primitive definition ' + name)
        rhs[name] = equation[2]
    require(len(rhs) == len(constants) == 19 and len(audit['exports']) == 129,
            'wrong declaration or export count')
    kinds = {}
    for row, witness in zip(plan['expected_exact_declaration_bindings'],
                            audit['declarations'], strict=True):
        name = re.search(r'\bsource_\w+', row['quotation'])[0]
        require(row['name'] == witness['name'] and row['quotation_sha256'] == witness['quotation_sha256'],
                'wrong declaration witness ' + name)
        check_declaration(name, row['kind'], witness['actual']['hex'], rhs[name], state)
        kinds[name] = row['kind']
    require(set(kinds) == set(rhs), 'unclaimed primitive definition')
    return {'scope': 'Stage 3 declaration bodies, following the full Linux replay audit',
            'result_sha256': sha(build / 'stage3-result.json'), 'runtime_log_sha256': sha(log),
            'predecessor_review_sha256': REVIEW_SHA, 'audit_reproduced': True,
            'declaration_bodies': kinds, 'source_exports': len(audit['exports']),
            'full_port_complete': False}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    sys.setrecursionlimit(10000)
    print(json.dumps(check(parser.parse_args().build.resolve()), indent=2))
