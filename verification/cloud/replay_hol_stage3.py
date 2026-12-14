#!/usr/bin/env python3
"""Check the stage 3 source selection, or extend an actual Linux stage 2 replay.

Without --execute this checks sources and command construction only. Execution
requires the digest of the reviewed stage 2 result and its complete build.
The stage 2 program is replayed in the same process before any stage 3 load.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys
import time
import traceback

import hol_evidence
import hol_stage2_linux_audit_v1 as terms
from hol_stage2_linux_runtime_contract_v1 import state_from_log
from linux_job import GIB, exclusive_json, run, sha
import replay_hol_stage2 as s2
from replay_hol_stage2 import CLOUD, ROOT, checked_bytes, require

PLAN = ROOT / 'verification/logs/hol-native-dynamic-restore-stage3-restoration-plan-v1.json'
TEMPLATE = CLOUD / 'hol_stage3_audit.ml.in'
PINS = {
    PLAN: '8c878e88f9215a5817c930673a861a21d22c02d10fbb64083ef5378f9b6136ae',
    TEMPLATE: '7d22575b97dcd4ece414579e6ed3001c18b68747eedd4414646f5315da4a6631',
    CLOUD / 'replay_hol_stage2.py': '2a62ebe9a9b39a7317f4b541477c65e156adc8b67bc1c59cbaaafd1d271b6b92',
}
PRESTATE = b"""open Hol_fast
let prior_axioms = axioms ()
let prior_definitions = definitions ()
let prior_rewrites = basic_rewrites ()
let prior_types = types ()
let prior_constants = constants ()
"""

# Append to the existing entrypoint so its registry and the exact 35 loads
# remain unchanged. The first stage 3 load follows the complete POSTAUDIT state.
CONTINUE = r'''
let () =
  Printf.printf "STAGE3_BEGIN\n%!";
  let load seen name =
    Printf.printf "STAGE3_LOADING\t%s\n%!" name;
    let path = "./" ^ String.lowercase_ascii name ^ ".cmo" in
    (try Dynlink.loadfile path with Dynlink.Error error ->
       failwith (name ^ ": " ^ Dynlink.error_message error));
    check_state ();
    let units = List.sort String.compare (Dynlink.all_units ()) in
    if units <> List.sort String.compare (name :: seen)
    then failwith ("stage 3 registry mismatch " ^ name);
    Printf.printf "STAGE3_UNITS\t%s\t%s\n%!" name (String.concat "\t" units);
    units in
  ignore (List.fold_left load (Dynlink.all_units ()) [@@LOADS@@]);
  emit_state "TERMINAL"
'''


def render_auditor(plan):
    expected, arrays, declarations = [], [], []
    for entry in plan['expected_exact_exports']:
        expected.append(f'  ("{entry["name"]}", {json.dumps(entry["quotation"])})')
    for row in plan['ordered_sources']:
        for array in row['original_export_arrays']:
            unit = row['unit']
            arrays.append(f'  List.map (fun (n,th) -> "{unit}." ^ n,th) {unit}.{array["array"]}')
    for entry in plan['expected_exact_declaration_bindings']:
        name = entry['name']
        close = {'new_definition': 'true', 'new_recursive_definition': 'false'}[entry['kind']]
        declarations.append(f'  ("{name}", {close}, {json.dumps(entry["quotation"])}, {name})')
    text = checked_bytes(TEMPLATE, PINS[TEMPLATE]).decode()
    for key, table in [('EXPECTED', expected), ('ARRAYS', arrays), ('DECLARATIONS', declarations)]:
        text = text.replace('@@' + key + '@@', ';\n'.join(table))
    return text.encode()


def extension(plan, inputs, linked):
    admission, prestate, auditor, terminal = plan['future_audit_contract']['controls']
    rows = plan['ordered_sources']
    units = [admission, prestate] + [r['unit'] for r in rows] + [auditor, terminal]
    require(len(set(units)) == len(units) == 36 and not set(units) & linked,
            'unexpected stage 3 registrations')
    sources = {admission: b'let () = print_endline "STAGE3_ADMISSION"\n',
               prestate: PRESTATE, auditor: render_auditor(plan),
               terminal: b'let () = print_endline "STAGE3_COMPLETE"\n'}
    opens = {}
    available = linked.copy()
    for row in rows:
        name = row['unit']
        src = row['source']
        path = ROOT / src['path'].split('/port/')[1]
        sources[name] = checked_bytes(path, src['sha256'])
        inputs[str(path)] = src['sha256']
        deps = row['dependencies']
        providers = plan['interface_plan']['source_visibility_candidates'][name]
        opens[name] = providers['candidate_additional_opens']
        required = deps['required_initializers'] + deps['current_source_open_order'] + opens[name]
        missing = {x for x in required if not x.startswith('Stdlib')} - available
        require(not missing, f'missing stage 3 providers for {name}: {missing}')
        available.add(name)
    for key, field, count in [('expected_exact_exports', 'expected_exports', 129),
                              ('expected_exact_declaration_bindings', 'declaration_bindings', 19)]:
        names = [e['name'] for e in plan[key]]
        require([n for row in rows for n in row[field]] == names and len(set(names)) == len(names) == count,
                'stage 3 table differs from ordered sources')
        for entry in plan[key]:
            text = entry['quotation'].encode()
            require(hashlib.sha256(text).hexdigest() == entry['quotation_sha256'] and
                    b'\x60' + text + b'\x60' in sources[entry['unit']], 'stage 3 quotation differs')
    return units, sources, opens


def commands(build, jobs, units, opens):
    # Use the same parser, search path and child environment as stage 2.
    # Its initializers are copied by verified digest and run again below.
    result = [jobs[0]]
    for unit in units:
        template = jobs[3] if unit in opens or unit == units[-2] else jobs[1]
        cmd = template['command'][:-4]
        if unit in opens:
            pos = cmd.index('-pp')
            cmd[pos:pos] = [arg for mod in opens[unit] for arg in ('-open', mod)]
        stem = unit.lower()
        result.append({'label': 'compile_' + unit,
                       'command': cmd + ['-c', stem + '.ml', '-o', stem + '.cmo'],
                       'seconds': template['seconds'],
                       'outputs': [str(build / (stem + ext)) for ext in ('.cmo', '.cmi')]})
    return result + jobs[-3:]


def stage2_origin(path, digest, inputs, state, prefix, contract):
    """Bind the real predecessor commands, their objects and their audited log."""
    result = json.loads(checked_bytes(path, digest))
    require(result['status'] == 'stage2_mathematical_replay_passed_pending_review',
            'stage 2 did not finish successfully')
    cache = {}
    receipts = [hol_evidence.verify_command(row, s2.RUNNER_SHA, cache) for row in result['commands']]
    hol_evidence.verify_input_chain(receipts, result['inputs'])
    require(len(receipts) == 39 and all(result['inputs'].get(str(p)) == h for p, h in s2.PINS.items())
            and result['inputs'].get(str(CLOUD / 'replay_hol_stage2.py')) == PINS[CLOUD / 'replay_hol_stage2.py'],
            'different stage 2 runner or dependency chain')
    inputs[str(path)] = digest
    build = path.parent
    info, log = [Path(row['attempt']) / 'command.log' for row in result['commands'][-2:]]
    linked = s2.linked_units(info.read_text())
    loaded = terms.contract_from_bytes(contract)['exact_load_order']
    require(linked == result['baseline_units'] and loaded == result['loaded_units'],
            'changed stage 2 registry')
    report = build / 'stage2-audit.json'
    inputs[str(report)] = result['audit_sha256']
    require(json.loads(checked_bytes(report, inputs[str(report)])) ==
            s2.audit_replay(log, linked, state, prefix, contract), 'stage 2 audit does not reproduce')
    copied = {}
    for unit, receipt in zip(loaded, receipts[1:36], strict=True):
        cmo = build / (unit.lower() + '.cmo')
        for src in (cmo, cmo.with_suffix('.cmi')):
            inputs[str(src)] = receipt['outputs'][str(src)]
            copied[src.name] = checked_bytes(src, inputs[str(src)])
    inputs[str(log)] = receipts[-1]['evidence_files']['command.log']
    return linked, copied, log


def proof_rows(text):
    # Tactic timings can change. Match every audit observation and load event.
    return [line for line in text.splitlines()
            if line.startswith(('CLOUD_', '[NATIVE ', 'STAGE2_', '[DYNAMIC RESTORE STAGE2 '))]


def audit_delta(old, new, plan):
    before = terms.validate_full_state(old)
    after = terms.validate_full_state(new)
    for kind in ('AXIOM', 'REWRITE'):
        terms._same_terms(before['terms'][kind], after['terms'][kind], f'changed {kind}')
    definitions = after['terms']['DEFINITION']
    delta = len(definitions) - len(before['terms']['DEFINITION'])
    require(delta >= 0 and before['types'] == after['types'], 'lost definitions or changed types')
    terms._same_terms(before['terms']['DEFINITION'], definitions[delta:], 'prior definitions changed')
    require(before['constants'].items() <= after['constants'].items(), 'prior constants changed')
    constants = [row for row in new['CONSTANT'] if bytes.fromhex(row[1]).decode() not in before['constants']]
    names = [bytes.fromhex(row[1]).decode() for row in constants]
    expected = [re.search(r'\bsource_\w+', row['quotation'])[0]
                for row in plan['expected_exact_declaration_bindings']]
    require(sorted(names) == sorted(expected), 'unexpected stage 3 constant names')
    introduced = []
    for row in definitions[:delta]:
        tree = row['alpha']
        require(row['free_variables'] == 0 and tree[0] == tree[1][0] == 'a' and
                tree[1][1][:2] == ('c', '=') and tree[1][2][0] == 'c',
                'new kernel definition is open or malformed')
        introduced.append(tree[1][2][1])
    require(sorted(introduced) == sorted(names), 'definitions do not account for new constants')
    return after, definitions[:delta], constants


def audit_run(log, prior_log, linked, loaded, units, prefix, plan):
    with prior_log.open('rb') as previous, log.open('rb') as actual:
        require(s2.prefix_digest(previous) == s2.prefix_digest(actual) == prefix,
                'changed original Linux HOL prefix')
        prior = previous.read().decode()
        text = actual.read().decode()
    replay, suffix = text.split('STAGE3_BEGIN\n')
    require(proof_rows(prior) == proof_rows(replay), 'changed stage 2 audit transcript')
    require(text.splitlines()[-1].startswith('CLOUD_STAGE2_STATE_END\tTERMINAL\t'),
            'incomplete stage 3 state')
    old = state_from_log(text, 'POSTAUDIT')
    new = state_from_log(text, 'TERMINAL')
    after, definitions, constants = audit_delta(old, new, plan)
    records = [line.split('\t') for line in suffix.splitlines() if line.startswith('STAGE3_')]
    report = {'exports': [], 'declarations': [], 'new_constants': constants,
              'new_definitions': [terms._public_term(t) for t in definitions],
              'full_port_complete': False, 'proof_acceptance': False}

    def take(*fields):
        require(records and records[0] == list(fields), f'wrong stage 3 record: {fields[:2]}')
        records.pop(0)

    for index, unit in enumerate(units):
        take('STAGE3_LOADING', unit)
        if unit == units[0]:
            take('STAGE3_ADMISSION')
        if unit == units[-2]:
            for kind, key, output in [('EXPORT', 'expected_exact_exports', 'exports'),
                                      ('DECLARATION', 'expected_exact_declaration_bindings', 'declarations')]:
                for row in plan[key]:
                    name = row['name']
                    require(records and len(records[0]) == 6 and
                            records[0][:4] == ['STAGE3_' + kind, name, '0', '0'], f'wrong theorem: {name}')
                    expected, actual = [terms._term(value, after['types'], after['constants'], 0)
                                        for value in records.pop(0)[4:]]
                    terms._same(expected, actual, f'wrong conclusion: {name}')
                    report[output].append({'name': name, 'quotation_sha256': row['quotation_sha256'],
                                           'expected': terms._public_term(expected),
                                           'actual': terms._public_term(actual)})
            for i, row in enumerate(definitions):
                take('STAGE3_DEFINITION', str(i), row['hex'])
            for i, (_, name, ty) in enumerate(constants):
                take('STAGE3_CONSTANT', str(i), bytes.fromhex(name).decode(), ty)
            take('STAGE3_DELTA', str(len(definitions)), str(len(constants)))
        if unit == units[-1]:
            take('STAGE3_COMPLETE')
        take('STAGE3_UNITS', unit, *sorted(linked + loaded + units[:index+1]))
    require(not records, 'unconsumed stage 3 events')
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, required=True)
    parser.add_argument('--stage2-result', type=Path)
    parser.add_argument('--stage2-sha256')
    parser.add_argument('--execute', action='store_true')
    args = parser.parse_args()
    sys.setrecursionlimit(10000)
    build = args.build.absolute()
    require(build == build.resolve() and not build.exists(), 'choose a new unaliased build directory')
    if args.execute and not (args.stage2_result and args.stage2_sha256):
        parser.error('execution requires --stage2-result and --stage2-sha256')
    for path, digest in PINS.items():
        require(sha(path) == digest, f'changed input: {path}')
    jobs, bootstrap, inputs, aliases, search, state, prefix, contract = s2.prepare(build)
    inputs.update({str(p): digest for p, digest in PINS.items()})
    inputs[str(Path(__file__).resolve())] = sha(__file__)
    plan = json.loads(checked_bytes(PLAN, PINS[PLAN]))
    loaded = terms.contract_from_bytes(contract)['exact_load_order']
    available = {Path(name).stem.capitalize() for name in jobs[-3]['command'] if name.endswith('.cmo')}
    units, sources, opens = extension(plan, inputs, available | set(loaded))
    sources[s2.BOOTSTRAP] = bootstrap[s2.BOOTSTRAP] + CONTINUE.replace(
        '@@LOADS@@', ';'.join(map(json.dumps, units))).encode()
    jobs = commands(build, jobs, units, opens)
    s2.check_search(search - {build}, aliases, inputs)
    print(f'Validated stage 3 sources and {len(jobs)} planned commands.', flush=True)
    if not args.execute:
        return
    linked, files, prior_log = stage2_origin(args.stage2_result.resolve(strict=True),
                                            args.stage2_sha256, inputs, state, prefix, contract)
    require(not set(units) & set(linked + loaded), 'stage 3 units already present')
    build.mkdir(parents=True)
    result = {'status': 'incomplete', 'full_port_complete': False, 'proof_acceptance': False,
              'stage2_result_sha256': args.stage2_sha256, 'commands': [], 'inputs': inputs,
              'scope': 'Mathematical extension of the single-process Linux HOL stage 2 replay.'}
    try:
        for directory in ('runtime-home', 'runtime-tmp'):
            (build / directory).mkdir()
        files.update({unit.lower() + '.ml': data for unit, data in sources.items()})
        for name, data in files.items():
            with (build / name).open('xb') as out:
                out.write(data)
            inputs[str(build / name)] = hashlib.sha256(data).hexdigest()
        deadline = time.monotonic() + 7200
        for index, row in enumerate(jobs, 1):
            s2.check_search(search, aliases, inputs)
            require(shutil.disk_usage(build).free >= 8 * GIB, 'insufficient disk headroom')
            require(time.monotonic() + row['seconds'] <= deadline, 'generation deadline')
            attempt, receipt = run(row['command'], build, build / 'evidence', list(inputs),
                                   row['outputs'], row['seconds'], GIB, 7 * GIB)
            result['commands'].append(hol_evidence.command_record(row['label'], attempt, receipt))
            print(index, row['label'], receipt['status'], attempt, flush=True)
            require(receipt['status'] == 'command_passed_not_proof_accepted', f'failed: {attempt}')
            require(receipt['inputs'] == inputs, 'changed stage 3 command input')
            inputs.update(receipt['outputs'])
            if row['label'] == 'ocamlobjinfo':
                require(s2.linked_units((attempt / 'command.log').read_text()) == linked,
                        'linked registry differs from stage 2')
        s2.check_search(search, aliases, inputs)
        cache = {}
        receipts = [hol_evidence.verify_command(entry, s2.RUNNER_SHA, cache) for entry in result['commands']]
        hol_evidence.verify_input_chain(receipts, inputs)
        report = audit_run(attempt / 'command.log', prior_log, linked, loaded, units, prefix, plan)
        exclusive_json(build / 'stage3-audit.json', report)
        result.update(status='stage3_mathematical_replay_passed_pending_review', baseline_units=linked,
                      audit_sha256=sha(build / 'stage3-audit.json'), loaded_units=loaded + units)
        print('Stage 3 checked 129 exports and 19 declarations. Review pending.')
    except BaseException:
        result['exception'] = traceback.format_exc()
        raise
    finally:
        exclusive_json(build / 'stage3-result.json', result)


if __name__ == '__main__':
    main()
