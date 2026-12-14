#!/usr/bin/env python3
"""Replay the accepted Linux HOL prefix followed by 31 stage 2 proof sources.

Default is a read-only preflight. With --execute every command runs under the
serial Linux supervisor. The run checks a mathematical extension only. It
does not reproduce the historical persistent servers or their fork protocol.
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
from hol_stage2_fresh_types import check_fresh_types
from hol_stage2_linux_audit_v1 import audit_log, contract_from_bytes, require
from hol_stage2_linux_runtime_contract_v1 import state_from_log
from hol_stage2_linux_source_v1 import BOOTSTRAP, CONTROLS, recipe
from linux_job import GIB, exclusive_json, run, sha

CLOUD = Path(__file__).resolve().parent
ROOT = CLOUD.parent.parent
ORIGIN = Path('/workspace/.proof-native/hol-linux-remaining100-v3')
PLAN = CLOUD / 'evidence/hol-dynamic-stage2-linux-supervisor-source-v1/source-plan-v1.json'
CONTRACT = CLOUD / 'evidence/hol-dynamic-stage2-linux-source-design-v1/exact-audit-contract.json'
ACCEPTANCE = CLOUD / 'hol-linux-math-prefix342-root-acceptance-v1.json'
BOOT_SOURCE = CLOUD / 'hol_stage2_single.ml'
INFERENCE = CLOUD / 'source_refinement_inference.ml'
RUNNER_SHA = 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
FRESH_TYPES = CLOUD / 'hol_stage2_fresh_types.ml'
PINS = {
    FRESH_TYPES: '65a4fc8163e4613e01ef8010ca730e30eb8eb1a841b7b570f49373a55008e336',
    CLOUD / 'hol_stage2_fresh_types.py': '27119ef79e51424cca2fe823d5a3d31d1a1762929d683d352aea0aafb2d6c309',
    CLOUD / 'source_cached_control.ml': 'c70eacd5e7bccad0cb727be36e1c8653cadff882fd5cc5d297d94f38b73bacda',
    CLOUD / 'source_cached_level_operation.ml': '97946df29a31096505fc6fd88c8cd56c63d4c12929176617a49551fc33318b28',
    INFERENCE: '1ea04bb526de5427667110b8c5d5bb855b43f7b07366b3769266aa2765490d61',
    ACCEPTANCE: 'ff36862d820420ef2c448b325638b73f0e8d1809bb941b702ec783c7163f4f5b',
    PLAN: 'af1ace8227409969ffffe85b9dd3db4c156cdaf989937499ba21bc7e3bc240af',
    BOOT_SOURCE: 'e770fb38a5d3730f2d6ff129f8f86caa272308e8ecebc9be946b65577f54db3f',
    CLOUD / 'linux_job.py': RUNNER_SHA,
    CLOUD / 'hol_evidence.py': 'd64aff2e146cdeee8f11af1d85c46eb8d8847d69efbf90264862847a4f12efaa',
    CLOUD / 'hol_stage2_linux_source_v1.py': '38ac8e3c8dee3bd6a4f440d831a9df2bdfd5ac8c626238fa5a54a1fec7192a5f',
    CLOUD / 'hol_stage2_linux_runtime_contract_v1.py': 'b1dfcb1ed454c135df6362851b354b48ef462a88f58214da18a86608ed526dc3',
    CLOUD / 'hol_stage2_linux_audit_v1.py': '05c869ef5b57381623cf9fcb722cfd121fe6a2b6364fffb14d46ece2f883efad',
}


def checked_bytes(path, digest):
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == digest, f'changed input: {path}')
    return data


def prefix_digest(lines):
    """Match every retained audit row, omitting variable timings and tactic chatter."""
    digest = hashlib.sha256()
    count = 0
    for line in lines:
        if line.startswith((b'CLOUD_', b'[NATIVE ')):
            digest.update(line)
            count += 1
        if line.startswith(b'CLOUD_REMAINING100_PASS '):
            return count, digest.hexdigest()
    raise ValueError('missing completed Linux HOL prefix')


def origin(pins):
    root = json.loads(checked_bytes(ACCEPTANCE, PINS[ACCEPTANCE]))
    report = root['auditor_report']
    pins[Path(report['path'])] = report['sha256']
    audit = json.loads(checked_bytes(Path(report['path']), report['sha256']))
    for name in ('result', 'ledger'):
        pins[ORIGIN / f'remaining100-{name}.json'] = audit[name + '_sha256']
    result = json.loads(checked_bytes(ORIGIN / 'remaining100-result.json', audit['result_sha256']))
    ledger = json.loads(checked_bytes(ORIGIN / 'remaining100-ledger.json', audit['ledger_sha256']))
    require(root['component_replay_accepted'] and root['accepted_mathematical_source_prefix'] == 342
            and result['ledger_sha256'] == audit['ledger_sha256'], 'wrong Linux origin')
    # Recheck the recorded link and replay, including the installed toolchain,
    # all project sources, interface and object bytes, and original command logs.
    cache = {}
    for index in (103, 105):
        entry = result['commands'][index]
        receipt = hol_evidence.verify_command(entry, RUNNER_SHA, cache)
        pins[Path(entry['attempt']) / 'receipt.json'] = entry['receipt_sha256']
    require(receipt['inputs'] == result['inputs'], 'wrong prefix replay inputs')
    with (Path(entry['attempt']) / 'command.log').open('rb') as stream:
        prior_digest = prefix_digest(stream)
    rows = dict(ledger['state'], TERM=[])
    for kind in ('AXIOM', 'DEFINITION', 'REWRITE'):
        for i, term in enumerate(ledger['terms'][kind]):
            rows['TERM'].append([kind, str(i), '0', str(term['free_variables']),
                                 term['conclusion_encoding'].encode().hex()])
    return result, rows, prior_digest


def prepare(build):
    pins = {**PINS, Path(__file__).resolve(): sha(__file__)}
    plan = json.loads(checked_bytes(PLAN, pins[PLAN]))
    pins[CONTRACT] = plan['audit_contract_sha256']
    contract_bytes = checked_bytes(CONTRACT, pins[CONTRACT])
    units = contract_from_bytes(contract_bytes)['exact_load_order']
    require(units == [row['unit'] for row in plan['load_rows']], 'wrong stage 2 order')
    sources = {BOOTSTRAP: checked_bytes(BOOT_SOURCE, pins[BOOT_SOURCE])}
    for row in plan['load_rows']:
        unit = row['unit']
        if unit in CONTROLS:
            # The single-process entrypoint observes actual registration before
            # and after each load. These two slots only mark the boundaries.
            sources[unit] = f'let () = print_endline "STAGE2_BOUNDARY {unit}"\n'.encode()
        else:
            path = ROOT / row['preserved_source']
            pins[path] = row['preserved_source_sha256']
            sources[unit] = checked_bytes(path, pins[path])
    # Authenticate both versions. Preserve all theorem statements,
    # declarations, order and export tables. The one removed quotation
    # was a tactic selecting a polymorphic subterm by a hardcoded type.
    for unit, total in [('Source_refinement_inference', 5), ('Source_cached_control', 25),
                        ('Source_cached_level_operation', 23)]:
        original = sources[unit]
        path = CLOUD / (unit.lower() + '.ml')
        revised = checked_bytes(path, pins[path])
        table = ('let ' + unit.lower() + '_theorems=').encode()
        terms = re.findall(rb'`[^`]*`', original)
        require(len(terms) == total, 'wrong original quotation count: ' + unit)
        if unit == 'Source_cached_control':
            require(terms.pop() == b'`body(SND(source_cachedEnterEager(source_eagerMode mode)st))'
                                   b':source_error+(A#source_cached_state)`',
                    'unexpected cached-control case tactic')
        require(terms == re.findall(rb'`[^`]*`', revised)
                and original[original.index(table):] == revised[revised.index(table):],
                'changed terms or export table: ' + unit)
        sources[unit] = revised
    # Keep the original quote tables and all comparison, closure and state checks.
    # Only the fresh parse may be renamed. Log the untouched parse for cross-checking.
    audit_unit = 'Native_dynamic_restore_stage2_export_audit'
    buf = sources[audit_unit]
    compare = b'    let expected = fresh_type_expected name expected (concl th) in\n'
    for marker, addition in [
        (b'let encode = Native_dynamic_restore_stage2_prestate.encode\n',
         checked_bytes(FRESH_TYPES, pins[FRESH_TYPES])),
        (b'    let expected = parse_term quoted in\n', compare),
        (b'    let expected = if close then list_mk_forall (frees parsed,parsed) else parsed in\n', compare),
    ]:
        require(buf.count(marker) == 1, 'unexpected export audit layout')
        buf = buf.replace(marker, marker + addition)
    parsed = b'    let parsed = parse_term quoted in\n'
    require(buf.count(parsed) == 1, 'unexpected declaration parser')
    sources[audit_unit] = buf.replace(parsed, b'    let parsed = parse_declaration name quoted in\n')
    prior, state, prefix = origin(pins)
    old = prior['commands'][103]['command']
    dirs = list(dict.fromkeys(str(Path(x).parent) for x in old if x.endswith('.cmo')))
    lib = Path(prior['prefix']) / 'lib'
    stdlib = lib / 'ocaml'
    selected = recipe(plan, prior['commands'], prior['child_environment'], str(build),
                      prior['prefix'], prior['child_environment']['HOLLIGHT_DIR'], str(stdlib),
                      {name: str(lib / name) for name in ('zarith', 'camlp5')}, dirs,
                      str(stdlib / 'dynlink/dynlink.cma'))
    jobs = selected['compile_and_link']
    binary = jobs[-1]['outputs'][0]
    env = jobs[-1]['command'][:jobs[-1]['command'].index(jobs[-1]['underlying_executable'])]
    for tool, args, seconds in [('ocamlobjinfo', [], 30), ('ocamlrun', units, 1200)]:
        jobs.append({'label': tool, 'command': env + [prior['prefix'] + '/bin/' + tool, binary] + args,
                     'outputs': [], 'seconds': seconds})

    # Keep every compiler search directory tied to the accepted bytes. Omit
    # unrelated tools and archived evidence from each new command's input list.
    tools = {Path(prior['prefix']) / 'bin' / name for name in ('ocamlc', 'ocamlobjinfo', 'ocamlrun', 'camlp5r')}
    tools.update([Path('/usr/bin/env'), Path('/bin/sh')])
    aliases = {p: p.resolve(strict=True) for p in tools}
    for path, digest in prior['inputs'].items():
        p = Path(path)
        if p in aliases.values() or p.suffix in ('.cmi', '.cmo', '.cma', '.so') or p.name == 'ld.conf':
            pins[p] = digest
    require(all(p in pins for p in aliases.values()), 'unverified OCaml tool')
    for path in selected['prior_link_object_order']:
        require(Path(path) in pins and Path(path).with_suffix('.cmi') in pins, 'unverified prior object')
    for path, digest in pins.items():
        require(sha(path) == digest, f'changed input: {path}')
    search = {Path(d) for d in dirs} | {stdlib, stdlib / 'unix', stdlib / 'dynlink', lib / 'zarith',
                                       lib / 'camlp5', lib / 'stublibs', stdlib / 'stublibs', build}
    return jobs, sources, {str(p): h for p, h in pins.items()}, aliases, search, state, prefix, contract_bytes


def check_search(search, aliases, inputs):
    for path, target in aliases.items():
        require(path.resolve(strict=True) == target, f'changed tool alias: {path}')
    for directory in search:
        for path in directory.iterdir():
            if path.suffix in ('.cmi', '.cmo', '.cma', '.so'):
                require(str(path) in inputs and not path.is_symlink(), f'unbound provider: {path}')


def linked_units(text):
    headers = text.split('Globals defined:\n')
    require(len(headers) == 2 and headers[1].count('\nImported units:') == 1, 'wrong bytecode metadata')
    globals_text, imports_text = headers[1].split('\nImported units:\n')
    names = []
    for line in globals_text.splitlines():
        match = re.fullmatch(r"\t(compilation unit|predefined exception) [\x60]([A-Za-z0-9_]+)'", line)
        require(match, f'unrecognized bytecode global: {line}')
        if match[1] == 'compilation unit':
            names.append(match[2])
    require(len(names) == len(set(names)) and {BOOTSTRAP, 'Dynlink', 'Std_exit'} <= set(names),
            'incomplete baseline metadata')
    # OCaml bytecode Dynlink enumerates units in the CRC table that also
    # have defined globals. Check that intersection before the long replay.
    imports = set()
    for line in imports_text.splitlines():
        match = re.fullmatch(r"\t(?:[0-9a-f]{32}|-{32})\t([A-Za-z0-9_]+)", line)
        require(match and match[1] not in imports, f'invalid or duplicate interface: {line}')
        imports.add(match[1])
    require(set(names) <= imports, 'linked global missing from OCaml interface table')
    return sorted(names)


def audit_replay(log, linked, state, prefix, contract):
    units = contract_from_bytes(contract)['exact_load_order']
    require(not set(linked) & set(units), 'stage 2 unit already linked')
    with log.open('rb') as stream:
        require(prefix_digest(stream) == prefix, 'prior audit transcript changed')
        text = stream.read().decode()
    events = [line for line in text.splitlines() if line.startswith('STAGE2_')]
    expected = ['STAGE2_UNITS\tBASELINE\t' + '\t'.join(linked)]
    for i, unit in enumerate(units):
        expected.append('STAGE2_LOADING\t' + unit)
        if unit in CONTROLS:
            expected.append('STAGE2_BOUNDARY ' + unit)
        expected.append('STAGE2_UNITS\t' + unit + '\t' + '\t'.join(sorted(linked + units[:i+1])))
    require(events == expected, 'runtime registration differs from exact ordered loads')
    require(state_from_log(text, 'BASELINE') == state, 'prior complete state changed')
    final = state_from_log(text, 'POSTAUDIT')
    require(final is not None and text.splitlines()[-1].startswith('CLOUD_STAGE2_STATE_END\tPOSTAUDIT\t'),
            'missing final complete state')
    report = audit_log(text, contract, state, final)
    report['generated_type_variable_renamings'] = check_fresh_types(text, final, report)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', required=True, type=Path)
    parser.add_argument('--execute', action='store_true')
    args = parser.parse_args()
    sys.setrecursionlimit(10000)
    build = args.build.absolute()
    require(build == build.resolve() and not build.exists(), 'choose a new, unaliased build directory')
    jobs, sources, inputs, aliases, search, state, prefix, contract = prepare(build)
    check_search(search - {build}, aliases, inputs)
    print(f'Validated Linux prefix, {len(sources)} sources and {len(jobs)} planned commands.', flush=True)
    if not args.execute:
        return
    build.mkdir(parents=True)
    result = {'status': 'incomplete', 'full_port_complete': False, 'proof_acceptance': False,
              'scope': 'Single-process HOL mathematical replay. No historical fork or server identity.',
              'commands': [], 'inputs': inputs}
    try:
        for directory in ('runtime-home', 'runtime-tmp'):
            (build / directory).mkdir()
        for unit, data in sources.items():
            path = build / (unit.lower() + '.ml')
            with path.open('xb') as out:
                out.write(data)
            inputs[str(path)] = hashlib.sha256(data).hexdigest()
        deadline = time.monotonic() + 7200
        for index, row in enumerate(jobs, 1):
            check_search(search, aliases, inputs)
            require(shutil.disk_usage(build).free >= 8 * GIB, 'insufficient disk headroom')
            require(time.monotonic() + row['seconds'] <= deadline, 'generation deadline')
            attempt, receipt = run(row['command'], build, build / 'evidence', list(inputs),
                                   row['outputs'], row['seconds'], GIB, 7 * GIB)
            result['commands'].append(hol_evidence.command_record(row['label'], attempt, receipt))
            print(index, row['label'], receipt['status'], attempt, flush=True)
            require(receipt['status'] == 'command_passed_not_proof_accepted', f'failed: {attempt}')
            require(receipt['inputs'] == inputs, 'command input differs from selected bytes')
            inputs.update(receipt['outputs'])
            if row['label'] == 'ocamlobjinfo':
                linked = linked_units((attempt / 'command.log').read_text())
                result['baseline_units'] = linked
        check_search(search, aliases, inputs)
        cache = {}
        receipts = [hol_evidence.verify_command(entry, RUNNER_SHA, cache) for entry in result['commands']]
        hol_evidence.verify_input_chain(receipts, inputs)
        audit = audit_replay(attempt / 'command.log', linked, state, prefix, contract)
        exclusive_json(build / 'stage2-audit.json', audit)
        result.update(status='stage2_mathematical_replay_passed_pending_review',
                      audit_sha256=sha(build / 'stage2-audit.json'), prefix_audit_digest=prefix,
                      loaded_units=contract_from_bytes(contract)['exact_load_order'])
        print('Stage 2 checked 146 exports, 37 declarations and 46 registration witnesses. Review pending.')
    except BaseException:
        result['exception'] = traceback.format_exc()
        raise
    finally:
        exclusive_json(build / 'stage2-result.json', result)


if __name__ == '__main__':
    main()
