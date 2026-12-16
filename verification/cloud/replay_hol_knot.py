#!/usr/bin/env python3
"""Extend the reviewed single-process Linux HOL replay with the next knot sources.

Select a last row after the reviewed prefix. Without --execute, check the
inputs and commands only. A passing run still needs a component review.
"""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import sys
import time
import traceback

import hol_evidence
import hol_restore
import hol_knot_sources as sources
from hol_knot_audit import check_delta
import hol_stage2_linux_audit_v1 as terms
from hol_stage2_fresh_types import rename
from linux_job import GIB, exclusive_json, run, sha
from replay_hol_stage2 import CLOUD, checked_bytes, require
import replay_hol_stage2 as s2
import replay_hol_stage3 as s3

REVIEW = CLOUD / 'evidence/hol-linux-stage3-single-v1/component-review.json'
TEMPLATE = CLOUD / 'hol_knot_audit.ml.in'
ARITHMETIC = CLOUD / 'hol_knot_arithmetic.ml'
ARITH_UNIT = 'Hol_knot_arithmetic'
ARITH_ROWS = {69, 72, 74, 75, 77, 85, 86, 98, 102, 103, 104, 105, 108, 109, 110}
PINS = {
    CLOUD / 'hol_restore.py': '96bfc7b263d294a70758a402c3e398dfba35e77c1ee0d38af8d6f8f2d9d8c182',
    REVIEW: 'bcb59f74f73d4c1aded9492f2327a2a9f1df4293b5b24ca1af9ff98e017a90de',
    TEMPLATE: '8530da97c40168fa2bc4bab7307b615f0d08fe93b8b9b049f93570eb8fc81241',
    ARITHMETIC: '5a62be80f0c21cb7a089f8ffbc71edcf0a9ded9a700cc789f98b9521fd4cb20f',
    CLOUD / 'hol_knot_sources.py': '80272625433637dbfd4467e92b74b59d5486d007a96a586cb95bde6d6bdcf817',
    CLOUD / 'hol_knot_types.py': 'ea4d2b60c27ab5425014e1e44798e550675d1e8c1af9d947804b77885dd7788c',
    CLOUD / 'replay_hol_stage3.py': 'b0b9697ebee5a8ad02cb60acbb01bb59d553d95cfc5c3e74ec1d8eadc19d9db7',
    CLOUD / 'check_hol_stage2_delta.py': 'efc99182c9c83a92d7cf11a37e2b3271a9407fda93a05f8b8098e5c4b1704a2c',
    CLOUD / 'hol_knot_audit.py': 'f2190094cb82e251c0efa89eb5e70e277758e27c8632d2004c49061b46e57c1a',
    CLOUD / 'hol_stage2_inductives.py': 'bb7b5f48d7cbef80825923980f694878a33ba2fa2897a5e8c49eba7f4f0f5fe0',
    **s3.PINS,
}
AUDITOR = 'Native_knot_export_audit'
TERMINAL = 'Native_knot_end'


def render(plan, tag='KNOT_'):
    tables = dict(EXPECTED=[], ARRAYS=[], DECLARATIONS=[], WITNESSES=[])
    for row in plan['expected_exact_exports']:
        tables['EXPECTED'].append(f'("{row["name"]}", {json.dumps(row["quotation"])})')
    for row in plan['ordered_sources']:
        for array in row['original_export_arrays']:
            u = row['unit']
            tables['ARRAYS'].append(f'List.map (fun (n,th) -> "{u}." ^ n,th) {u}.{array["array"]}')
    for row in plan['expected_exact_declaration_bindings']:
        name = row['name']
        head = row['head'] if row['kind'] == 'new_recursive_definition' else ''
        tables['DECLARATIONS'].append(
            f'("{name}", "{head}", {json.dumps(row["quotation"])}, {name})')
    for name in plan['expected_type_witnesses']:
        tables['WITNESSES'].append(f'("{name}", {name})')
    text = checked_bytes(TEMPLATE, PINS[TEMPLATE]).decode()
    require(tag in ('KNOT_', 'NEXT_') and text.count('KNOT_') == 5, 'unexpected audit template')
    text = text.replace('KNOT_', tag)
    for key, rows in tables.items():
        require(text.count('@@' + key + '@@') == 1, 'missing audit table ' + key)
        text = text.replace('@@' + key + '@@', ';\n'.join(rows))
    return text.encode()


def predecessor(inputs):
    review = json.loads(checked_bytes(REVIEW, PINS[REVIEW]))
    hashes = review['review_hashes']
    result_path, = [Path(k) for k in hashes if k.endswith('/stage3-result.json')]
    result = json.loads(checked_bytes(result_path, hashes[str(result_path)]))
    require(review['component_replay_accepted'] and review['mathematical_prefix_after'] == 405
            and len(result['commands']) == 40, 'wrong predecessor')
    inputs[str(result_path)] = hashes[str(result_path)]
    cache = {}
    receipts = [hol_evidence.verify_command(row, s2.RUNNER_SHA, cache) for row in result['commands']]
    hol_evidence.verify_input_chain(receipts, result['inputs'])
    linked, loaded = result['baseline_units'], result['loaded_units']
    require(len(linked) == 428 and len(set(linked + loaded)) == len(linked) + 71,
            'unexpected previous registry')
    log = Path(result['commands'][-1]['attempt']) / 'command.log'
    require(hashes[str(log)] == receipts[-1]['evidence_files']['command.log'], 'wrong previous log')
    inputs[str(log)] = hashes[str(log)]
    original = result_path.parent
    # The previous result binds the 35 authenticated stage 2 objects and all
    # 36 new compile outputs through its complete verified command-input chain.
    files = {}
    for unit in loaded:
        for ext in ('.cmo', '.cmi'):
            p = original / (unit.lower() + ext)
            inputs[str(p)] = result['inputs'][str(p)]
            files[p.name] = checked_bytes(p, inputs[str(p)])
    boot = original / (s2.BOOTSTRAP.lower() + '.ml')
    inputs[str(boot)] = result['inputs'][str(boot)]
    files[boot.name] = checked_bytes(boot, inputs[str(boot)])
    return files, linked, loaded, log, tuple(review['command_log_prefix'])


def batch_sources(build, jobs, units):
    """Combine consecutive ocamlc -c sources with identical compiler options.

    Keep the bootstrap, generated observer, terminal, linker and runtime
    independent. OCaml emits the standard .cmo/.cmi pair for each input
    when no -o is given. The same receipt binds every input and output in
    a group. Never use partial outputs from a failed command.
    """
    require(len(jobs) == len(units) + 4 and len(units) >= 2 and
            len(units) == len(set(units)), 'unexpected unit schedule')
    groups = []
    for unit, job in zip(units[:-2], jobs[1:-5], strict=True):
        stem = unit.lower()
        args = job['command'][:-4]
        require(unit.isascii() and unit.isidentifier() and unit[0].isupper()
                and job['label'] == 'compile_' + unit
                and job['command'][-4:] == ['-c', stem + '.ml', '-o', stem + '.cmo']
                and sum(Path(x).name == 'ocamlc' for x in args) == 1
                and '-c' not in args and '-o' not in args
                and job['outputs'] == [str(build / (stem + ext)) for ext in ('.cmo', '.cmi')],
                'unexpected OCaml source command ' + unit)
        # Bound work in one admission window. Preserve ordered -open flags,
        # the preprocessor, environment and search path exactly.
        if (not groups or len(groups[-1]) == 16 or groups[-1][0]['command'][:-4] != args
                or groups[-1][0]['seconds'] != job['seconds']):
            groups.append([])
        groups[-1].append(job)
    selected = [jobs[0]]
    for group in groups:
        start = group[0]
        if len(group) == 1:
            selected.append(start)
            continue
        selected.append(dict(label=start['label'] + '_through_' + group[-1]['label'].removeprefix('compile_'),
                             command=start['command'][:-4] + ['-c'] + [r['command'][-3] for r in group],
                             outputs=[path for r in group for path in r['outputs']],
                             seconds=start['seconds']))
    selected.extend(jobs[-5:])
    outputs = [path for job in selected for path in job['outputs']]
    require(len(outputs) == len(set(outputs)) and outputs == [p for job in jobs for p in job['outputs']],
            'changed OCaml output selection')
    return selected


def prepare(build, last):
    return stage(build, last, hol_restore.prepare(build))


def stage(build, last, base):
    jobs, _, inputs, aliases, search, _, prefix, _ = base
    for path, digest in PINS.items():
        require(sha(path) == digest, 'changed input ' + str(path))
        inputs[str(path)] = digest
    inputs[str(Path(__file__).resolve())] = sha(__file__)
    files, linked, loaded, log, expected = predecessor(inputs)
    require(prefix == expected, 'wrong original prefix')
    plan = sources.select(65, last, linked + loaded, inputs)
    # Proof-producing library, loaded separately from the mathematical plan.
    units, opens = [ARITH_UNIT], {ARITH_UNIT: []}
    files[ARITH_UNIT.lower() + '.ml'] = checked_bytes(ARITHMETIC, PINS[ARITHMETIC])
    for row in plan['ordered_sources']:
        name, src = row['unit'], row['source']
        files[name.lower() + '.ml'] = checked_bytes(sources.local(src['path']), src['sha256'])
        visibility = plan['interface_plan']['source_visibility_candidates'][name]
        opens[name] = list(visibility['candidate_additional_opens'])
        if row['order'] in ARITH_ROWS:
            opens[name].append(ARITH_UNIT)
        units.append(name)
    units.extend([AUDITOR, TERMINAL])
    require(not set(units).intersection(linked + loaded) and len(set(units)) == len(units),
            'duplicate registration')
    files[AUDITOR.lower() + '.ml'] = render(plan)
    files[TERMINAL.lower() + '.ml'] = b'let () = print_endline "KNOT_END"\n'
    continuation = s3.CONTINUE.replace('STAGE3_', 'KNOT_').replace('stage 3', 'knot')
    continuation = continuation.replace('emit_state "TERMINAL"', 'emit_state "KNOT"')
    files[s2.BOOTSTRAP.lower() + '.ml'] += continuation.replace(
        '@@LOADS@@', ';'.join(map(json.dumps, units))).encode()
    s2.check_search(search - {build}, aliases, inputs)
    combined = s3.commands(build, jobs, units, opens)
    if last == 110:
        # The 405-source predecessor and this extension execute in one
        # process. The third attempt reached row 69 at the stage 2 limit.
        require(len(combined) == 53 and combined[-1]['label'] == 'ocamlrun'
                and combined[-1]['seconds'] == 1200, 'changed combined replay schedule')
        combined[-1] = {**combined[-1], 'seconds': 2400}
    return (plan, batch_sources(build, combined, units), files, inputs, aliases, search,
            linked, loaded, units, log, prefix)


def recursive_body(tree, name, schema):
    """Close one shared free head at exactly its complete registered type."""
    uses = []

    def visit(node):
        if not isinstance(node, tuple):
            return node
        require(node[:2] != ('c', name), 'already registered head ' + name)
        if node[:1] == ('free',):
            require(node == ('free', name, schema), 'wrong recursive name or type ' + name)
            uses.append(node)
            return ('c', name, schema)
        return tuple(visit(child) for child in node)

    closed = visit(tree)
    require(uses, 'vacuous recursive registration ' + name)
    return closed


def final_state(lines, expected="KNOT"):
    """Read the appended state independently of the predecessor phase labels."""
    data = {'TERM': [], 'TYPE': [], 'CONSTANT': []}
    rank = -1
    for line in lines[:-1]:
        label, phase, *fields = line.split('\t')
        kind = label.removeprefix('CLOUD_STAGE2_STATE_')
        require(label == 'CLOUD_STAGE2_STATE_' + kind and kind in data and phase == expected,
                'unexpected final state record')
        require(list(data).index(kind) >= rank, 'out of order registry')
        rank = list(data).index(kind)
        data[kind].append(fields)
    counts = [sum(row[0] == k for row in data['TERM']) for k in ('AXIOM', 'DEFINITION', 'REWRITE')]
    counts += [len(data['TYPE']), len(data['CONSTANT'])]
    require(lines[-1].split('\t') == ['CLOUD_STAGE2_STATE_END', expected, *map(str, counts)],
            'incorrect final counts')
    return terms.validate_full_state(data)


def audit_run(log, prior_log, linked, loaded, units, prefix, plan):
    with prior_log.open('rb') as previous, log.open('rb') as actual:
        require(s2.prefix_digest(previous) == s2.prefix_digest(actual) == prefix,
                'changed Linux HOL prefix')
        prior = previous.read().decode()
        text = actual.read().decode()
    require(text.endswith('\n') and not any(s in text for s in ('\r', '\x00', 'Fatal error:', 'Exception:')),
            'incomplete or failed replay')
    replay, suffix = text.split('KNOT_BEGIN\n')

    def observations(buf):
        return [s for s in buf.splitlines() if s.startswith(
            ('CLOUD_', '[NATIVE ', 'STAGE2_', '[DYNAMIC RESTORE STAGE2 ', 'STAGE3_', 'KNOT_'))]

    require(observations(replay) == observations(prior), 'prior registry or audit changed')
    old = terms.validate_full_state(s3.state_from_log(replay, 'TERMINAL'))
    lines = suffix.splitlines()
    split = next(i for i, line in enumerate(lines) if line.startswith('CLOUD_STAGE2_STATE_'))
    new = final_state(lines[split:])
    records = [line.split('\t') for line in observations('\n'.join(lines[:split]))]
    return audit_records(old, new, plan, records, linked + loaded, units, AUDITOR, TERMINAL, 'KNOT_')


def audit_records(old, new, plan, records, prior, units, auditor, terminal, tag):
    """Check the exact export/declaration stream and ordered module registrations."""
    require(units[-2:] == [auditor, terminal] and len(units) == len(set(units))
            and not set(units).intersection(prior), 'unexpected auditor or registry')
    report = {'exports': [], 'declarations': [], 'renamings': [], 'witnesses': {},
              'proof_acceptance': False, 'full_port_complete': False}

    def take(*fields, extra=0):
        require(records and records[0][:len(fields)] == list(fields)
                and len(records[0]) == len(fields) + extra, 'unexpected audit record ' + str(fields[:2]))
        return records.pop(0)[len(fields):]

    def decode(raw, free=0):
        return terms._term(raw, new['types'], new['constants'], free)

    def pair(kind, row, dest):
        name = row['name']
        opened = None
        if row.get('kind') == 'new_recursive_definition':
            opened, = take(tag + 'HEAD', name, row['head'], extra=1)
        rename_info = None
        if records and records[0][0] == tag + 'RENAME':
            src, dst, original = take(tag + 'RENAME', name, extra=3)
            rename_info = (src, dst)
            report['renamings'].append({'name': name, 'from': src, 'to': dst, 'raw': original})
        expected, actual = [decode(value) for value in take(tag + kind, name, '0', '0', extra=2)]
        terms._same(expected, actual, 'changed proposition ' + name)
        if rename_info:
            require(rename(decode(original)['alpha'], *rename_info) == actual['alpha'],
                    'wrong generated variable ' + name)
        if opened is not None:
            head = row['head']
            tree = decode(opened, 1)['alpha']
            if rename_info:
                tree = rename(tree, *rename_info)
            require(recursive_body(tree, head, new['constants'][head]) == actual['alpha'],
                    'invalid recursive head ' + head)
        dest.append({'name': name, 'quotation_sha256': row['quotation_sha256'],
                     'expected': terms._public_term(expected), 'actual': terms._public_term(actual)})

    for i, unit in enumerate(units):
        take(tag + 'LOADING', unit)
        if unit == auditor:
            for row in plan['expected_exact_exports']:
                pair('EXPORT', row, report['exports'])
            for row in plan['expected_exact_declaration_bindings']:
                pair('DECLARATION', row, report['declarations'])
            for name in plan['expected_type_witnesses']:
                raw, = take(tag + 'WITNESS', name, '0', '0', extra=1)
                decode(raw)
                report['witnesses'][name] = raw
            take(tag + 'COMPLETE')
        if unit == terminal:
            take(tag + 'END')
        take(tag + 'UNITS', unit, *sorted(prior + units[:i+1]))
    require(not records, 'unexpected trailing log events')
    declarations = {row['name']: row['actual']['hex'] for row in report['declarations']}
    report['registrations'] = check_delta(old, new, plan, declarations, report['witnesses'])
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build', type=Path, required=True)
    parser.add_argument('--last', type=int, default=110)
    parser.add_argument('--execute', action='store_true')
    args = parser.parse_args()
    sys.setrecursionlimit(10000)
    build = args.build.absolute()
    require(build == build.resolve() and not build.exists(), 'choose a new unaliased build directory')
    require(65 <= args.last <= 110, 'outside reviewed registration range')
    prepared = prepare(build, args.last)
    plan, jobs = prepared[:2]
    print(f'Validated {len(plan["ordered_sources"])} sources, {len(plan["expected_exact_exports"])} exports, '
          f'{len(plan["expected_exact_declaration_bindings"])} declarations, '
          f'{len(plan["expected_type_bindings"])} types and {len(jobs)} commands.', flush=True)
    if not args.execute:
        return
    execute(build, prepared, audit_run, {})


def execute(build, prepared, audit, origin):
    """Run one fully staged segment and preserve the receipt chain, even on failure."""
    (plan, jobs, files, inputs, aliases, search, linked, loaded, units,
     prior_log, prefix) = prepared
    require(prior_log is not None and build == build.resolve() and not build.exists(),
            'missing predecessor or reused build directory')
    build.mkdir(parents=True)
    result = {'status': 'incomplete', 'full_port_complete': False, 'proof_acceptance': False,
              'stage3_review_sha256': PINS[REVIEW], 'commands': [], 'inputs': inputs,
              'scope': 'Mathematical replay of dynamic promise knot prerequisites.',
              'first': plan['first'], 'last': plan['last'], **origin}
    try:
        exclusive_json(build / 'knot-plan.json', plan)
        inputs[str(build / 'knot-plan.json')] = sha(build / 'knot-plan.json')
        for directory in ('runtime-home', 'runtime-tmp'):
            (build / directory).mkdir()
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
            require(receipt['inputs'] == inputs, 'changed knot command input')
            inputs.update(receipt['outputs'])
            if row['label'] == 'ocamlobjinfo':
                require(s2.linked_units((attempt / 'command.log').read_text()) == linked,
                        'linked registry differs from predecessor')
        s2.check_search(search, aliases, inputs)
        cache = {}
        receipts = [hol_evidence.verify_command(entry, s2.RUNNER_SHA, cache) for entry in result['commands']]
        hol_evidence.verify_input_chain(receipts, inputs)
        report = audit(attempt / 'command.log', prior_log, linked, loaded, units, prefix, plan)
        exclusive_json(build / 'knot-audit.json', report)
        result.update(status='knot_mathematical_replay_passed_pending_review', baseline_units=linked,
                      audit_sha256=sha(build / 'knot-audit.json'), loaded_units=loaded + units)
        print('Checked the selected knot extension. Review pending.')
    except BaseException:
        result['exception'] = traceback.format_exc()
        raise
    finally:
        exclusive_json(build / 'knot-result.json', result)


if __name__ == '__main__':
    main()
