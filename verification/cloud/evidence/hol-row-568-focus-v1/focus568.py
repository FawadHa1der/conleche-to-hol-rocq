"""Source preview by default. Optional supervised row 568 tactic diagnostic.

Run from the checkout root with the recorded Python interpreter and -B -u.
No proof credit. No compiled project module, prior proof, or assumed lemma.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import re
import sys
import tarfile

HERE = Path(__file__).resolve().parent
CLOUD = Path.cwd() / 'verification/cloud'
EVIDENCE = CLOUD / 'evidence'
NATIVE = CLOUD.parents[2] / '.proof-native'
CANDIDATE = EVIDENCE / 'hol-rows-568-715-v2'
REVIEW = EVIDENCE / 'hol-rows-568-715-v1'
RUNNER_SHA = 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
TOOLS = {
    CLOUD / 'linux_job.py': RUNNER_SHA,
    CLOUD / 'hol_evidence.py': 'd64aff2e146cdeee8f11af1d85c46eb8d8847d69efbf90264862847a4f12efaa',
    CLOUD / 'diagnose_hol_knot_arithmetic.py': 'aa85c884f6cf432f42a1dc9f6eb470972b3a21c0d85ba39539512df9df81fe98',
    CLOUD / 'hol_knot_sources.py': '80272625433637dbfd4467e92b74b59d5486d007a96a586cb95bde6d6bdcf817',
    REVIEW / 'irun_review.py': 'ed9d2d4dbd9c588e609fcee26f6298378c3dc803e2aaba2f32269d850bab9bd2',
    CANDIDATE / 'hol_irun_repair_check.py': 'f45b284ebf3cc70282e489441b713a459692a84f2345ba4b67d469af1f417c13',
}
FLAGS = dict(proof_acceptance=False, full_port_complete=False, registry_credit=0)
RANGES = '119842804327f8b4fff038b05e7a9a68750d01c0d1b88e7c54409481f24400a7'
SLICES = '110fb3ed56cb8a7fe424fc1b7ee513551bf71120236c031bc7f3eaf3a3bc254a'
TRIAL = 'c3d419a833a3b7af5880e6875713d591b07154cc44f7e438bebc2c57a6df508f'


def digest(data):
    return sha256(data).hexdigest()


def need(value, message):
    if not value:
        raise ValueError(message)


for path, pin in TOOLS.items():
    need(path.resolve() == path and digest(path.read_bytes()) == pin, 'changed tool ' + str(path))
sys.path[:0] = list(map(str, (CLOUD, REVIEW, CANDIDATE)))
import diagnose_hol_knot_arithmetic as runner
import hol_evidence as evidence
import hol_knot_sources as src
import hol_irun_repair_check as candidate
import irun_review as review
from linux_job import GIB, exclusive_json, sha


def prerequisites(pins):
    catalog = json.loads(src.read(src.PLAN, src.PLAN_SHA256, pins))
    providers = src.catalogs(catalog, pins)
    support = json.loads(src.read(CLOUD / 'hol-compile-support-manifest-v2.json',
                         '20542c3442f177dffd50d6d26b440af671664c600f824abe1e67cdb15ee79ff1', pins))
    for item in support['compile_support_sources']:
        if item['unit'] in ('Quot_install', 'Zero_install'):
            providers[item['unit']] = src.ROOT / item['source'], item['source_sha256'], []
    rows = json.loads(src.read(HERE / 'ranges.json', RANGES, pins))
    cache, statements, taken = {}, [], set()
    kinds = Counter()
    for unit, start, end in rows:
        if unit not in cache:
            path, pin, _ = providers[unit]
            cache[unit] = src.read(path, pin, pins).decode().splitlines(True)
        text = ''.join(cache[unit][start - 1:end]).rstrip()
        occupied = {(unit, n) for n in range(start, end+1)}
        need(not occupied & taken and text.endswith(';;'), 'overlap or partial range')
        taken.update(occupied)
        for command in text.split(';;')[:-1]:
            command = command.strip() + ';;'
            quote = src.QUOTED.match(command)
            if quote and not quote[2].startswith('prove') and command[quote.end():] == ';;':
                tag = quote[2].split()[0]
            elif src.DATATYPE.fullmatch(command):
                tag = 'define_type'
            else:
                need(unit == 'Source_nat_wf_pins' and start == 5 and command.startswith('new_type_abbrev'),
                     'unexpected syntax ' + command[:100])
                tag = 'new_type_abbrev'
            kinds[tag] += 1
            statements.append((unit, command))
    need(kinds == dict(new_definition=501, new_recursive_definition=305, define_type=41, new_type_abbrev=1),
         'wrong prerequisite counts')
    need(digest(''.join(c + '\n' for _, c in statements).encode()) == SLICES, 'ordered declarations changed')
    binding = ''.join(cache['Source_lambda'][122:126])
    need(digest(binding.encode()) == '28c2a7e34256813efdcd6b6540eaa9469b3fe3e4f5ba7288fa238d22fb122949',
         'SOURCE_BIND_SUCCESS')
    return statements, binding, kinds


def source(pins):
    plan, files, *_ = review.recipe(review.preview_prefix(568), 568)
    for key, value in plan['inputs'].items():
        need(pins.setdefault(key, value) == value, 'conflicting checker/source hashes')
    for name, value in review.CHECKERS.items():
        need(pins.setdefault(str(CLOUD / name), value) == value, 'conflicting replay pins')
    text = src.read(CANDIDATE / candidate.FILE, candidate.STAGED, pins)
    check = candidate.inspect(files[candidate.FILE], text, plan)
    return text, candidate.check_bindings(text, plan), check


BEGIN = r"""
open Hol_fast;;
let mark568 label = Printf.printf "\nF568_%s\n%!" label;;
let check568 label tm th =
  if hyp th <> [] || frees (concl th) <> [] || not (aconv tm (concl th))
  then failwith ("different or open theorem " ^ label);;
let step568 label tac g =
  Printf.printf "\nS568_BEGIN %s\n%!" label;
  print_goal g; Format.pp_print_flush Format.std_formatter ();
  try
    let (_,goals,_) as result = tac () g in
    Printf.printf "\nS568_RETURN %s %d\n%!" label (List.length goals);
    result
  with ex ->
    Printf.printf "\nS568_FAILED %s %S\n%!" label (Printexc.to_string ex);
    raise ex;;
let run568 name expected prove_one =
  mark568 ("TRY " ^ name);
  try
    let th = prove_one () in
    check568 name expected th;
    if type_vars_in_term (concl th) <> [] then failwith "non-ground formula";
    mark568 ("OK " ^ name);
    Some th
  with ex ->
    Printf.printf "\nF568_FAIL %s %S\n%!" name (Printexc.to_string ex);
    None;;
"""
RELATION = r"""
let () =
  if get_const_type "source_pureKnot" <> `:source_mode->num->source_calls` ||
     get_const_type "source_checkFullDecl" <>
       `:source_calls->nat_pin_set list->source_full_env->kdeclaration->source_error+source_full_env` ||
     get_const_type "source_checkFullFold" <>
       `:source_calls->nat_pin_set list->source_full_env->kdeclaration list->source_error+source_full_env`
  then failwith "wrong dispatch signature";;
let prior568 = !the_inductive_definitions;;
let () = mark568 "RELATION";;
@@INTRO@@
let () =
  if get_const_type "source_fueledRun" <>
     `:source_mode->nat_pin_set list->kdeclaration list->source_full_env->source_full_env->bool`
  then failwith "wrong fueled run signature";
  (match !the_inductive_definitions with
   | (r,i,c)::old when old == prior568 && r == source_fueled_run_rules &&
        i == source_fueled_run_induct && c == source_fueled_run_cases ->
       check568 "rules" `@@RULES@@` r;
       List.iter (fun th -> if hyp th <> [] || frees (concl th) <> [] ||
         type_vars_in_term (concl th) <> [] then failwith "open relation witness") [r;i;c]
   | _ -> failwith "wrong inductive registrations");
  mark568 "RELATION_OK";;
"""



DEPS = [(), (), (0, 1), (0,), (0, 1)]


def instrument(index, text, labels):
    """Change only tactic application tracing. Return the identical goalstate."""
    def step(branch, expr):
        label = f'{index}.{branch}.{len(labels)}.{expr.split("[")[0].split("(")[0].split()[0]}'
        labels.append(label)
        return f'(step568 "{label}" (fun () -> {expr}))'

    def sequence(branch, expr):
        terms = re.split(r'\s+THEN\s+', expr.strip())
        return ' THEN '.join(step(branch, piece) for piece in terms)

    if index != 3:
        return sequence('shared', text)
    prefix, rest = text.strip().split(' THENL\n   [')
    base_case, cons_case = rest.removesuffix(']').split(';\n    REPEAT')
    a, b, c = re.split(r'\s+THEN\s+', 'REPEAT' + cons_case)
    start = 'FIRST_X_ASSUM(fun ih ->\n      DISCH_THEN(CHOOSE_THEN(fun h ->\n        '
    need(c.startswith(start) and c.endswith(')))'), 'unexpected inner tactic')
    result = step('split', prefix) + ' THENL [' + sequence('nil', base_case) + ';\n'
    result += step('cons', a) + ' THEN ' + step('cons', b) + ' THEN '
    accept = step('witness', c[len(start):-3])
    discharge = step('cons', 'DISCH_THEN(CHOOSE_THEN(fun h -> ' + accept + '))')
    return result + step('cons', 'FIRST_X_ASSUM(fun ih -> ' + discharge + ')') + ']'


def proof(index, match, labels):
    name, quote, tac = [x.decode() for x in match.groups()]
    names = candidate.NAMES
    deps = DEPS[index]
    need(name == names[index] and [k for k, label in enumerate(names) if label in tac] == list(deps),
         'wrong proof dependencies')
    body = instrument(index, tac, labels)
    call = 'run568 "' + name + '" ' + chr(96) + quote + chr(96)
    call += ' (fun () -> prove (' + chr(96) + quote + chr(96) + ',\n  ' + body + '))'
    if deps:
        variables = ', '.join('proof568_' + str(i) for i in deps)
        pattern = ', '.join('Some ' + names[i] for i in deps)
        call = (f'match ({variables}) with\n | ({pattern}) -> {call}\n'
                f' | _ -> mark568 "BLOCKED {name}"; None')
    return f'let proof568_{index} =\n {call};;\n'


def prepare():
    pins = {str(p): h for p, h in TOOLS.items()}
    pins[str(Path(__file__).resolve())] = sha(__file__)
    pins[str(HERE / 'monitor.py')] = sha(HERE / 'monitor.py')
    pins[str(CLOUD / 'driver_exit.py')] = sha(CLOUD / 'driver_exit.py')
    statements, binding, kinds = prerequisites(pins)
    trial, matches, checks = source(pins)
    code = [BEGIN]
    for i, (unit, command) in enumerate(statements, 1):
        code.extend([f'let () = mark568 "DEF {i} {unit}";;', command])
    code += ['let () = mark568 "BIND";;', binding, 'let () = check568 "bind" ' + chr(96)
             + src.QUOTED.match(binding)[3] + chr(96) + ' SOURCE_BIND_SUCCESS;;']
    intro = trial[trial.index(b'let source_fueled_run_rules'):matches[0].start()].decode()
    rules = intro.split(chr(96))[1]
    need(digest(rules.encode()) == candidate.RULE_SHA, 'wrong rules')
    code.append(RELATION.replace('@@INTRO@@', intro).replace('@@RULES@@', rules))
    labels = []
    for i, match in enumerate(matches):
        code.append(proof(i, match, labels))
    code.append('let () = mark568 "END";;')
    data = ('\n'.join(code) + '\n').encode()
    need(digest(data) == TRIAL, 'diagnostic source changed ' + digest(data))
    markers = [f'F568_DEF {i} {u}' for i, (u, _) in enumerate(statements, 1)]
    markers.extend(['F568_BIND', 'F568_RELATION', 'F568_RELATION_OK'])
    markers.extend('F568_' + op + ' ' + name for name in candidate.NAMES for op in ('TRY', 'OK'))
    markers.append('F568_END')
    return data, pins, dict(**FLAGS, candidate=checks, declaration_counts=dict(kinds),
                            source_sha256=TRIAL, labels=labels, expected_markers=markers)


def check_trace(lines, trial):
    markers = [s for s in lines if s.startswith('F568_')]
    errors = [s for s in lines if s.startswith(('S568_FAILED', 'F568_FAIL', 'F568_BLOCKED'))]
    need(not errors, 'failed steps or blocked theorems ' + str(errors))
    need(markers == trial['expected_markers'], 'incomplete/changed marker sequence')
    stack, seen = [], set()
    for line in lines:
        if not line.startswith('S568_'):
            continue
        op, label, *args = line.split()
        need(label in trial['labels'], 'unrecognized tactic')
        if op == 'S568_BEGIN':
            need(not args, 'bad tactic begin')
            stack.append(label)
            seen.add(int(label.split('.')[0]))
        else:
            need(op == 'S568_RETURN' and stack and stack.pop() == label and len(args) == 1
                 and args[0].isdigit(), 'unbalanced tactic trace')
    need(not stack and seen == set(range(5)), 'incomplete tactic sequence')


def toolchain(pins):
    """Use the archived first compiler receipt. No predecessor working tree needed."""
    archive = EVIDENCE / 'hol-linux-knot-65-110-v2/build.tar.gz'
    pin = '8fa6bc322b35098ef365eeafbbf7edf50ffb5b110a1b8e7823ec252541249de3'
    need(sha(archive) == pin, 'changed archive')
    pins[str(archive)] = pin
    with tarfile.open(archive) as store:
        data = store.extractfile('hol-linux-knot-65-110-v2/' + runner.RECEIPT).read()
    need(digest(data) == runner.RECEIPT_SHA, 'wrong basis')
    basis = json.loads(data)
    root = Path(basis['cwd']).parent
    for key, value in basis['inputs'].items():
        path = Path(key)
        if path.is_relative_to(root / 'hol-linux-core-build-v3') or path.is_relative_to(root / 'opam/conleche-linux'):
            pins[str(NATIVE / path.relative_to(root))] = value
    need(sum(Path(p).is_relative_to(NATIVE / 'opam/conleche-linux') for p in pins) == 1449 and
         sum(Path(p).is_relative_to(NATIVE / 'hol-linux-core-build-v3') for p in pins) == 12, 'wrong pin counts')
    return basis['executable']


def execute(data, pins, trial):
    expected_exe = toolchain(pins)
    need(sha('/usr/bin/env') == expected_exe['sha256'], 'environment executable')
    for path, value in pins.items():
        need(sha(path) == value and str(Path(path).resolve(strict=True)) == path, 'changed input ' + path)
    for name in ('ocamlc', 'camlp5r', 'ocamlrun'):
        need(str((NATIVE / 'opam/conleche-linux/bin' / name).resolve(strict=True)) in pins, 'unpinned tool')
    build = NATIVE / HERE.name
    need(build.resolve() == build, 'unexpected build location')
    build.mkdir()
    print(build, flush=True)
    (build / 'home').mkdir()
    (build / 'tmp').mkdir()
    source_path = build / 'diagnose.ml'
    with source_path.open('xb') as stream:
        stream.write(data)
    pins[str(source_path)] = TRIAL
    exclusive_json(build / 'trial.json', trial)
    pins[str(build / 'trial.json')] = sha(build / 'trial.json')
    lines = runner.run_trial(NATIVE, build, pins, ['diagnose'])
    attempts = sorted((build / 'evidence').glob('*/receipt.json'))
    need(len(attempts) == 2, 'wrong receipt count')
    receipts, checked, commands = [], {}, []
    for path, label in zip(attempts, ['compile', 'run'], strict=True):
        record = evidence.command_record(label, path.parent, json.loads(path.read_bytes()))
        receipt = evidence.verify_command(record, RUNNER_SHA, checked)
        policy = receipt['policy']
        need(receipt['cwd'] == str(build) and receipt['executable'] == expected_exe
             and policy['timeout_seconds'] == 120 and policy['rss_cap_bytes'] == GIB
             and policy['reserve_bytes'] == 7 * GIB and policy['sampling_seconds'] == 0.1
             and receipt['proof_acceptance'] is False and receipt['full_port_complete'] is False,
             'wrong command or limits')
        commands.append(record)
        receipts.append(receipt)
    evidence.verify_input_chain(receipts, pins)
    check_trace(lines, trial)
    exclusive_json(build / 'diagnostic.json', dict(**FLAGS, commands=commands, source_sha256=TRIAL,
                   status='isolated tactic trace complete, no audit or acceptance'))
    print('Five isolated proof traces complete. No proof credit. full_port_complete=false')


if __name__ == '__main__':
    need(sys.argv[1:] in ([], ['--build', str(NATIVE / HERE.name), '--execute']), 'unsupported mode')
    data, pins, trial = prepare()
    print(json.dumps(dict(**FLAGS, declaration_counts=trial['declaration_counts'], source_sha256=TRIAL,
                          bytes=len(data), proof_count=5, tactic_sites=len(trial['labels']))), flush=True)
    if sys.argv[1:]:
        execute(data, pins, trial)
