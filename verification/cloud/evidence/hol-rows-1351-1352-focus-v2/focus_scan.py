"""Offline preview, or a bounded fresh HOL diagnostic of the six frontend datatypes and all Scan proofs.

The two prerequisite declarations and all six target declarations come directly
from the pinned source files. No project object or prior proof is linked.
This is diagnostic evidence only, with zero registry or proof credit.
"""
from hashlib import sha256
import json
from pathlib import Path
import sys
import tarfile

HERE = Path(__file__).resolve().parent
CLOUD = Path.cwd() / 'verification/cloud'
EVIDENCE = CLOUD / 'evidence'
NATIVE = CLOUD.parents[2] / '.proof-native'
RUNNER_SHA = 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'
TOOLS = {
    CLOUD / 'hol_knot_audit.ml.in': '8530da97c40168fa2bc4bab7307b615f0d08fe93b8b9b049f93570eb8fc81241',
    CLOUD / 'linux_job.py': RUNNER_SHA,
    CLOUD / 'driver_exit.py': '50fc6a44d9320d6ffb869c279a80c1964ae9cbba04d44298c992f2bf7de54aa1',
    CLOUD / 'hol_evidence.py': 'd64aff2e146cdeee8f11af1d85c46eb8d8847d69efbf90264862847a4f12efaa',
    CLOUD / 'diagnose_hol_knot_arithmetic.py': 'aa85c884f6cf432f42a1dc9f6eb470972b3a21c0d85ba39539512df9df81fe98',
    CLOUD / 'hol_knot_sources.py': '80272625433637dbfd4467e92b74b59d5486d007a96a586cb95bde6d6bdcf817',
    CLOUD / 'hol_stage2_linux_audit_v1.py': '05c869ef5b57381623cf9fcb722cfd121fe6a2b6364fffb14d46ece2f883efad',
    HERE / 'monitor.py': '01a68a81b4d27fae7998eb49995db3c8220d7ef976992eefeb66a9a3d2fbe29e',
}
ORIGINS = {
    'con_leche': ('b9cd76866cb87125cc2963cae26b5365e8829ddc354e8705e63b73fb490e6258',
                  ['kname', 'kernel_error']),
    'scan': ('c3b288bb5482a921627eac5c355f214b4ec1fea144a3c595d2c9c8810253df78',
             ['scan_result', 'scan_step', 'scan_value', 'full_line']),
    'export_c': ('b9893f0215fd9c1791627def0ca5d192cdafb4e1f49719628a2d66444ae2fe74',
                 ['full_failure', 'full_pipeline_failure']),
}
FLAGS = dict(proof_acceptance=False, full_port_complete=False, registry_credit=0)
TRIAL = '3f0847b1b6f1b01e6d0cdc954c5c8dcbb76a69bac14ae5f45b5bb310fc80a2b0'


def digest(data):
    return sha256(data).hexdigest()


def need(value, message):
    if not value:
        raise ValueError(message)


for path, pin in TOOLS.items():
    need(path.resolve() == path and digest(path.read_bytes()) == pin, 'changed tool ' + str(path))
sys.path.insert(0, str(CLOUD))
import diagnose_hol_knot_arithmetic as runner
import hol_evidence as evidence
import hol_knot_sources as src
import hol_stage2_linux_audit_v1 as audit
from linux_job import GIB, exclusive_json, sha


BEGIN = r"""
open Hol_fast;;
let atom s = string_of_int (String.length s) ^ ":" ^ s;;
let rec encode_ty ty =
  if is_vartype ty then "v" ^ atom (dest_vartype ty)
  else let name,args = dest_type ty in
    "t" ^ atom name ^ "[" ^ String.concat "" (List.map encode_ty args) ^ "]";;
let rec encode_tm tm =
  if is_var tm then let n,t = dest_var tm in "v" ^ atom n ^ encode_ty t
  else if is_const tm then let n,t = dest_const tm in "c" ^ atom n ^ encode_ty t
  else if is_comb tm then let f,x = dest_comb tm in
    "a(" ^ encode_tm f ^ ")(" ^ encode_tm x ^ ")"
  else let v,b = dest_abs tm in "l(" ^ encode_tm v ^ ")(" ^ encode_tm b ^ ")";;
let to_hex s = String.concat "" (List.init (String.length s)
  (fun i -> Printf.sprintf "%02x" (Char.code s.[i])));;
let checked th =
  if hyp th <> [] then failwith "open hypothesis";
  to_hex (encode_tm (concl th));;
let emit_state label =
  let term kind i th =
    Printf.printf "FS_TERM\t%s\t%d\t0\t%d\t%s\n%!" kind i
      (List.length (frees (concl th))) (checked th) in
  Printf.printf "\nFS_BEGIN\t%s\n%!" label;
  List.iteri (term "AXIOM") (axioms ());
  List.iteri (term "DEFINITION") (definitions ());
  List.iteri (term "REWRITE") (basic_rewrites ());
  List.iteri (fun i (n,a) -> Printf.printf "FS_TYPE\t%d\t%s\t%d\n%!"
    i (to_hex n) a) (types ());
  List.iteri (fun i (n,t) -> Printf.printf "FS_CONSTANT\t%d\t%s\t%s\n%!"
    i (to_hex n) (to_hex (encode_ty t))) (constants ());
  Printf.printf "FS_END\t%s\n%!" label;;
let emit_pair label th1 th2 =
  if frees (concl th1) <> [] || frees (concl th2) <> [] then failwith "free variable";
  Printf.printf "\nFS_PAIR\t%s\t%s\t%s\n%!" label (checked th1) (checked th2);;
"""



# Copy the exact reversible generated-type comparator from the draft
# SCAN_ observer into this diagnostic. No observer file is imported.
REPARSE = r'''    let rec match_types left right pairs =
      if is_comb left && is_comb right then (
        let f,x = dest_comb left and g,y = dest_comb right in
        match_types x y (match_types f g pairs))
      else if is_abs left && is_abs right then (
        let x,b = dest_abs left and y,c = dest_abs right in
        match_types b c (match_types x y pairs))
      else if (is_var left && is_var right) || (is_const left && is_const right)
      then type_match (type_of left) (type_of right) pairs
      else failwith ("different parse shape " ^ name) in
    let pairs = List.filter (fun (a,b) -> a <> b) (match_types parsed actual []) in
    let valid tm vars =
      let generated_vars = List.filter generated (type_vars_in_term tm) in
      List.sort compare vars = List.sort_uniq compare generated_vars in
    let source = List.map snd pairs and target = List.map fst pairs in
    if pairs = [] || not (valid parsed source && valid actual target) ||
       List.exists (fun v -> List.mem v target) source
    then failwith ("invalid generated type bijection " ^ name);
    let renamed = inst pairs parsed in
    let reverse = List.map (fun (a,b) -> (b,a)) pairs in
    if not (aconv (inst reverse renamed) parsed && aconv renamed actual)
    then failwith ("non-reversible type renaming " ^ name);
    Printf.printf "SCAN_REPARSE\t%s\t%s\n%!" name (encode parsed);
    renamed in
'''





def scan_body(source):
    """Lift only the four type declarations into the isolated type block.

    The remaining source includes all 134 definitions and five unmodified
    proofs, with each original type witness still bound at its original site.
    """
    matches = list(src.DATATYPE.finditer(source))
    need(len(matches) == 4 and [m[3].split()[0] for m in matches] == ORIGINS['scan'][1], 'scan type order')
    body = source
    reverse = []
    for m in matches:
        after = f'let {m[1]}, {m[2]} = {m[1]}, {m[2]};;'
        need(body.count(m[0]) == 1 and after not in body, 'wrong lifted type site')
        body = body.replace(m[0],after)
        reverse.append((after,m[0]))
    restored = body
    for after,before in reversed(reverse):
        need(restored.count(after) == 1, 'duplicate lift')
        restored = restored.replace(after,before)
    need(restored == source and src.QUOTED.findall(body) == src.QUOTED.findall(source), 'different scan code')
    return body


def scan_observer(source, pins):
    skeleton = src.read(CLOUD / 'hol_knot_audit.ml.in', TOOLS[CLOUD / 'hol_knot_audit.ml.in'],pins).decode()
    a,b = 'let encode tm =', '(* Reparse'
    start = '    match List.filter generated (type_vars_in_term parsed),'
    end = '  if hyp th <> [] || frees actual <> []'
    need(all(skeleton.count(anchor) == 1 for anchor in (a,b,start,end)), 'changed observer template')
    text = skeleton[:skeleton.index(a)] + 'let encode tm = to_hex (encode_tm tm)\n\n' + skeleton[skeleton.index(b):]
    text = text[:text.index(start)] + REPARSE + text[text.index(end):]
    text = text.replace('KNOT_', 'SCAN_')
    fields = dict(EXPECTED=[],ARRAYS=[],DECLARATIONS=[],WITNESSES=[])
    names, declarations, recursive = [],[],{}
    for local,form,quote in src.QUOTED.findall(source):
        name = 'Scan.' + local
        if form.startswith('prove'):
            fields['EXPECTED'].append(f'("{name}", {json.dumps(quote)})')
            fields['ARRAYS'].append(f'[("{name}", {name})]')
            names.append(name)
        else:
            head = ''
            if form.startswith('new_recursive_definition'):
                head = local
                recursive[name] = head
            fields['DECLARATIONS'].append(f'("{name}", "{head}", {json.dumps(quote)}, {name})')
            declarations.append(name)
    for m in src.DATATYPE.finditer(source):
        for local in m.groups()[:2]:
            name = 'Scan.' + local
            fields['WITNESSES'].append(f'("{name}", {name})')
    need(len(names) == 5 and len(declarations) == 134 and len(recursive) == 7
         and len(set(names+declarations)) == 139, 'wrong scan binding inventory')
    for key,rows in fields.items():
        need(text.count('@@'+key+'@@') == 1,'missing observer field')
        text = text.replace('@@'+key+'@@',';\n'.join(rows))
    return text,dict(exports=names,declarations=declarations,recursive=recursive)


def check_scan(lines,trial):
    """Require every originally selected source binding and the full final state."""
    before,after,proofs = check_trace(lines,trial)
    events = [s.split('\t') for s in lines if s.startswith(('SCAN_','FS_'))]
    split = events.index(['FS_END','AFTER'])
    need(all(e[0].startswith('FS_') for e in events[:split]),'premature scan evidence')
    events = events[split+1:]
    start = events.index(['SCAN_STATE','FINAL'])
    data = {key: [] for key in ['TYPE','CONSTANT','TERM']}
    for event in events[start+1:-1]:
        need(event[0].removeprefix('SCAN_') in data, 'wrong final state row')
        data[event[0][5:]].append(event[1:])
    need(events[-1] == ['SCAN_DONE','FINAL'], 'missing final marker')
    final = audit.validate_full_state(data)
    need(final['type_rows'] == after['type_rows'] and final['constant_rows'][134:] == after['constant_rows'],
         'wrong scan type/constant extension')
    for k in ('AXIOM','DEFINITION','REWRITE'):
        audit._same_terms(after['terms'][k],final['terms'][k][134 if k == 'DEFINITION' else 0:],
                          'unexpected ' + k)
    heads = [k[5:] for k in trial['declarations']]
    need([n for n,_ in final['constant_rows'][:134]] == heads[::-1] and
         [r['alpha'][1][2][1] for r in final['terms']['DEFINITION'][:134]] == heads[::-1],
         'different scan declaration order')
    records = events[:start]
    stream = list(reversed(records))

    def take(*keys,n=0):
        row = stream.pop()
        need(row[:len(keys)] == list(keys) and len(row) == len(keys)+n, 'wrong scan event '+str(keys))
        return row[len(keys):]

    def term(raw,free=0):
        return audit._term(raw,final['types'],final['constants'],free)['alpha']

    for table,label in [('exports','EXPORT'),('declarations','DECLARATION')]:
        for name in trial[table]:
            if name in trial['recursive']:
                term(*take('SCAN_HEAD',name,trial['recursive'][name],n=1),free=1)
            if stream and stream[-1][0] == 'SCAN_REPARSE':
                term(*take('SCAN_REPARSE',name,n=1))
            left,right = take('SCAN_'+label,name,'0','0',n=2)
            need(term(left) == term(right),'changed conclusion ' + name)
    for name in trial['witnesses'][:8]:
        take('SCAN_WITNESS',name,'0','0',proofs[name])
    take('SCAN_COMPLETE')
    need(not stream,'unexpected scan events')
    return after, final, records


def prepare():
    pins = {str(p): h for p, h in TOOLS.items()}
    pins[str(Path(__file__).resolve())] = sha(__file__)
    code, targets, witnesses = [BEGIN], [], []
    for unit, (pin, names) in ORIGINS.items():
        source = src.read(src.ROOT / 'hol-light' / (unit + '.ml'), pin, pins).decode()
        matches = [m for m in src.DATATYPE.finditer(source) if m[3].split()[0] in names]
        need([m[3].split()[0] for m in matches] == names, 'datatype inventory ' + unit)
        if unit == 'scan':
            code.append('let () = emit_state "BEFORE";;')
        for name, match in zip(names, matches, strict=True):
            code.append(match[0])
            if unit != 'con_leche':
                targets.append(name)
                witnesses.extend([unit.capitalize() + '.' + k for k in match.groups()[:2]])
                code.append(f'let () = emit_pair "{name}" {match[1]} {match[2]};;')
    code.append('let () = emit_state "AFTER";;')
    need(digest(('\n'.join(code)+'\n').encode()) ==
         '4316ecacd7f40d63c280a103fbec3f940ab16f5438c36576697d8f557011e1e1','different type-only prefix')
    source = src.read(src.ROOT / 'hol-light/scan.ml',ORIGINS['scan'][0],pins).decode()
    observer, inventory = scan_observer(source,pins)
    # Reuse the exact complete-state emitter with a separate protocol prefix.
    emitter = BEGIN[BEGIN.index('let emit_state label'):BEGIN.index('let emit_pair label')]
    emitter = emitter.replace('emit_state','final_state').replace('FS_BEGIN','SCAN_STATE')
    emitter = emitter.replace('FS_END','SCAN_DONE').replace('FS_','SCAN_')
    code.extend(['module Scan = struct',scan_body(source),'end;;',emitter,observer,
                 'let () = final_state "FINAL";;'])
    data = ('\n'.join(code) + '\n').encode()
    need(digest(data) == TRIAL, 'diagnostic source changed ' + digest(data))
    return data, pins, dict(**FLAGS, **inventory, targets=targets, witnesses=witnesses, source_sha256=TRIAL)


def check_trace(lines, trial):
    events = [s.split('\t') for s in lines if s.startswith('FS_')]
    events.reverse()

    def state(label):
        need(events.pop() == ['FS_BEGIN', label], 'missing ' + label)
        keys = ['TERM', 'TYPE', 'CONSTANT']
        data = {key: [] for key in keys}
        for key in keys:
            while events and events[-1][0] == 'FS_' + key:
                data[key].append(events.pop()[1:])
        need(events.pop() == ['FS_END', label], 'incomplete ' + label)
        return audit.validate_full_state(data)

    before = state('BEFORE')
    raws = []
    for name in trial['targets']:
        row = events.pop()
        need(len(row) == 4 and row[:2] == ['FS_PAIR', name], 'wrong witness order')
        raws.extend(row[2:])
    after = state('AFTER')
    need(not events and {'kname', 'kernel_error'} <= before['types'].keys(), 'unexpected events or prerequisites')
    for key in ('type_rows', 'constant_rows'):
        need(after[key][-len(before[key]):] == before[key], 'changed previous ' + key)
    for key in ('AXIOM', 'REWRITE', 'DEFINITION'):
        prior = before['terms'][key]
        actual = after['terms'][key]
        audit._same_terms(prior, actual[-len(prior):] if key == 'DEFINITION' else actual, 'changed ' + key)
    for name in trial['targets']:
        need(name in after['types'] and name not in before['types'], 'missing new type ' + name)
    proofs = dict(zip(trial['witnesses'], raws, strict=True))
    for raw in proofs.values():
        audit._term(raw, after['types'], after['constants'], 0)
    return before, after, proofs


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
    check_scan(lines, trial)
    exclusive_json(build / 'diagnostic.json', dict(**FLAGS, commands=commands, source_sha256=TRIAL,
                   status='isolated datatype and full Scan trace complete, no proof acceptance'))
    print('Isolated six-type and full Scan trace complete. No proof credit. full_port_complete=false')


if __name__ == '__main__':
    need(sys.argv[1:] in ([], ['--build', str(NATIVE / HERE.name), '--execute']), 'unsupported mode')
    sys.setrecursionlimit(10000)
    data, pins, trial = prepare()
    print(json.dumps(dict(**FLAGS,bytes=len(data),source_sha256=TRIAL,targets=trial['targets'],
                          witnesses=trial['witnesses'],declarations=len(trial['declarations']),
                          recursive=len(trial['recursive']),exports=trial['exports'])),flush=True)
    if sys.argv[1:]:
        need(HERE == EVIDENCE / 'hol-rows-1351-1352-focus-v2', 'wrong driver directory')
        execute(data, pins, trial)
