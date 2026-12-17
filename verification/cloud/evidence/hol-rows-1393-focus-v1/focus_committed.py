"""Isolated row 1393 diagnostic, never an accepted proof or replay segment.

The predecessor types are abstract. The operations have signatures only.
No theorem, equation, premise or axiom about those operations is imported.
The original GoodB definition and its theorem must work from scratch.
"""
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
CLOUD = Path.cwd() / 'verification/cloud'
EVIDENCE = CLOUD / 'evidence'
NATIVE = CLOUD.parents[2] / '.proof-native'
BASE = EVIDENCE / 'hol-rows-1351-1352-focus-v2/focus_scan.py'
TOOLS = {
    BASE: '9844afa9eb3e60fb478525f8bc412008e577b3cd10d594ce74d52109d17d8ad7',
    CLOUD/'hol_stage2_inductives.py': 'bb7b5f48d7cbef80825923980f694878a33ba2fa2897a5e8c49eba7f4f0f5fe0',
    HERE/'focus_model.py': '469aca3191b370d407c665a7e1bd4311b2844e50e6e304ee4dca64a536c6bab2',
    HERE/'focus_staging.py': '480d4fb3b0b0df5f00d4c147c5f4ba0f35bf0705583b4d7f0ef2090e87a2cfe9',
    HERE/'monitor.py': '2c03d145515d46912295714c3d68c83b1f4efd6306b20ff89f8e63f18fdbb890',
}
TRIAL = 'e4a9c48bfd86decf6daa9f2122462ee207f321f2266db94a7a63cfa9cdb4903d'
FLAGS = dict(proof_acceptance=False, full_port_complete=False, registry_credit=0,
             accepted_units=0, diagnostic_only=True, uninterpreted_signature=True)
REJECTION = 'new_definition: Type variables not reflected in constant'
GOOD, SUCCESS = 'SOURCE_ACTUAL_CACHED_GOOD_B', 'SOURCE_ACTUAL_CACHED_GOOD_B_SUCCESS'


def need(value, message):
    if not value:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


for path,pin in TOOLS.items():
    need(path.resolve(strict=True) == path and digest(path.read_bytes()) == pin, 'changed tool ' + str(path))
spec = importlib.util.spec_from_file_location('_focus_scan',BASE)
base = importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)
sys.path.insert(0,str(HERE))
import focus_model as model
import focus_staging as stage
from linux_job import GIB, exclusive_json, sha
from hol_stage2_linux_audit_v1 import Decoder, _alpha, _same_terms, _term, validate_full_state

src, runner, evidence = base.src, base.runner, base.evidence
RUNNER_SHA, toolchain = base.RUNNER_SHA, base.toolchain
PREFIX = 'FC1393_'
BEGIN = base.BEGIN[:base.BEGIN.index('let emit_pair label')].replace('FS_',PREFIX)
BEGIN += r'''
let () = print_endline "FC1393_MODE\tSIGNATURE_ONLY\t0\t0\t0";;
let witness label th =
  if frees(concl th) <> [] then failwith ("free witness " ^ label);
  Printf.printf "\nFC1393_WITNESS\t%s\t0\t0\t%s\n%!" label (checked th);;
let prior_relations = !the_inductive_definitions;;
let () = emit_state "BEFORE";;
'''

# The original declaration is deliberately attempted in its own failure
# boundary before any normalization. Any other exception, unexpected
# success or mutation is fatal to the diagnostic.
ATTEMPT = r'''
let () =
  let before = (types(),constants(),axioms(),definitions(),basic_rewrites()) in
  let snapshot = !the_inductive_definitions in
  if snapshot != prior_relations || length(frees diagnostic_clauses) <> 1 ||
     length(type_vars_in_term diagnostic_clauses) <> 1
  then failwith "unexpected original schema";
  Printf.printf "\nFC1393_OPEN\t%s\n%!" (to_hex(encode_tm diagnostic_clauses));
  let () =
    try
      let _ = new_inductive_definition diagnostic_clauses in
      failwith "original commitment unexpectedly registered"
    with Failure msg when msg = "new_definition: Type variables not reflected in constant" ->
      Printf.printf "\nFC1393_REJECTED\t%s\n%!" msg in
  if snapshot != !the_inductive_definitions ||
     before <> (types(),constants(),axioms(),definitions(),basic_rewrites())
  then failwith "rejected definition changed the kernel";
  print_endline "FC1393_UNCHANGED";;
'''
REGISTRY = r'''
let () =
  match !the_inductive_definitions with
  | (rules,induct,cases)::tail when tail == prior_relations ->
      witness "registered_rules" rules;
      witness "registered_induct" induct;
      witness "registered_cases" cases
  | _ -> failwith "wrong inductive extension";;
'''


def witness(name):
    return f'let () = witness "{name}" {name};;'


def signature():
    def ml(ty):
        need(ty[0] == 'con', 'polymorphic predecessor operation')
        return 'mk_type("' + ty[1] + '",[' + ';'.join(map(ml,ty[2])) + '])'
    lines = [f'let () = new_type("{name}",0);;' for name in model.ABSTRACT]
    lines.extend(f'let () = new_constant("{name}",{ml(ty)});;' for name,ty in model.OPERATIONS.items())
    return '\n'.join(lines)


def assemble(pins):
    data = src.read(src.ROOT / 'hol-light/source_actual_cached_committed_trace.ml',
                    stage.ORIGINAL[1393],pins)
    staged = stage.diagnostic(data)
    need(stage.restore(staged) == data,'wrong input inversion')
    original, adapted = data.decode(), staged.decode()
    declaration = original[original.index('let '+GOOD+' ='):original.index('let SOURCE_ACTUAL_CACHED_GOOD_COMMIT =')]
    names = stage.ORIGINAL_NAMES + stage.CLOSED_NAMES + [stage.EQUIV]
    start = 'let ' + names[0] + ','
    stop = 'let ' + stage.NAMES[0] + ' ='
    clauses = original[original.index(start):original.index(stop)]
    _,quote = clauses.split(' = new_inductive_definition\n')
    need(digest(quote.strip().removeprefix('\x60').removesuffix('\x60;;').encode()) ==
         '75c8dc4c53b788a2940439af65f6ae4895c8fabea4b9aa9ccfde4ec8269fa231',
         'changed induction clause quotation')
    declaration_quote = re.search(r'\x60([^\x60]*)\x60',declaration)[1]
    reparse = ('let () = let q = parse_term ' + json.dumps(declaration_quote) + ' in '
               'Printf.printf "\\nFC1393_GOOD_QUOTE\\t%s\\n%!" '
               '(to_hex(encode_tm(list_mk_forall(frees q,q))));;')
    code = [BEGIN,signature(),declaration,witness(GOOD),reparse,witness(SUCCESS),
            'let diagnostic_clauses =\n'+quote,ATTEMPT,adapted[adapted.index(start):adapted.index(stop)],
            REGISTRY,*(witness(n) for n in names)]
    for name,following in zip(stage.NAMES,[stage.NAMES[1],'SOURCE_ACTUAL_CACHED_COMMITTED_SERIAL'],strict=True):
        first = adapted.index('let '+name+' =')
        next_site = adapted.index('let '+following+' =')
        code.extend([adapted[first:next_site],witness(name)])
    code.extend(['let () = emit_state "AFTER";;', 'let () = print_endline "FC1393_DONE\\tNO_CREDIT";;'])
    result = ('\n'.join(code)+'\n').encode()
    need(result.count(b'new_type(') == 10 and result.count(b'new_constant(') == 7 and
         result.count(b' = prove') == 3 and result.count(b' = new_definition') == 1 and
         result.count(b'new_inductive_definition') == 2 and result.count(stage.LAND) == 2 and
         not re.search(rb'\b(?:new_axiom|mk_thm|new_specification|new_basic_definition|Dynlink)\b',result),
         'unexpected signature, proof or primitive')
    return result


def manifest():
    return dict(**FLAGS,source_sha256=TRIAL,original_sha256=stage.ORIGINAL[1393],
                isolated_definition=model.GOOD, attempted_predicate=model.HEAD,
                abstract_types=list(model.ABSTRACT), operations=list(model.OPERATIONS),
                signature_sha256=digest(signature().encode()), expected_rejection=REJECTION,
                witnesses=[GOOD,SUCCESS,*stage.ORIGINAL_NAMES,*stage.CLOSED_NAMES,stage.EQUIV,*stage.NAMES])


def prepare():
    pins = {str(p):h for p,h in {**base.TOOLS,**TOOLS}.items()}
    pins[str(Path(__file__).resolve())] = sha(__file__)
    data = assemble(pins)
    need(digest(data) == TRIAL, 'different diagnostic bytes ' + digest(data))
    return data,pins,manifest()


def check_good(state, raw, quotation, primitive):
    """Compare an independent reparse to the full-scheme equation and its body."""
    actual = _term(raw,state['types'],state['constants'],0)['alpha']
    parsed = _term(quotation,state['types'],state['constants'],0)['alpha']
    model.match_schema(actual,parsed)
    decoder = Decoder(bytes.fromhex(raw),state['types'],state['constants'])
    _,_,tree = decoder.term()
    decoder.finish()
    args = []
    while tree[0] == 'a' and tree[1][:2] == ('c','!') and tree[2][0] == 'l':
        args.append(tree[2][1])
        tree = tree[2][2]
    need(len(args) == 6 and len(set(args)) == 6 and tree[0] == tree[1][0] == 'a'
         and tree[1][1][:2] == ('c','='), 'wrong GoodB quantifiers')
    constant = ('c',model.GOOD,state['constants'][model.GOOD])
    # GEN_ALL follows frees of the whole equation, whereas the kernel
    # abstracts the right side in the left-hand application's order.
    head, parameters = tree[1][2], []
    while head[0] == 'a':
        parameters.append(head[2])
        head = head[1]
    parameters.reverse()
    need(head == constant and len(parameters) == len(args) and set(parameters) == set(args)
         and primitive == _alpha(model._bind(None,parameters,tree[2])), 'different GoodB equation or body')


def check_trace(lines,trial):
    need(trial == manifest() and json.dumps(trial,sort_keys=True) == json.dumps(manifest(),sort_keys=True),
         'diagnostic scope, flags or manifest changed')
    need(not any(any(marker in line for marker in ('Fatal error:', 'Exception:', 'Error in included file',
             'DYNAMIC RESTORE STAGE2', 'COMMITTED_BEGIN', 'COMMITTED_REGISTER', 'COMMITTED_COMPLETE'))
             for line in lines), 'proof replay or failure marker in isolated run')
    events = [line.split('\t') for line in lines if line.startswith(PREFIX)]
    events.reverse()

    def take(kind,*keys,extra=0):
        need(events, 'incomplete diagnostic stream')
        row = events.pop()
        need(row[:1+len(keys)] == [PREFIX+kind,*keys] and len(row) == 1+len(keys)+extra,
             'wrong diagnostic event ' + kind)
        return row[1+len(keys):]

    def state(label):
        take('BEGIN',label)
        data = {k:[] for k in ('TERM','TYPE','CONSTANT')}
        for k in data:
            while events and events[-1][0] == PREFIX+k:
                data[k].append(events.pop()[1:])
        take('END',label)
        return validate_full_state(data)

    def proof(name):
        return take('WITNESS',name,'0','0',extra=1)[0]

    take('MODE','SIGNATURE_ONLY','0','0','0')
    old = state('BEFORE')
    good = proof(GOOD)
    quote, = take('GOOD_QUOTE',extra=1)
    success = proof(SUCCESS)
    opened, = take('OPEN',extra=1)
    take('REJECTED',REJECTION)
    take('UNCHANGED')
    registered = [proof('registered_' + n) for n in ('rules','induct','cases')]
    original = list(map(proof,stage.ORIGINAL_NAMES))
    normalized = list(map(proof,stage.CLOSED_NAMES))
    bridge = proof(stage.EQUIV)
    zero,step = map(proof,stage.NAMES)
    new = state('AFTER')
    take('DONE','NO_CREDIT')
    need(not events and normalized == registered, 'extra events or wrong registered triple')
    for key in ('AXIOM','REWRITE'):
        _same_terms(old['terms'][key],new['terms'][key],'different '+key)
    _same_terms(old['terms']['DEFINITION'],new['terms']['DEFINITION'][2:],'unexpected additional definitions')
    need(new['type_rows'] == [(name,0) for name in reversed(model.ABSTRACT)] + old['type_rows'],
         'different abstract signature types')
    constants = [*model.OPERATIONS.items(),(model.GOOD,new['constants'][model.GOOD]),
                 (model.HEAD,model.HEAD_TYPE)]
    need(new['constant_rows'] == constants[::-1] + old['constant_rows'], 'unexpected signature operations')
    rhs = {}
    for record,name in zip(new['terms']['DEFINITION'][:2],[model.HEAD,model.GOOD],strict=True):
        tree = record['alpha']
        need(record['free_variables'] == 0 and tree[0] == tree[1][0] == 'a' and tree[1][1][:2] == ('c','=')
             and tree[1][2] == ('c',name,new['constants'][name]), 'unexpected primitive head')
        rhs[name] = tree[2]
    model.check_registered(new,rhs,registered,normalized=True)
    check_good(new,good,quote,rhs[model.GOOD])
    model.check_surface(new,[success,zero,step])
    model.check_bridge(new,original,bridge)

    def closed(term):
        if not isinstance(term,tuple):
            return term
        need(term[:2] != ('c',model.HEAD), 'premature committed constant')
        if term[:1] == ('free',):
            need(term == ('free',model.HEAD,model.HEAD_TYPE), 'wrong original predicate head')
            return ('c',model.HEAD,model.HEAD_TYPE)
        return tuple(closed(x) for x in term)

    raw = _term(opened,new['types'],new['constants'],1)['alpha']
    formed = [_term(t,new['types'],new['constants'],0)['alpha'] for t in [*original,bridge]]
    model.match_schema(formed[0],closed(raw))
    names = [model.generated(t) for t in formed]
    need(all(n == names[0] and len(n) == 1 for n in names)
         and len(model.generated(raw)) == 1 and names[0] != model.generated(raw),
         'different type-variable identity across recovered witnesses or original parse')
    return dict(**FLAGS, kernel_definitions=2, untrusted_predecessor_equations=0, extra_axioms=0,
                raw_rejection=REJECTION, original_witnesses=3, normalized_witnesses=3,
                bridge_witnesses=1, computed_goodB=True, elimination_theorems=2)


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
    summary = check_trace(lines,trial)
    exclusive_json(build / 'diagnostic.json',dict(**summary,commands=commands,source_sha256=TRIAL,
                   status='isolated uninterpreted signature diagnostic only'))
    print('Isolated signature checks complete. Zero proof or registry credit. full_port_complete=false')


if __name__ == '__main__':
    need(sys.argv[1:] in ([], ['--build', str(NATIVE/HERE.name), '--execute']), 'unsupported mode')
    sys.setrecursionlimit(10000)
    data,pins,trial = prepare()
    print(json.dumps(dict(**trial,bytes=len(data))),flush=True)
    if sys.argv[1:]:
        need(HERE == EVIDENCE / 'hol-rows-1393-focus-v1','wrong driver directory')
        execute(data,pins,trial)
