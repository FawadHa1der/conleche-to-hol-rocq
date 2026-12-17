"""Bounded isolated diagnostic of the preparation projections, prelude and nine arithmetic sites.

The selected Con_leche type declarations, prepared datatype and projections,
generated prelude, and the arithmetic support file are copied verbatim. The
arithmetic subgoals exercise the local proof rules using quantified formulas.
This smoke test provides neither registry credit nor proof acceptance.
"""
import re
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
    CLOUD / 'check_hol_stage2_delta.py': 'efc99182c9c83a92d7cf11a37e2b3271a9407fda93a05f8b8098e5c4b1704a2c',
    CLOUD / 'check_hol_stage3_delta.py': '6dd3f186ad88e25398ebf28d4cad9022a7e49c6514720c19e64c097d73ad8e5e',
    CLOUD / 'hol_knot_abbrevs.py': '6205173c406787020c6f4ca5cef18baf00e52d391717e093ccf46600b79de681',
    CLOUD / 'hol_knot_after_sources.py': '5e89ee13fe5e62710c2a8e994838b464164afac555fda3cfdd0f2f4e6221e18c',
    CLOUD / 'hol_knot_audit.py': 'f2190094cb82e251c0efa89eb5e70e277758e27c8632d2004c49061b46e57c1a',
    CLOUD / 'hol_knot_bytes_prepared.py': '35ce9c9e34f7cc498ad9cb099c3f920ce13296d3233a4ef4b97eeadbddf2421d',
    CLOUD / 'hol_knot_bytes_types.py': 'e57284ced559957e72a58dbcd94952ac13c0f985a9a2ce651b90ee1a6c2ecc2d',
    CLOUD / 'hol_knot_inductive_sources.py': 'f4a7bc8c8b20d419de96dadc0f4f02f668910cc0cdc49d035cf2020088389b14',
    CLOUD / 'hol_knot_prelude.py': '8ccff221e3e45e3f33b4e7001141e1360a16422f824ee48088500aa36de289ba',
    CLOUD / 'hol_knot_scan_types.py': '530ca214e3ac76e3c2b81a3aa9e80ac80cdafdfab281a21f5e035d9fcec76e74',
    CLOUD / 'hol_knot_tail_sources.py': 'b63e7a8c2843f17c8086c269a5dbe159f78bf2849cd4c2b80c984224bb7520ba',
    CLOUD / 'hol_knot_types.py': 'ea4d2b60c27ab5425014e1e44798e550675d1e8c1af9d947804b77885dd7788c',
    CLOUD / 'hol_stage2_fresh_types.py': '27119ef79e51424cca2fe823d5a3d31d1a1762929d683d352aea0aafb2d6c309',
    CLOUD / 'hol_stage2_inductives.py': 'bb7b5f48d7cbef80825923980f694878a33ba2fa2897a5e8c49eba7f4f0f5fe0',
    CLOUD / 'hol_stage2_linux_runtime_contract_v1.py': 'b1dfcb1ed454c135df6362851b354b48ef462a88f58214da18a86608ed526dc3',
    CLOUD / 'hol_stage2_linux_source_v1.py': '38ac8e3c8dee3bd6a4f440d831a9df2bdfd5ac8c626238fa5a54a1fec7192a5f',
    CLOUD / 'replay_hol_stage2.py': '7f7256b799b4c0319e8c2f4580bc757daf33e16eea359b38d13766ce71b31af3',
    CLOUD / 'replay_hol_stage3.py': 'b0b9697ebee5a8ad02cb60acbb01bb59d553d95cfc5c3e74ec1d8eadc19d9db7',
    CLOUD / 'hol_knot_bytes_arithmetic.ml': '56f086c7f7b845fe5cac4d721aea95aa50fb11e96422b69715ce11350bbfffc9',
    HERE / 'monitor.py': 'aecb0cf9734cddd42a90d6f72bf93384942852f5db6b575d3ba7c324dd54c77b',
}
ARITHMETIC = 'hol_knot_bytes_arithmetic.ml'
ORIGINS = {
    'con_leche': 'b9cd76866cb87125cc2963cae26b5365e8829ddc354e8705e63b73fb490e6258',
    'source_preparation': 'f04d30b00c15dbd69b31a0b15f5d91fe3e0d7cb52790aeedc2745cac9e73f0af',
    'source_prelude_bytes': 'f115ce4a4ed1d2f1505cf692fb58c417a7c717b6639a959f9084d070b428bbe4',
    'source_indexed_native_congruence': '56e1f6f300c80593fe42c0c5602893160ffcb0ebf61fd46582223cd8cf04382a',
    'source_indexed_frozen_slots': '9588c6c7a185fadebcf11a93f4117a389abac08a11af487d5cff59b6223e6140',
    'source_indexed_frozen_commit': '9f923e678055c6b15c1d4e9ec8677b655ca2f6c93e602ed4afedc02b072eace9',
}
PREREQ = ['kname','klevel','kliteral','kexpr','constant_val','reducibility_hint',
          'basis_kind','quot_kind','rec_fire','rec_rule','ind_caps','constant_info','kdeclaration']
FLAGS = dict(proof_acceptance=False,full_port_complete=False,registry_credit=0)
TRIAL = '7829b299992d7c4a8ce326b21407c5c7ba70cb25c5ba708db8b7a71cc2cdeb57'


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
import hol_knot_bytes_prepared as prepared
import hol_knot_bytes_types as types
import hol_knot_prelude as prelude
import hol_knot_tail_sources as tail
from check_hol_stage2_delta import check_declaration
from hol_knot_types import _definitions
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
module Native_foundation_export_audit = struct
  let native_export_atom = atom
  let native_export_type = encode_ty
  let native_export_term = encode_tm
  let native_export_hex = to_hex
end;;
let checked th =
  if hyp th <> [] then failwith "open hypothesis";
  let x = concl th in
  let rec write b tm =
    if is_comb tm || is_abs tm then (
      let f,y = if is_comb tm then dest_comb tm else dest_abs tm in
      Buffer.add_string b (if is_comb tm then "a(" else "l(");
      write b f;
      Buffer.add_string b ")(";
      write b y;
      Buffer.add_char b ')')
    else Buffer.add_string b (encode_tm tm) in
  let b = Buffer.create 4096 in
  write b x;
  let digits = "0123456789abcdef" in
  String.init (2 * Buffer.length b)
    (fun i -> let k = Char.code (Buffer.nth b (i / 2)) in
      digits.[if i mod 2 = 0 then k lsr 4 else k land 15]);;
let emit_state label =
  let term kind i th =
    Printf.printf "FB_TERM\t%s\t%d\t0\t%d\t%s\n%!" kind i
      (List.length (frees (concl th))) (checked th) in
  Printf.printf "\nFB_BEGIN\t%s\n%!" label;
  List.iteri (term "AXIOM") (axioms ());
  List.iteri (term "DEFINITION") (definitions ());
  List.iteri (term "REWRITE") (basic_rewrites ());
  List.iteri (fun i (n,a) -> Printf.printf "FB_TYPE\t%d\t%s\t%d\n%!"
    i (to_hex n) a) (types ());
  List.iteri (fun i (n,t) -> Printf.printf "FB_CONSTANT\t%d\t%s\t%s\n%!"
    i (to_hex n) (to_hex (encode_ty t))) (constants ());
  Printf.printf "FB_END\t%s\n%!" label;;
"""


SITES = {
    'source_indexed_native_congruence': (29,),
    'source_indexed_frozen_slots': (71,85,115,120,124,129),
    'source_indexed_frozen_commit': (66,73),
}

# Model the local arithmetic goals after the source rewrites. The first
# two calls use the actual quoted expressions. The others use fresh,
# universally quantified parameters and prove all premises by discharge.
STEPS = [
    ('1381.29', '!c v k. c<v ==> c<v+k', 'REPEAT GEN_TAC THEN ACCEPT_TAC(ARITH_RULE `c<v ==> c<v+k`)'),
    ('1390.71', '!v. v<v+1', 'GEN_TAC THEN ACCEPT_TAC(ARITH_RULE `v<v+1`)'),
    ('1390.85', '!c v. ~(c=v) ==> (c<v+1 <=> c<v)', 'REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_ARITH_TAC'),
    ('1390.115', '!v n. v<v+SUC n', 'REPEAT GEN_TAC THEN ARITH_TAC'),
    ('1390.120', r'!v c n. v+1<=c /\ c<(v+1)+n ==> v<=c /\ c<v+SUC n',
     'REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_ARITH_TAC'),
    ('1390.124', r'!v c p q. p /\ v<=c /\ c<v+0 ==> q', 'ARITH_TAC'),
    ('1390.129', r'!v c n. v<=c /\ c<v+SUC n /\ ~(c=v) ==> v+1<=c /\ c<(v+1)+n',
     'REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_ARITH_TAC'),
    ('1391.66', r'!v c n. v<=c /\ c<v+n ==> ~(c<v) /\ c<v+n',
     'REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_ARITH_TAC'),
    ('1391.73', r'!v c n. ~(v<=c /\ c<v+n) ==> (c<v+n <=> c<v)',
     'REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_ARITH_TAC'),
]


def observer(declarations,ty,pins):
    text = src.read(CLOUD/'hol_knot_audit.ml.in',TOOLS[CLOUD/'hol_knot_audit.ml.in'],pins).decode()
    fields = dict(EXPECTED=[],ARRAYS=[],DECLARATIONS=[],WITNESSES=[])
    for row in declarations:
        label = row['name']
        fields['DECLARATIONS'].append(
            f'("{label}", "{row["head"]}", {json.dumps(row["quotation"])}, {label})')
    for name in ty['witnesses']:
        fields['WITNESSES'].append(f'("{name}", {name})')
    for key,values in fields.items():
        token = '@@'+key+'@@'
        need(text.count(token) == 1, 'wrong observer token')
        text = text.replace(token,';\n'.join(values))
    text = prepared.instrument(text.replace('KNOT_','BYTES_'),
                               dict(expected_exact_declaration_bindings=declarations))
    return prelude.observer().decode() + text


def prepare():
    pins = {str(p):h for p,h in TOOLS.items()}
    pins[str(Path(__file__).resolve())] = sha(__file__)
    files = {key:src.read(src.ROOT/'hol-light'/(key+'.ml'),pin,pins) for key,pin in ORIGINS.items()}
    rows = json.loads(src.read(src.PLAN,src.PLAN_SHA256,pins))['ordered_units']
    for i,(key,pin) in zip((1367,1368,1381,1390,1391),list(ORIGINS.items())[1:],strict=True):
        unit = rows[i-1]
        need(unit['order'] == i and unit['unit'] == key.capitalize() and unit['host_source_sha256'] == pin
             and unit['host_source'].endswith('/hol-light/'+key+'.ml'), 'source origin mismatch')
    source = files['source_preparation']
    entries = tail.bindings(rows[1366], *src.source_text(source,prepared.UNIT))
    ty, = entries[2]
    declarations = [e for e in entries[1] if e['name'] in prepared.SPECS]
    need([e['name'] for e in declarations] == list(prepared.SPECS), 'incorrect projection inventory')
    start = source.index(b'let source_prepared_INDUCT,')
    stop = source.index(b'let SOURCE_PREPARE_D =')
    prepared_block = source[start:stop].decode()
    need(prepared_block.count('define_type') == 1 and prepared_block.count('new_recursive_definition') == 3,
         'incorrect projection block')
    raw = files['source_prelude_bytes']
    generated = prelude.source_bindings(raw,src.read(prelude.PIN,tail.PRELUDE,pins))
    prereqs = [m for m in src.DATATYPE.finditer(files['con_leche'].decode()) if m[3].split()[0] in PREREQ]
    need([m[3].split()[0] for m in prereqs] == PREREQ,'wrong prerequisite declarations')
    code = [BEGIN,'module Con_leche = struct',*(m[0] for m in prereqs),'end;;',
            'let () = emit_state "BEFORE";;', 'module Source_preparation = struct',
            prepared_block,'end;;','module Source_prelude_bytes = struct',raw.decode(),'end;;',
            observer(declarations,ty,pins),';;', 'let () = emit_state "AFTER";;']
    for unit,numbers in SITES.items():
        lines = files[unit].decode().splitlines()
        need(tuple(i+1 for i,line in enumerate(lines) if re.search(r'\b(ARITH_RULE|(?:ASM_)?ARITH_TAC)\b',line))
             == numbers,'arithmetic site mismatch')
    need(len(STEPS) == 9 and [int(k.split('.')[1]) for k,_,_ in STEPS] ==
         [n for values in SITES.values() for n in values], 'wrong arithmetic sequence')
    code.append('let () = print_endline "FOCUS_ARITH_BEGIN";;')
    code.append(src.read(CLOUD/ARITHMETIC,TOOLS[CLOUD/ARITHMETIC],pins).decode())
    for key,quote,tactic in STEPS:
        code.append('let () =\n'
                    f'  let th = prove (`{quote}`, {tactic}) in\n'
                    f'  if frees(concl th) <> [] || not (aconv (concl th) (parse_term {json.dumps(quote)}))\n'
                    f'  then failwith "open arithmetic fact {key}";\n'
                    f'  Printf.printf "\\nFOCUS_ARITH\\t{key}\\t%s\\n%!" (checked th);;')
    code.append('let () = print_endline "FOCUS_COMPLETE";;')
    data = ('\n'.join(code)+'\n').encode()
    need(digest(data) == TRIAL,'diagnostic source changed '+digest(data))
    return data,pins,dict(**FLAGS,prerequisites=PREREQ,source_sha256=TRIAL,
        prepared=ty,projections=declarations,prelude=generated,arithmetic=[k for k,_,_ in STEPS])


def arithmetic():
    """Expected closed formulas as typed HOL terms independent of the quotations."""
    from hol_stage2_inductives import _app, _all, _eq, _fun, _implies, _join
    boolean,num = audit.BOOL,prelude.NUM
    def atom(name,ty,*args):
        return _app(('c',name,ty),*args)
    def lt(x,y):
        return atom('<',_fun(num,num,boolean),x,y)
    def le(x,y):
        return atom('<=',_fun(num,num,boolean),x,y)
    def add(x,y):
        return atom('+',_fun(num,num,num),x,y)
    def neg(x):
        return atom('~',_fun(boolean,boolean),x)
    def both(*args):
        return _join('/\\',*args)
    c,v,n,k = [('v',key,num) for key in ('c','v','n','k')]
    p,q = [('v',key,boolean) for key in ('p','q')]
    step = add(v,prelude.numeral(1))
    later = add(v,atom('SUC',_fun(num,num),n))
    neq = neg(_eq(num,c,v))
    strict = both(le(step,c),lt(c,add(step,n)))
    broad = both(le(v,c),lt(c,later))
    bounds = both(le(v,c),lt(c,add(v,n)))
    return [
        _all([c,v,k],_implies(lt(c,v),lt(c,add(v,k)))),
        _all([v],lt(v,step)),
        _all([c,v],_implies(neq,_eq(boolean,lt(c,step),lt(c,v)))),
        _all([v,n],lt(v,later)),
        _all([v,c,n],_implies(strict,broad)),
        _all([v,c,p,q],_implies(both(p,le(v,c),lt(c,add(v,prelude.numeral(0)))),q)),
        _all([v,c,n],_implies(both(le(v,c),lt(c,later),neq),strict)),
        _all([v,c,n],_implies(bounds,both(neg(lt(c,v)),lt(c,add(v,n))))),
        _all([v,c,n],_implies(neg(bounds),_eq(boolean,lt(c,add(v,n)),lt(c,v)))),
    ]


def check_trace(lines,trial):
    rows = [line.split('\t') for line in lines if line.startswith(('FB_','BYTES_','HBYTES_','FOCUS_'))]
    pos = 0

    def take(*prefix,n=0):
        nonlocal pos
        need(pos < len(rows) and rows[pos][:len(prefix)] == list(prefix)
             and len(rows[pos]) == len(prefix)+n,'wrong event '+str(prefix))
        pos += 1
        return rows[pos-1][len(prefix):]

    def state(label):
        nonlocal pos
        take('FB_BEGIN',label)
        data = {key:[] for key in ('TERM','TYPE','CONSTANT')}
        for key in data:
            while pos < len(rows) and rows[pos][0] == 'FB_'+key:
                data[key].append(rows[pos][1:])
                pos += 1
        take('FB_END',label)
        return audit.validate_full_state(data)

    before = state('BEFORE')
    need(set(PREREQ) <= before['types'].keys(),'missing prerequisites')
    raw = rows[pos:pos+2]
    pos += 2
    projection_rows = rows[pos:pos+9]
    pos += 9
    ty = trial['prepared']
    witnesses = {key:take('BYTES_WITNESS',key,'0','0',n=1)[0] for key in ty['witnesses']}
    take('BYTES_COMPLETE')
    after = state('AFTER')
    need(types._extension(before,after,'type_rows') == [('source_prepared',0)],'wrong datatype delta')
    for key in ('AXIOM','REWRITE'):
        audit._same_terms(before['terms'][key],after['terms'][key],'changed '+key)
    primitive = after['terms']['DEFINITION']
    audit._same_terms(before['terms']['DEFINITION'],primitive[7:],'changed earlier definitions')
    rhs = _definitions(primitive[:7],after['constants'])
    _,_,spec,clauses = types.SPECS['source_prepared']
    created,defined,links = types.simple(ty,clauses,spec,after,rhs,witnesses)
    heads = [entry['head'] for entry in trial['projections']]+[prelude.LINES,prelude.CHUNKS]
    need([n for n,_ in types._extension(before,after,'constant_rows')] == (created+heads)[::-1]
         and list(rhs) == (defined+heads)[::-1], 'unexpected kernel registration order')
    events,closures = prepared.verify(projection_rows,after)
    for i,row in enumerate(trial['projections']):
        check_declaration(row['head'],row['kind'],events[2*i+1][5],rhs[row['head']],after)
    table = prelude.check_declarations(after,primitive[:2],prelude.observations(after,raw),prelude.PIN.read_bytes())
    take('FOCUS_ARITH_BEGIN')
    results = {}
    for key,expected in zip(trial['arithmetic'],arithmetic(),strict=True):
        proof, = take('FOCUS_ARITH',key,n=1)
        theorem = audit._term(proof,after['types'],after['constants'],0)
        need(theorem['alpha'] == audit._alpha(expected),'unexpected arithmetic proposition '+key)
        results[key] = theorem['sha256']
    take('FOCUS_COMPLETE')
    need(pos == len(rows),'extra diagnostic records')
    return dict(**FLAGS,source_sha256=TRIAL,constructor_links=links,prelude=table,
                closures=[r['parameters'] for r in closures],arithmetic=results,
                new_constants=len(created+heads),new_definitions=len(rhs),type_witnesses=len(witnesses))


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
    report = check_trace(lines, trial)
    exclusive_json(build / 'diagnostic.json', dict(**report, commands=commands,
                   status='isolated projections, prelude and arithmetic trace complete, no proof acceptance'))
    print('Isolated projection, prelude and arithmetic trace complete. No proof credit. full_port_complete=false')


if __name__ == '__main__':
    need(sys.argv[1:] in ([], ['--build', str(NATIVE / HERE.name), '--execute']), 'unsupported mode')
    sys.setrecursionlimit(10000)
    data, pins, trial = prepare()
    print(json.dumps(dict(**FLAGS,bytes=len(data),source_sha256=TRIAL,
                          prerequisites=len(PREREQ),type_witnesses=len(trial['prepared']['witnesses']),
                          projections=len(trial['projections']),generated=len(trial['prelude']),
                          arithmetic=trial['arithmetic'])),flush=True)
    if sys.argv[1:]:
        need(HERE == EVIDENCE / 'hol-rows-1367-1368-focus-v1', 'wrong driver directory')
        execute(data, pins, trial)
