"""Three direct projections with free ds, n, moved in their original clauses.

The variable repeated on the right is last in HOL Light's frees order. The
new_specification predicate quantifies in this order. The named theorem
reopens those variables. Check both forms without changing any source.
"""
from hashlib import sha256
from hol_knot_bytes_types import PREPARED
from hol_stage2_inductives import _all, _app, _eq, _fun, _type
from hol_stage2_linux_audit_v1 import _alpha, _term, require

UNIT = 'Source_preparation'
SPECS = {
    UNIT+'.SOURCE_PREPARED_DECLS': ('source_preparedDecls',0,
        'b9ca72dbab433c92d44298bda068f22a1777dfe70df344af0c7ec85d6fac9f5e'),
    UNIT+'.SOURCE_PREPARED_SYNTH': ('source_preparedSynth',1,
        '35760928f97d526b675741e5237258621c1f108488f8c8abd8d7f289f66399f0'),
    UNIT+'.SOURCE_PREPARED_HOISTED': ('source_preparedHoisted',2,
        '43645f51f921cbdf4933d58837a05fff7c00aaadddbaddd32b5a293ab207c261'),
}
SUPPORT = r'''let close_prepared name head quote th =
  if is_hidden head || hyp th <> [] then failwith "bad projection head";
  let opened = Fun.protect ~finally:(fun () -> unhide_constant head)
    (fun () -> hide_constant head; parse_term quote) in
  let v = match List.filter (fun x -> fst (dest_var x) = head) (frees opened) with
    | [v] -> v | _ -> failwith "missing projection head" in
  let vars = subtract (frees opened) [v] in
  let c = mk_mconst (head,type_of v) in
  let raw = vsubst [c,v] opened and public = concl th in
  let closed = GENL vars th in
  let generalized = list_mk_forall (vars,raw) in
  let only_head = list_mk_forall (vars,opened) in
  if is_hidden head || List.length vars <> 3 || frees raw <> vars ||
     frees public <> vars || frees only_head <> [v] ||
     not (aconv opened (subst [v,c] raw)) ||
     not (aconv generalized (vsubst [c,v] only_head)) ||
     not (aconv raw public && aconv (concl closed) generalized) ||
     not (aconv public (concl (SPECL vars closed)))
  then failwith "non-reversible projection closure";
  Printf.printf "BYTES_PREPARED\t%s\t%s\t%s\n%!" name (encode opened) (encode public);
  Printf.printf "BYTES_HEAD\t%s\t%s\t%s\n%!" name head (encode only_head);
  check "DECLARATION" name generalized closed

'''


def instrument(text,plan):
    entries = [row for row in plan['expected_exact_declaration_bindings']
               if row['name'] in SPECS or row['head'] in {v[0] for v in SPECS.values()}]
    require([row['name'] for row in entries] == list(SPECS),'wrong prepared declarations')
    for row in entries:
        head,_,digest = SPECS[row['name']]
        require(row['unit'] == UNIT and row['head'] == head and row['kind'] == 'new_recursive_definition'
                and sha256(row['quotation'].encode()).hexdigest() == row['quotation_sha256'] == digest,
                'different prepared source ' + head)
    start = 'let expected_exports = ['
    anchor = '  List.iter (fun (name,head,quote,th) ->\n'
    require(text.count(start) == text.count(anchor) == 1,'different observer skeleton')
    names = ';'.join('"'+n+'"' for n in SPECS)
    code = f'    if List.mem name [{names}] then close_prepared name head quote th else\n'
    return text.replace(start,SUPPORT+start).replace(anchor,anchor+code)


def projection(name,kind,closed):
    head,index,_ = SPECS[name]
    ty = _type('source_prepared')
    vs = [('v',key,field) for key,field in zip(('ds','n','moved'),PREPARED,strict=True)]
    packed = _app(('c','SourcePrepared',_fun(*PREPARED,ty)),*vs)
    schema = _fun(ty,PREPARED[index])
    eq = _eq(PREPARED[index],_app((kind,head,schema),packed),vs[index])
    order = vs[:index]+vs[index+1:]+[vs[index]]
    return schema,[x[1] for x in order], _all(order,eq) if closed else eq


def verify(rows,state):
    positions = [i for i,r in enumerate(rows) if r[:1] == ['BYTES_PREPARED']]
    require(len(positions) == 3,'wrong prepared record count')
    closures = []

    def compare(name,raw,kind,closed,free):
        scheme,params,term = projection(name,kind,closed)
        require(state['constants'][SPECS[name][0]] == scheme
                and _term(raw,state['types'],state['constants'],free)['alpha'] == _alpha(term),
                'different prepared proposition ' + name)
        return params

    for name,i in zip(SPECS,positions,strict=True):
        require(i+2 < len(rows),'incomplete projection')
        raw,header,decl = rows[i:i+3]
        require(len(raw) == 4 and raw[:2] == ['BYTES_PREPARED',name]
                and len(header) == 4 and header[:3] == ['BYTES_HEAD',name,SPECS[name][0]]
                and len(decl) == 6 and decl[:4] == ['BYTES_DECLARATION',name,'0','0'],
                'unexpected projection events')
        params = compare(name,raw[2],'v',False,4)
        compare(name,raw[3],'c',False,3)
        compare(name,header[3],'v',True,1)
        for side in decl[4:]:
            compare(name,side,'c',True,0)
        closures.append(dict(name=name,parameters=params,opened=raw[2],public=raw[3]))
    return [r for i,r in enumerate(rows) if i not in positions],closures
