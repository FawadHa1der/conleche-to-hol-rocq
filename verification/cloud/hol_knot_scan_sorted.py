"""Verify the sole open recursive parameter R in Source_sort_merge.SOURCE_SORTED.

recursion.ml generalizes R separately in each clause for new_specification,
then reopens R with SPECL. The enclosing audit checks the ordinary HEAD,
REPARSE and DECLARATION observations and the entire primitive choice body.
"""
from hashlib import sha256

from hol_knot_scan_terms import generated
from hol_stage2_inductives import _all, _app, _eq, _fun, _join, _type
from hol_stage2_linux_audit_v1 import BOOL, _alpha, _term, require

NAME = 'Source_sort_merge.SOURCE_SORTED'
HEAD = 'source_sorted'
QUOTE = 'f1afd95bd677ba86310b1731734241cb43b12bdaac5c1bafa7203a94bf254b49'
SUPPORT = r'''let close_sorted name head quote th =
  if head <> "source_sorted" || is_hidden head || hyp th <> []
  then failwith "bad sorted head";
  let opened = Fun.protect ~finally:(fun () -> unhide_constant head)
    (fun () -> hide_constant head; parse_term quote) in
  let parameter tm = match frees tm with
    | [r] when fst (dest_var r) = "R" -> r
    | _ -> failwith "bad sorted parameter" in
  let v = match List.filter (fun x -> fst (dest_var x) = head) (frees opened) with
    | [v] -> v | _ -> failwith "wrong sorted head" in
  let c = mk_mconst (head,type_of v) in
  let raw = vsubst [c,v] opened and public = concl th in
  let generalize tm =
    let r = parameter tm in
    match conjuncts tm with
    | [a;b] when frees a = [r] && frees b = [r] ->
        mk_conj (mk_forall (r,a),mk_forall (r,b))
    | _ -> failwith "wrong sorted clause parameters" in
  let generalized = generalize raw in
  let only_head = subst [v,c] generalized in
  let r = parameter public in
  let closed = end_itlist CONJ (map (GEN r) (CONJUNCTS th)) in
  if is_hidden head || List.length (frees opened) <> 2 || frees only_head <> [v] ||
     not (aconv opened (subst [v,c] raw)) ||
     not (aconv generalized (vsubst [c,v] only_head)) ||
     not (aconv (concl closed) (generalize public)) ||
     not (aconv public (concl (end_itlist CONJ (map (SPEC r) (CONJUNCTS closed)))))
  then failwith "non-reversible sorted closure";
  Printf.printf "SCAN_SORTED\t%s\t%s\t%s\n%!" name (encode opened) (encode public);
  Printf.printf "SCAN_HEAD\t%s\t%s\t%s\n%!" name head (encode only_head);
  check "DECLARATION" name generalized closed

'''


def instrument(template,plan):
    row, = [r for r in plan['expected_exact_declaration_bindings'] if r['head']==HEAD or r['name']==NAME]
    require(row['name'] == NAME and row['kind'] == 'new_recursive_definition' and row['head'] == HEAD
            and row['quotation_sha256'] == sha256(row['quotation'].encode()).hexdigest() == QUOTE,
            'changed sorted source')
    start,anchor = 'let expected_exports = [','  List.iter (fun (name,head,quote,th) ->\n'
    require(template.count(start) == template.count(anchor) == 1, 'different sorted template')
    text = template.replace(start,SUPPORT + start)
    return text.replace(anchor,anchor + f'    if name = "{NAME}" then close_sorted name head quote th else\n')


def proposition(element,kind,closed):
    seq = _type('list',element)
    rel = _fun(element,element,BOOL)
    schema = _fun(rel,seq,BOOL)
    r, h, t = ('v','R',rel),('v','h',element),('v','t',seq)
    fn = _app((kind,HEAD,schema),r)
    empty = _eq(BOOL,_app(fn,('c','NIL',seq)),('c','T',BOOL))
    cons = _app(('c','CONS',_fun(element,seq,seq)),h,t)
    test = _app(('c','ALL',_fun(_fun(element,BOOL),seq,BOOL)),_app(r,h),t)
    more = _eq(BOOL,_app(fn,cons),_join('/\\',test,_app(fn,t)))
    params = [r] if closed else []
    return schema,_join('/\\',_all(params,empty),_all([*params,h,t],more))


def verify(rows,state):
    positions = [i for i,r in enumerate(rows) if r[:1] == ['SCAN_SORTED']]
    require(len(positions) == 1,'expected one sorted closure')
    i, = positions
    require(i+2 < len(rows),'incomplete sorted closure')
    extra,head = rows[i:i+2]
    require(len(extra) == 4 and extra[:2] == ['SCAN_SORTED',NAME]
            and len(head) == 4 and head[:3] == ['SCAN_HEAD',NAME,HEAD], 'misplaced sorted closure')
    j = i+2
    if rows[j][:1] == ['SCAN_REPARSE']:
        require(len(rows[j]) == 3 and rows[j][1] == NAME, 'wrong sorted reparse')
        j += 1
    require(j < len(rows) and len(rows[j]) == 6 and rows[j][:4] == ['SCAN_DECLARATION',NAME,'0','0'],
            'missing sorted declaration')

    def decode(raw,free):
        return _term(raw,state['types'],state['constants'],free)['alpha']

    opened = decode(extra[2],2)
    scheme = state['constants'][HEAD]
    source, target = generated(opened), generated(scheme)
    require(len(source) == len(target) == 1 and (source != target) == (j == i+3),
            'wrong sorted type variables')
    a,b = ('var',source[0]),('var',target[0])

    def check(tree,ty,kind,closed):
        expected,tm = proposition(ty,kind,closed)
        require(tree == _alpha(tm) and (ty != b or expected == scheme), 'changed sorted proposition')

    check(opened,a,'v',False)
    check(decode(extra[3],1),b,'c',False)
    check(decode(head[3],1),a,'v',True)
    if j == i+3:
        check(decode(rows[i+2][2],0),a,'c',True)
    for entry in rows[j][4:]:
        check(decode(entry,0),b,'c',True)
    return rows[:i]+rows[i+1:],dict(name=NAME,parameter='R',opened=extra[2],public=extra[3])
