"""One parameterized recursion at row 115. Keep the ordinary HEAD, generated
type check, declaration record and full primitive registration audit intact.
"""
import hashlib
import re

from hol_stage2_inductives import _all, _app, _eq, _fun, _join, _type
from hol_stage2_linux_audit_v1 import _alpha, _term, require
import replay_hol_knot as knot

NAME = 'Source_cached_comparison_lists.SOURCE_CACHED_LIFT_FUELED'
HEAD = 'source_cachedLiftFueled'
QUOTE = 'ca30962bdca91c7883d0b0ef817d4845cc73ef942d19f3dcef323b8e20efcabe'

# recursion.ml generalizes the free site separately on each raw clause
# before new_specification. SPECL reopens that site in the public theorem.
# Emit the original open parse and theorem as well as both generalizations.
SUPPORT = r'''let lift_fueled name head quote th =
  if head <> "source_cachedLiftFueled" || is_hidden head
  then failwith "unexpected cached lift head";
  let opened = Fun.protect ~finally:(fun () -> unhide_constant head)
    (fun () -> hide_constant head; parse_term quote) in
  let site = mk_var ("site",mk_type ("source_error_site",[])) in
  let v = match subtract (frees opened) [site] with
    | [x] when fst (dest_var x) = head -> x
    | _ -> failwith "unexpected cached lift parameters" in
  let c = mk_mconst (head,type_of v) in
  let raw = vsubst [c,v] opened in
  let public = concl th in
  let pair tm = match conjuncts tm with
    | [left;right] when frees left = [site] && frees right = [site] -> [left;right]
    | _ -> failwith "unexpected cached lift clauses" in
  if is_hidden head || hyp th <> [] || frees public <> [site] ||
     List.length (frees opened) <> 2 ||
     not (aconv opened (subst [v,c] raw))
  then failwith "unexpected open cached lift";
  let generalize tm = list_mk_conj (map (fun clause -> mk_forall (site,clause)) (pair tm)) in
  let generalized = generalize raw in
  let only_head = subst [v,c] generalized in
  let closed = end_itlist CONJ (map (GEN site) (CONJUNCTS th)) in
  if frees only_head <> [v] || not (aconv generalized (vsubst [c,v] only_head)) ||
     not (aconv (concl closed) (generalize public)) ||
     not (aconv public (concl (end_itlist CONJ (map (SPEC site) (CONJUNCTS closed)))))
  then failwith "non-reversible cached lift closure";
  Printf.printf "NEXT_OPEN_SITE\t%s\t0\t1\t%s\t%s\n%!" name (encode opened) (encode public);
  Printf.printf "NEXT_HEAD\t%s\t%s\t%s\n%!" name head (encode only_head);
  check "DECLARATION" name generalized closed

'''


def selected(plan):
    entries = [r for r in plan['expected_exact_declaration_bindings']
               if r['name'] == NAME or r['head'] == HEAD]
    needed = plan['first'] <= 115 <= plan['last']
    require(len(entries) == int(needed), 'missing or repeated cached lift')
    if needed:
        r, = entries
        require(r['name'] == NAME and r['head'] == HEAD and r['kind'] == 'new_recursive_definition'
                and hashlib.sha256(r['quotation'].encode()).hexdigest() == r['quotation_sha256'] == QUOTE,
                'changed source_cachedLiftFueled quotation')
    return needed


def render(plan):
    text = knot.render(plan, 'NEXT_').decode()
    if selected(plan):
        anchor = 'let expected_exports = ['
        loop = '  List.iter (fun (name,head,quote,th) ->\n'
        require(text.count(anchor) == text.count(loop) == 1, 'changed knot auditor')
        text = text.replace(anchor, SUPPORT + anchor)
        text = text.replace(loop, loop + f'    if name = "{NAME}" then lift_fueled name head quote th else\n')
    return text.encode()


def formulas(element):
    """Closed-form source syntax, independent of the observed proposition bytes."""
    site_ty, state, error, kind = map(_type, ('source_error_site', 'source_cached_state',
                                             'source_error', 'source_error_kind'))
    option = _type('option', element)
    answer = _fun(state, _type('sum', error, _type('prod', element, state)))
    scheme = _fun(site_ty, option, answer)
    site, b = ('v','site',site_ty), ('v','b',element)
    failure = _app(('c','MK_source_error',_fun(kind,site_ty,error)),
                   ('c','SourceExhausted',kind),site)
    left = _app(('c','source_cachedThrow',_fun(error,answer)),failure)
    right = _app(('c','source_cachedPure',_fun(element,answer)),b)
    none, some = ('c','NONE',option), _app(('c','SOME',_fun(element,option)),b)

    def clause_pair(head_kind, close):
        head = _app((head_kind,HEAD,scheme),site)
        base = _eq(answer,_app(head,none),left)
        step = _all([b],_eq(answer,_app(head,some),right))
        params = [site] if close else []
        return _alpha(_join('/\\',_all(params,base),_all(params,step)))

    return scheme, clause_pair


def verify(records, state, plan):
    """Validate exact open terms and their closures before ordinary audit_records."""
    positions = [i for i,r in enumerate(records) if r[0] == 'NEXT_OPEN_SITE']
    require(len(positions) == int(selected(plan)), 'wrong cached lift event count')
    if not positions:
        return records, None
    i, = positions
    require(i + 2 < len(records), 'incomplete cached lift evidence')
    raw, head = records[i:i+2]
    require(len(raw) == 6 and raw[:4] == ['NEXT_OPEN_SITE',NAME,'0','1']
            and len(head) == 4 and head[:3] == ['NEXT_HEAD',NAME,HEAD], 'wrong cached lift markers')

    def decode(text, free):
        return _term(text, state['types'], state['constants'], free)['alpha']

    # The constant has exactly one unconstrained element type, never bool or
    # any other selected instantiation from a downstream proof.
    scheme = state['constants'][HEAD]
    variables = set()
    def collect(node):
        if isinstance(node, tuple):
            if node[:1] == ('var',):
                variables.add(node)
            for part in node:
                collect(part)
    collect(scheme)
    require(len(variables) == 1, 'wrong cached lift type arity')
    actual_type, = variables
    require(re.fullmatch(r'\?[0-9]+',actual_type[1]), 'expected a fresh lift type')
    expected_type = actual_type
    j = i+2
    if records[j][0] == 'NEXT_RENAME':
        row = records[j]
        require(len(row) == 5 and row[1] == NAME and row[3] == actual_type[1]
                and row[2] != row[3] and re.fullmatch(r'\?[0-9]+',row[2]), 'wrong lift type substitution')
        expected_type = ('var',row[2])
        j += 1
    require(j < len(records) and len(records[j]) == 6 and
            records[j][:4] == ['NEXT_DECLARATION',NAME,'0','0'], 'missing cached lift closure')
    expected = formulas(expected_type)[1]
    registered, actual = formulas(actual_type)
    require(scheme == registered and decode(raw[4],2) == expected('v',False)
            and decode(raw[5],1) == actual('c',False)
            and decode(head[3],1) == expected('v',True), 'changed open cached lift or generalized head')
    if expected_type != actual_type:
        require(decode(records[i+2][4],0) == expected('c',True), 'wrong cached lift fresh parse')
    require(decode(records[j][4],0) == decode(records[j][5],0) == actual('c',True),
            'wrong cached lift closure')
    # Only the extra event is consumed. audit_records independently checks
    # HEAD, RENAME, DECLARATION and the choice predicate against the kernel.
    return records[:i]+records[i+1:], dict(name=NAME, parameter='site', opened=raw[4], public=raw[5])

