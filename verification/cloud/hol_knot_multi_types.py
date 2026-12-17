"""Reversible type-variable renaming for three polymorphic direct definitions.

As for the later NAT pin constructor, match the re-parsed constant scheme against
the defining theorem. Check the full source scheme independently of the registry.
"""
import hashlib
import re

from check_hol_stage2_delta import applications
import hol_knot_open_site as site
from hol_stage2_inductives import _fun, _type
from hol_stage2_linux_audit_v1 import BOOL, _term, require

# Row, declaration head, binders, distinct type variables, staged quotation digest.
SPECS = {
    'Source_cached_iota_inputs.SOURCE_BULK_RESIDUAL_HEAD': (
        121, 'source_bulkResidualHead', 3, 2,
        'f23c454b23cb86183ac81311903c2d1831266939083a33acf7d63ab6f7b5d5a3'),
    'Source_bool_dag_memo.SOURCE_BOOL_MEMO_INSERT': (
        138, 'source_boolMemoInsert', 5, 3,
        '8eb545e6c0ee5d0a83c3ec4d3ffb860db69fd5b3e87fca1ecb455fba97df5632'),
    'Source_bool_dag_memo.SOURCE_GUARD_SEQUENCE': (
        138, 'source_guardSequence', 3, 2,
        'e23bfb79c7abc7e27b1366ecc76fcf59ed67a8f036c377b3ba8c57e4fe8abc77'),
}

# Adapted from hol_knot_after_render.BRANCH. Instantiate the parsed term only.
BRANCH = r'''    if kind = "DECLARATION" && List.mem_assoc name multi_types then (
      let head,count = List.assoc name multi_types in
      let scheme tm = type_of (fst (strip_comb (lhs (snd (strip_forall tm))))) in
      let pairs = type_match (scheme parsed) (scheme actual) [] in
      let valid vars = List.length (List.sort_uniq compare vars) = count &&
        List.for_all (fun ty -> is_vartype ty && generated ty) vars in
      let domain = List.map snd pairs and range = List.map fst pairs in
      if scheme actual <> get_const_type head || List.length pairs <> count ||
         not (valid domain) || not (valid range) ||
         List.exists (fun ty -> List.mem ty range) domain
      then failwith ("invalid type map " ^ name);
      let reverse = List.map (fun (a,b) -> (b,a)) pairs in
      let renamed = inst pairs parsed in
      if not (aconv (inst reverse renamed) parsed && aconv renamed actual)
      then failwith ("non-reversible type map " ^ name);
      Printf.printf "NEXT_MULTI_PARSE\t%s\t%s\n%!" name (encode parsed);
      renamed
    ) else
'''


def selected(plan):
    names = [n for n,s in SPECS.items() if plan['first'] <= s[0] <= plan['last']]
    heads = {s[1] for s in SPECS.values()}
    entries = [e for e in plan['expected_exact_declaration_bindings']
               if e['name'] in SPECS or e['head'] in heads]
    require([e['name'] for e in entries] == names, 'wrong polymorphic declarations')
    for row in entries:
        _, head, _, _, digest = SPECS[row['name']]
        require(row['kind'] == 'new_definition' and row['head'] == head
                and hashlib.sha256(row['quotation'].encode()).hexdigest()
                == row['quotation_sha256'] == digest, 'wrong polymorphic quotation ' + head)
    return names


def render(plan):
    output = site.render(plan).decode()
    names = selected(plan)
    if names:
        table = ';\n'.join(f'  ("{n}",("{SPECS[n][1]}",{SPECS[n][3]}))' for n in names)
        start = 'let check kind name parsed th ='
        check = '    if aconv parsed actual then parsed else'
        require(output.count(start) == output.count(check) == 1, 'changed next auditor')
        output = output.replace(start,'let multi_types = [\n' + table + ']\n\n' + start)
        output = output.replace(check, BRANCH+check)
    return output.encode()


def scheme(head, variables):
    a,b,*rest = variables
    num,expr = _type('num'), _type('kexpr')
    if head == 'source_bulkResidualHead':
        out = _type('option',b)
        return _fun(_fun(expr,_type('list',a),out),a,expr,out)
    if head == 'source_boolMemoInsert':
        c, = rest
        entry = _type('prod',a,_type('prod',b,c))
        memo = _type('option',_fun(num,_type('option',entry)))
        return _fun(num,a,b,c,memo,memo)
    require(head == 'source_guardSequence', 'unknown polymorphic scheme')
    result = _type('prod',BOOL,b)
    return _fun(_fun(a,result),_fun(b,result),a,result)


def variables(tree, name):
    _, head, arity, width, _ = SPECS[name]
    eq = tree
    for _ in range(arity):
        require(eq[0] == 'a' and eq[1][:2] == ('c','!') and eq[2][0] == 'l',
                'wrong binder count ' + name)
        eq = eq[2][2]
    op,sides = applications(eq)
    require(op[:2] == ('c','=') and len(sides) == 2, 'wrong equation ' + name)
    fn,args = applications(sides[0])
    require(fn[:2] == ('c',head) and len(args) == arity and all(x[0] == 'bound' for x in args)
            and sorted(x[1] for x in args) == list(range(arity)), 'changed parameters ' + name)
    ordered = []
    def collect(t):
        if t[0] == 'var':
            require(re.fullmatch(r'\?[0-9]+',t[1]), 'non-generated type ' + name)
            if t not in ordered:
                ordered.append(t)
        else:
            for sub in t[2]:
                collect(sub)
    collect(fn[2])
    require(len(ordered) == width and fn[2] == scheme(head,ordered), 'wrong source scheme ' + name)
    return ordered


def substitute(tree, mapping):
    if not isinstance(tree,tuple):
        return tree
    if tree[:1] == ('var',):
        require(tree in mapping, 'extra type variable in polymorphic declaration')
        return mapping[tree]
    return tuple(substitute(child,mapping) for child in tree)


def verify(records, state, plan):
    """Consume only the extra raw parse. Keep each ordinary declaration guard."""
    def decode(raw):
        return _term(raw,state['types'],state['constants'],0)['alpha']

    ordinary, maps = [], []
    for i,row in enumerate(records):
        if row[0] != 'NEXT_MULTI_PARSE':
            ordinary.append(row)
            continue
        require(len(row) == 3 and row[1] in SPECS and i+1 < len(records), 'unexpected multi parse')
        _,name,raw = row
        decl = records[i+1]
        require(len(decl) == 6 and decl[:4] == ['NEXT_DECLARATION',name,'0','0'],
                'misplaced multi parse ' + name)
        original,expected,actual = map(decode,(raw,decl[4],decl[5]))
        source, target = variables(original,name),variables(actual,name)
        require(set(source).isdisjoint(target), 'expected independent fresh type names ' + name)
        head = SPECS[name][1]
        require(state['constants'][head] == scheme(head,target), 'specialized theorem ' + name)
        forward = dict(zip(source,target,strict=True))
        reverse = dict(zip(target,source,strict=True))
        require(substitute(original,forward) == expected == actual
                and substitute(actual,reverse) == original, 'changed polymorphic proposition ' + name)
        maps.append(dict(name=name, raw=raw, mapping={a[1]:b[1] for a,b in forward.items()}))
    require([r['name'] for r in maps] == selected(plan), 'missing or repeated multi parse')
    return ordinary, maps
