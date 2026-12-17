"""Closed frontend equations, including paired arguments and type renamings.

Preserve every raw parse and compare the full independently decoded tree in
both directions. Only parser-generated type variable names may differ.
"""
import re

from check_hol_stage2_delta import applications, check_declaration
from hol_knot_audit import _direct_head
from hol_knot_scan_types import BYTES, NUM, VALUE
from hol_stage2_inductives import _app, _fun, _nested, _type
from hol_stage2_linux_audit_v1 import BOOL, _public_term, _term, require
from replay_hol_knot import recursive_body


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


def generated(tree):
    """Collect generated type variables by first occurrence, ignoring ordinary names."""
    result = {}
    stack = [tree]
    while stack:
        node = stack.pop()
        if not isinstance(node,tuple):
            continue
        if node[:1] == ('var',):
            if node[1].startswith('?'):
                require(re.fullmatch(r'\?[0-9]+',node[1]), 'malformed generated type')
                result[node[1]] = None
        else:
            stack.extend(reversed(node))
    return list(result)


def substitute(tree, mapping):
    if not isinstance(tree,tuple):
        return tree
    if tree[:1] == ('var',) and tree[1].startswith('?'):
        require(tree[1] in mapping, 'unexpected generated variable')
        return ('var',mapping[tree[1]])
    return tuple(substitute(child,mapping) for child in tree)


def bijection(parsed, actual):
    source, target = generated(parsed), generated(actual)
    require(source and len(source) == len(target) and not set(source).intersection(target),
            'incomplete or overlapping generated types')
    forward = dict(zip(source,target,strict=True))
    reverse = dict(zip(target,source,strict=True))
    require(substitute(parsed,forward) == actual and substitute(actual,reverse) == parsed,
            'changed typed proposition')
    return forward


PAIR = _type('prod',NUM,VALUE)
PARSER = _fun(BYTES,_type('scan_result',VALUE))
LIST = _type('prod',_type('list',VALUE),BOOL)
OBJECT = _nested('prod',BOOL,BYTES,_type('list',PAIR))
LINE = _nested('prod',BOOL,_type('option',_type('prod',NUM,NUM)),_type('option',PAIR))
KEY = _nested('prod',NUM,NUM,NUM)
# Original type schemes and original right-associated tuple widths.
PAIRED = {
    'scan_list_step': ((_fun(NUM,BOOL),PARSER,BYTES,LIST),_type('scan_step',VALUE,LIST),(1,1,1,2)),
    'scan_obj_step': ((_type('list',_type('prod',NUM,PARSER)),BYTES,BYTES,OBJECT),
                      _type('scan_step',VALUE,OBJECT),(1,1,1,3)),
    'scan_line_step': ((BYTES,LINE),_type('scan_step',_type('full_line'),LINE),(1,3)),
    'source_hKeyLt': ((KEY,KEY),BOOL,(3,3)),
}


def depair(name, equation, schema):
    """Reconstruct pair.ml's new_definition primitive via capture-free projections."""
    fields, result, widths = PAIRED[name]
    require(schema == _fun(*fields,result), 'different paired scheme ' + name)
    binders = []
    while equation[0] == 'a' and equation[1][:2] == ('c','!') and equation[2][0] == 'l':
        binders.append(equation[2][1])
        equation = equation[2][2]
    eq, sides = applications(equation)
    require(len(binders) == sum(widths) and eq == ('c','=',_fun(result,result,BOOL))
            and len(sides) == 2, 'wrong paired definition shape ' + name)
    head, params = applications(sides[0])
    require(head == ('c',name,schema) and len(params) == len(fields), 'wrong paired head ' + name)
    projections = {}

    def register(arg, ty, width, index, path):
        if width == 1:
            require(arg[0] == 'bound' and 0 <= arg[1] < len(binders)
                    and arg[2] == ty == binders[-1-arg[1]] and arg[1] not in projections,
                    'repeated or mistyped paired variable ' + name)
            projections[arg[1]] = index,path,ty
            return
        require(ty[:2] == ('con','prod'), 'missing tuple type ' + name)
        left, right = ty[2]
        op, args = applications(arg)
        require(op == ('c',',',_fun(left,right,ty)) and len(args) == 2,
                'different argument pattern ' + name)
        register(args[0],left,1,index,[*path,('c','FST',_fun(ty,left))])
        register(args[1],right,width-1,index,[*path,('c','SND',_fun(ty,right))])

    for i,(param,ty,width) in enumerate(zip(params,fields,widths,strict=True)):
        register(param,ty,width,i,[])
    require(set(projections) == set(range(len(binders))), 'unaccounted paired binders ' + name)

    def visit(node, depth):
        if node[0] == 'a':
            return ('a',visit(node[1],depth),visit(node[2],depth))
        if node[0] == 'l':
            return ('l',node[1],visit(node[2],depth+1))
        if node[0] == 'bound' and node[1] >= depth:
            index, path, ty = projections[node[1]-depth]
            require(node[2] == ty, 'different paired field type')
            value = ('bound',depth+len(fields)-1-index,fields[index])
            for op in path:
                value = _app(op,value)
            return value
        require(node[0] in ('bound','c'), 'unexpected paired body node')
        return node

    body = visit(sides[1],0)
    for ty in reversed(fields):
        body = ('l',ty,body)
    return body


def check(row, actual, rhs, state):
    head, kind = row['head'],row['kind']
    if kind == 'new_definition':
        schema = state['constants'][head]
        if head in PAIRED:
            require(rhs[head] == depair(head,actual['alpha'],schema), 'wrong depaired body ' + head)
            return
        _direct_head(head,actual['alpha'],schema)
    check_declaration(head,kind,actual['hex'],rhs[head],state)


def pair(take, peek, tag, kind, row, state, renamings):
    """Decode a single theorem, preserving both sides of every parse and the open head."""
    def decode(raw, free=0):
        return _term(raw,state['types'],state['constants'],free)

    name = row['name']
    opened = None
    if row.get('kind') == 'new_recursive_definition':
        raw, = take(tag+'HEAD',name,row['head'],extra=1)
        opened = decode(raw,1)['alpha']
    raw = None
    if peek() == tag + 'REPARSE':
        raw, = take(tag+'REPARSE',name,extra=1)
    expected,actual = [decode(s) for s in take(tag+kind,name,'0','0',extra=2)]
    require(expected['alpha'] == actual['alpha'], 'different conclusion ' + name)
    if raw is not None:
        parsed = decode(raw)['alpha']
        mapping = bijection(parsed,actual['alpha'])
        renamings.append(dict(name=name,mapping=mapping,raw=raw))
        if opened is not None:
            opened = substitute(opened,mapping)
    if opened is not None:
        head = row['head']
        require(recursive_body(opened,head,state['constants'][head]) == actual['alpha'],
                'incorrect recursive closure ' + name)
    return dict(name=name,quotation_sha256=row['quotation_sha256'],expected=_public_term(expected),
                actual=_public_term(actual)), actual
