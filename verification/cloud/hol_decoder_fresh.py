"""Endpoint 1001 only. Check simultaneous generated type renaming in both directions."""
import hashlib
import re

from replay_hol_knot import terms, check_delta, recursive_body, require
from hol_knot_decoder_segment import (
    _registry, _inherited, irun, TAG, AUDITOR, TERMINAL,
)

BEFORE = 'c4009d6da23f23e931d6d692fd6b49053a0e2f1995374d58504c0e80c1a790d3'
AFTER = '8cb263b4ff1a2f2c410da5c0d4433cb2666d2a511626ae3d220beae4dcbda0a7'
ORIGINAL = r'''    match List.filter generated (type_vars_in_term parsed),
          List.filter generated (type_vars_in_term actual) with
    | [src], [dst] when src <> dst ->
        let renamed = inst [dst,src] parsed in
        if not (aconv parsed (inst [src,dst] renamed) && aconv renamed actual)
        then failwith ("bad fresh type " ^ name);
        Printf.printf "DECODER_RENAME\t%s\t%s\t%s\t%s\n%!" name
          (dest_vartype src) (dest_vartype dst) (encode parsed);
        renamed
    | _ -> failwith ("unexpected conclusion " ^ name) in
'''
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
    let pairs = List.sort (fun (_,a) (_,b) -> String.compare (dest_vartype a) (dest_vartype b)) pairs in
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
    let join vars = String.concat "," (List.map dest_vartype vars) in
    Printf.printf "DECODER_RENAME\t%s\t%s\t%s\t%s\n%!" name (join source) (join target) (encode parsed);
    renamed in
'''


def observer(data):
    src, dst = ORIGINAL.encode(), REPARSE.encode()
    require(hashlib.sha256(data).hexdigest() == BEFORE and data.count(src) == 1,
            'unexpected decoder observer')
    result = data.replace(src, dst)
    require(hashlib.sha256(result).hexdigest() == AFTER and result.count(dst) == 1
            and result.replace(dst, src) == data, 'non-reversible observer change')
    return result


def rename(tree, src, dst):
    """Only a bijection between the entire disjoint sets of fresh type names."""
    left, right = src.split(','), dst.split(',')
    require(left == sorted(set(left)) and len(left) == len(right) == len(set(right))
            and set(left).isdisjoint(right)
            and all(re.fullmatch(r'\?[0-9]+', s) for s in left + right),
            'invalid generated type bijection')

    def subst(term, mapping):
        seen = set()

        def visit(node):
            if not isinstance(node, tuple):
                return node
            if len(node) == 2 and node[0] == 'var' and node[1].startswith('?'):
                require(node[1] in mapping, 'unmapped generated type name')
                seen.add(node[1])
                return ('var', mapping[node[1]])
            return tuple(visit(child) for child in node)

        result = visit(term)
        require(seen == set(mapping), 'extraneous generated type name')
        return result

    renamed = subst(tree, dict(zip(left, right)))
    require(subst(renamed, dict(zip(right, left))) == tree, 'irreversible type renaming')
    return renamed


# Preserve the full event stream and all original checks from replay_hol_knot.
def stream(old, new, plan, records, prior, units, auditor, terminal, tag):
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


def audit_records(old, new, plan, rows, prior, units):
    """Check all rows after DECODER_BEGIN up to the final DECODER_UNITS.

    No auxiliary rows need removal. Run the ordinary checker on the entire
    kernel delta and every event other than the checked HABS snapshots. Its
    exact sequence rejects any extra REGISTER, RULES or WITNESS observation.
    """
    _registry(prior, plan, units)
    _inherited(old)
    records, summary = irun.abbrevs.audit(rows, old, new, units, plan, TAG)
    report = stream(old, new, plan, records, prior, units, AUDITOR, TERMINAL, TAG)
    delta = report['registrations']
    n = len(plan['expected_exact_declaration_bindings'])
    require(not report['witnesses'] and not delta['new_types']
            and delta['new_constants'] == delta['new_definitions'] == n,
            'unaccounted decoder registration')
    report.update(abbreviations=summary, auxiliary_witnesses={},
                  combined_registrations=dict(new_constants=n, new_definitions=n,
                                              auxiliaries=[], types=[], relations=[]))
    return report
