"""Render and verify the exceptional original exports/declaration at rows 167–567.

Render with the same checked template as replay_hol_knot. Run verify_pin_parse
after the abbreviation snapshots have been checked, before audit_records.
"""
from check_hol_stage2_delta import applications
from hol_knot_abbrevs import constructor_fields
from hol_knot_after_sources import DIRECT, PIN_UNIT
from hol_stage2_linux_audit_v1 import _term, require
import replay_hol_knot as knot

CONSTRUCTOR = PIN_UNIT + '.SOURCE_NAT_PIN_CONSTRUCTOR'
HEAD = 'source_mkNatPinSet'

# Its declaration is an unconstrained 25-argument tuple constructor. Each
# reparsing may create 25 fresh type variable names. Derive the renaming from
# the actual type of the head, without equating any two distinct arguments.
BRANCH = r'''    if name = "Source_nat_wf_pins.SOURCE_NAT_PIN_CONSTRUCTOR" then (
      let scheme tm = type_of (fst (strip_comb (lhs (snd (strip_forall tm))))) in
      let pairs = type_match (scheme parsed) (scheme actual) [] in
      let valid vars = List.length (List.sort_uniq compare vars) = 25 &&
        List.for_all (fun ty -> is_vartype ty && generated ty) vars in
      if scheme actual <> get_const_type "source_mkNatPinSet" ||
         List.exists (fun ty -> List.mem ty (List.map fst pairs)) (List.map snd pairs) ||
         List.length pairs <> 25 || not (valid (List.map fst pairs)) ||
         not (valid (List.map snd pairs))
      then failwith "invalid pin constructor type map";
      let reverse = List.map (fun (a,b) -> (b,a)) pairs in
      let renamed = inst pairs parsed in
      if not (aconv (inst reverse renamed) parsed && aconv renamed actual)
      then failwith "non-reversible pin constructor";
      Printf.printf "@TAG@PIN_PARSE\t%s\t%s\n%!" name (encode parsed);
      renamed
    ) else
'''


def render(plan, tag='NEXT_'):
    require(tag in ('NEXT_', 'PINS_'), 'unexpected audit segment label')
    output = knot.render(plan, 'NEXT_').decode()
    require(output.count('Printf.printf "NEXT_') == 4
            and output.count('print_endline "NEXT_COMPLETE"') == 1,
            'unexpected protocol label sites')
    output = output.replace('Printf.printf "NEXT_', 'Printf.printf "' + tag)
    output = output.replace('print_endline "NEXT_COMPLETE"', 'print_endline "' + tag + 'COMPLETE"')
    require(output.count('    if aconv parsed actual then parsed else') == 1,
            'unexpected replay auditor')
    if plan['first'] <= 167 <= plan['last']:
        output = output.replace('    if aconv parsed actual then parsed else',
                                BRANCH.replace('@TAG@', tag) + '    if aconv parsed actual then parsed else')
    # Keep direct bindings in their true positions among the export arrays.
    # No synthetic array is added to a source unit or used as audit evidence.
    arrays = []
    for row in plan['ordered_sources']:
        unit = row['unit']
        if unit in DIRECT:
            name = unit + '.' + DIRECT[unit]
            require(not row['original_export_arrays'] and row['expected_exports'] == [name],
                    'wrong singleton export list')
            arrays.append(f'[("{name}", {name})]')
        else:
            for array in row['original_export_arrays']:
                arrays.append(f'List.map (fun (n,th) -> "{unit}." ^ n,th) {unit}.{array["array"]}')
    left = 'let actual_exports = List.concat [\n'
    right = '\n]\nlet declarations = ['
    require(output.count(left) == output.count(right) == 1, 'unexpected export table')
    before, rest = output.split(left)
    _, after = rest.split(right)
    return (before + left + ';\n'.join(arrays) + right + after).encode()


def _schema(tree):
    eq = tree
    for _ in range(25):
        require(eq[0] == 'a' and eq[1][:2] == ('c', '!') and eq[2][0] == 'l',
                'missing pin constructor binder')
        eq = eq[2][2]
    op, sides = applications(eq)
    require(op[:2] == ('c', '=') and len(sides) == 2, 'missing pin constructor equation')
    head, args = applications(sides[0])
    require(head[:2] == ('c', HEAD) and len(args) == 25, 'wrong pin constructor head')
    return head[2]


def check_pin_parse(original, actual, schema):
    """Derive the unique type bijection from both structural syntax trees."""
    source = constructor_fields(_schema(original))
    require(_schema(actual) == schema, 'specialized pin constructor')
    target = constructor_fields(schema)
    require(set(source).isdisjoint(target), 'expected independent pin type variable names')
    mapping = dict(zip(source, target, strict=True))

    def visit(tree, mapping):
        if not isinstance(tree, tuple):
            return tree
        if tree[:1] == ('var',):
            require(tree in mapping, 'extra pin constructor variable')
            return mapping[tree]
        return tuple(visit(node, mapping) for node in tree)

    require(visit(original, mapping) == actual
            and visit(actual, dict(zip(target, source, strict=True))) == original,
            'pin constructor parse mismatch')
    return {left[1]: right[1] for left, right in mapping.items()}


def verify_pin_parse(records, new, plan, tag='NEXT_'):
    positions = [i for i, row in enumerate(records) if row[0] == tag + 'PIN_PARSE']
    needed = plan['first'] <= 167 <= plan['last']
    require(len(positions) == int(needed), 'wrong pin constructor parse count')
    if not needed:
        return records, None
    pos, = positions
    require(len(records[pos]) == 3 and records[pos][1] == CONSTRUCTOR and pos + 1 < len(records),
            'wrong pin constructor record')
    row = records[pos + 1]
    require(len(row) == 6 and row[:4] == [tag + 'DECLARATION', CONSTRUCTOR, '0', '0'],
            'misplaced pin constructor parse')

    def decode(raw):
        return _term(raw, new['types'], new['constants'], 0)['alpha']

    raw = records[pos][2]
    mapping = check_pin_parse(decode(raw), decode(row[5]), new['constants'][HEAD])
    # Normal check_delta remains responsible for matching both declaration
    # encodings, the registry scheme and the full primitive definition.
    return records[:pos] + records[pos+1:], dict(name=CONSTRUCTOR, mapping=mapping, raw=raw)
