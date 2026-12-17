"""Independent check of the staged row 568 tactic repair, with no HOL invocation.

The original plan, file, quoted introduction rules, propositions, theorem
array and final closedness check are immutable. This verifier compares the
two complete files outside exactly three proof bodies. It never supplies
proof acceptance, which still requires the separately audited kernel replay.
"""
import hashlib
import json
import re

UNIT = 'Source_fueled_run'
FILE = 'source_fueled_run.ml'
ARRAY = 'source_fueled_run_theorems'
ORIGINAL = 'df4b4ee197602b414e736aaeb400de4e681a57e99047f1b677a9f4f49486f3ea'
STAGED = '24a18914763baab9bb6846ab3d3150856d413f526ecbedb3f9fc3015a0fc031f'
RULE_SHA = 'ab8951efb75feaff3b235639a4d616f6041a707997fba118c2d2c4f25d5a7e42'
PLANS = {568: '4c1f851c077f8154c2f0b963440f4d778db05f624d023610156a007e90037a34',
         715: 'f9425d8f1b0b03eeab1cc907b8db3f3062986873ce4bc5e90e953274aeacfb2a'}
RULES = ['source_fueled_run_'+s for s in ('rules', 'induct', 'cases')]
NAMES = ['SOURCE_FUELED_RUN_NIL', 'SOURCE_FUELED_RUN_CONS', 'SOURCE_FUELED_RUN_APPEND',
         'SOURCE_FUELED_FIXED_FOLD', 'SOURCE_FUELED_RUN_STEP']
TACTICS = {
    NAMES[0]: '52257d3ddd7373138162f2c3f5645cafa6384b977a6c858b437dbf60672c9f39',
    NAMES[1]: '14b392096934aa5f2d809f3526246c124076a3bc151821b1d61344058b8de9d4',
    NAMES[3]: '6c61233bf1920a7d5204331f94a12525f96e728879cf3fd3745cee42dd7e4364',
}
PROOF = re.compile(rb'^let ([A-Z_]+) = prove\n \(\x60([^\x60]+)\x60,\n(.*?)\);;\n', re.M | re.S)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, error):
    if not condition:
        raise ValueError(error)


def check_bindings(data, plan):
    """Require the exact six quotations, proof positions, export identity and order."""
    rule = re.search(rb'^let (\w+,\w+,\w+) =\n new_inductive_definition\n \x60([^\x60]+)\x60;;\n',
                     data, re.M)
    pairs = list(PROOF.finditer(data))
    require(rule and data.count(b'new_inductive_definition') == 1 and rule[1].decode().split(',') == RULES
            and digest(rule[2]) == RULE_SHA and data.count(b'\x60') == 12, 'wrong fueled run relation')
    expected = dict(order=568, unit=UNIT, head='source_fueledRun', kind='new_inductive_definition',
                    quotation=rule[2].decode('ascii'), quotation_sha256=RULE_SHA,
                    witnesses=[UNIT+'.'+key for key in RULES])
    require(plan['expected_inductive_bindings'] == [expected], 'changed relation binding')
    require([m[1].decode('ascii') for m in pairs] == NAMES
            and [rule.end(), *[m.end() for m in pairs[:-1]]] == [m.start() for m in pairs],
            'changed proof sites')
    exports = [dict(name=UNIT+'.'+name, unit=UNIT, local_name=name, export_array=ARRAY,
                    quotation=m[2].decode('ascii'), quotation_sha256=digest(m[2]))
               for name, m in zip(NAMES, pairs, strict=True)]
    require(plan['expected_exact_exports'][:5] == exports ==
            [x for x in plan['expected_exact_exports'] if x['unit'] == UNIT], 'changed propositions')
    array = ('let '+ARRAY+'=[\n'+';\n'.join(' "'+n+'",'+n for n in NAMES)+'];;\n').encode()
    require(data.count(array) == 1 and data[pairs[-1].end():].startswith(array), 'changed theorem array')
    return pairs


def inspect(original, staged, plan):
    """Check one complete original and one complete compiled-source candidate."""
    require(type(original) is bytes and type(staged) is bytes and digest(original) == ORIGINAL,
            'wrong original bytes')
    require(digest(staged) == STAGED, 'wrong staged bytes')
    require(plan['first'] == 568 and type(plan['last']) is int and 568 <= plan['last'] <= 715
            and plan['full_port_complete'] is False and plan['proof_acceptance'] is False,
            'wrong plan scope')
    row = plan['ordered_sources'][0]
    require(row['order'] == 568 and row['unit'] == UNIT and not row['type_bindings']
            and not row['declaration_bindings'] and row['source']['path'].endswith('/hol-light/'+FILE)
            and row['source']['sha256'] == row['source']['historical_sha256'] == ORIGINAL
            and [h for k, h in plan['inputs'].items() if k.endswith('/hol-light/'+FILE)] == [ORIGINAL]
            and row['expected_exports'] == [UNIT+'.'+name for name in NAMES]
            and row['original_export_arrays'] == [dict(array=ARRAY, named_exports=NAMES,
                                                       textual_name_value_identity=True)],
            'wrong row 568 source or array')
    original_sites = check_bindings(original, plan)
    staged_sites = check_bindings(staged, plan)
    restored = staged
    changed = {}
    # Replace from right to left so every offset addresses the original staged bytes.
    for src, dest in reversed(list(zip(original_sites, staged_sites, strict=True))):
        name = src[1].decode()
        if src[3] == dest[3]:
            continue
        require(name in TACTICS and digest(dest[3]) == TACTICS[name], 'unapproved tactic '+name)
        changed[name] = digest(dest[3])
        left, right = dest.span(3)
        restored = restored[:left]+src[3]+restored[right:]
    require(restored == original and changed == TACTICS, 'change outside three permitted proof bodies')
    if plan['last'] in PLANS:
        encoded = (json.dumps(plan, sort_keys=True, indent=2)+'\n').encode()
        require(digest(encoded) == PLANS[plan['last']], 'changed original plan')
    return dict(order=568, unit=UNIT, original_sha256=ORIGINAL, staged_sha256=STAGED,
                changed_proofs=list(TACTICS), quotation_sha256={
                    x['name']: x['quotation_sha256'] for x in plan['expected_exact_exports'][:5]},
                relation_sha256=RULE_SHA, statements_changed=0, proof_acceptance=False, full_port_complete=False)
