"""Source-only planning for one contiguous segment of the HOL knot, through row 567.

The pinned catalog and provider checks come from hol_knot_sources. This module
accounts for the additional source forms after row 166. No HOL code runs.
"""
from collections import Counter
import hashlib
import sys
import re

import hol_knot_sources as base
from hol_knot_sources import PLAN, local, ml_names, read, require, source_text

PIN_UNIT = 'Source_nat_wf_pins'
PIN_SHA = 'a30ede0a3fad13ad43d65cfa21fad5fdfce53f33e32987eacbd18a9693bd464c'
PIN_DECL = re.compile(r'^new_type_abbrev\("nat_pin_set",\x60(:[^\x60]+)\x60\);;$', re.M)
DIRECT = {
    'Source_argument_point': 'SOURCE_RED_ARGUMENT_NONPOINT',
    'Source_nat_knot_reduction': 'SOURCE_NAT_KNOT_RUN_SOUND',
    'Source_argument_certified': 'SOURCE_RED_ARGUMENT_CERTIFIED',
    'Source_quot_knot_reduction': 'SOURCE_QUOT_LIFT_KNOT_RUN_SOUND',
}
HEADS = {
    'Eq_rule_values.EQ_RULE_TOWER': 'eq_ruleTower',
    'Eq_rule_values.EQ_RULE_TOWER_TYPE': 'eq_ruleTowerType',
    'Eq_iota_reduction.EQ_INTERPRETATION': 'EqInterpretation',
}
SHARED = {'Source_full_decl_scope', 'Source_resolution_declaration_store',
          'Source_resolution_declaration_growth', 'Source_resolution_eta_fold'}
LOCAL = 'Source_constructor_reading_parts'
NESTED = 'Source_eta_fabrication_value'
READCONST = r"""  let readconst=prove
   (`!d c us. source_readAt d(EConst c us)=EConst c us`,
    REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN]) in"""


def abbreviation(source):
    quotes = PIN_DECL.findall(source)
    require(len(quotes) == 1 and hashlib.sha256(quotes[0].encode()).hexdigest() == PIN_SHA,
            'wrong nat_pin_set registration')
    return {'unit': PIN_UNIT, 'order': 167, 'name': 'nat_pin_set',
            'quotation': quotes[0], 'quotation_sha256': PIN_SHA}


def bindings(row, source, plain):
    """Count each extra registration and preserve all original theorem quotations."""
    unit = row['unit']
    require(not re.search(r'\bremove_type_abbrev\b', plain), 'abbreviation removal ' + unit)
    if unit == PIN_UNIT:
        abbreviation(source)
        require(len(re.findall(r'\bnew_type_abbrev\b', plain)) == 1,
                'wrong abbreviation count')
        # Already checked separately. All other operations use the base checker.
        plain = re.sub(r'\bnew_type_abbrev\b', ' ', plain)
    if unit == NESTED:
        require(source.count(READCONST) == 1 and source.count('readconst') == 2
                and len(re.findall(r'^  let readconst=prove$', plain, re.M)) == 1,
                'unexpected local proof')
        plain = re.sub(r'^  let readconst=prove$', ' ', plain, flags=re.M)
    if unit in DIRECT:
        name = DIRECT[unit]
        forms = base.QUOTED.findall(source)
        require(not row['export_arrays'] and not row['standard_export_array_found']
                and ml_names(plain) == Counter([name]) and len(forms) == 1
                and forms[0][0] == name and forms[0][1].startswith('prove')
                and re.findall(r'\b(?:prove|define|define_type|new_\w+|mk_thm)\b', plain) == ['prove']
                and plain.count('if hyp ' + name + '<>[]') == 1,
                'unexpected singleton export ' + unit)
        quote = forms[0][2]
        return [dict(unit=unit, name=unit + '.' + name, local_name=name, export_array=None,
                     quotation=quote, quotation_sha256=hashlib.sha256(quote.encode()).hexdigest())], [], []
    if unit not in ('Eq_rule_values', 'Eq_iota_reduction'):
        return base.bindings(row, source, plain)
    # The equality units have direct, non-source_ heads. Check their exact
    # defining equations here, then validate the export arrays independently.
    declarations = []
    for n, form, quote in base.QUOTED.findall(source):
        if form.startswith('prove'):
            continue
        full = unit + '.' + n
        head = HEADS.get(full)
        require(form == 'new_definition' and head and quote.startswith(head + ' '),
                'unexpected equality declaration ' + full)
        declarations.append(dict(name=full, unit=unit, local_name=n, kind=form, head=head,
                                 quotation=quote, quotation_sha256=hashlib.sha256(quote.encode()).hexdigest()))
    require([d['name'] for d in declarations] == [n for n in HEADS if n.startswith(unit + '.')]
            and len(re.findall(r'\bnew_definition\b', plain)) == len(declarations),
            'incomplete equality declarations ' + unit)
    # Mask only the three accounted constructor operations in the selector
    # views. The compiler inputs and auditor quotations remain byte-exact.
    proofs, remaining, types = base.bindings(row, re.sub(r'\bnew_definition\b', ' ', source),
                                            re.sub(r'\bnew_definition\b', ' ', plain))
    require(not remaining and not types, 'extra equality registrations')
    return proofs, declarations, []


def visibility(row, plain, names, get):
    """Resolve only the five observed collisions, retaining provider evidence."""
    unit = row['unit']
    if unit in SHARED:
        sym = 'SOURCE_CHECK_CONSTANT_UNIT'
        chosen, other = 'Source_trust_stage', 'Source_block_formers'
        def statement(u):
            matches = [q for name, form, q in base.QUOTED.findall(get(u)[0])
                       if name == sym and form.startswith('prove')]
            require(len(matches) == 1, 'missing shared provider ' + u)
            return matches[0]
        require({u for u in names if sym in names[u]} == {chosen, other}
                and statement(chosen) == statement(other)
                and 'SOURCE_CHECK_OPAQUE_STAGE_RUN' in plain,
                'unreviewed shared theorem ' + unit)
        reason = 'identical quotations, only Source_trust_stage supplies the other required theorem'
    elif unit == LOCAL:
        sym, chosen, other = 'SOURCE_READ_CTOR_NO_HOLES', unit, 'Source_hole_telescope'
        require({u for u in names if sym in names[u]} == {chosen, other}
                and len(re.findall(r'\b' + sym + r'\b', plain)) == 2
                and plain.index(sym) == plain.index('let ' + sym) + 4
                and plain.rindex(sym) > plain.index('let source_constructor_reading_parts_theorems'),
                'unexpected local binding')
        reason = 'the only reference is in the export array after the local binding'
    else:
        return base.visibility(row, plain, names)
    names = dict(names)
    names[other] = names[other].copy()
    del names[other][sym]
    result = base.visibility(row, plain, names)
    opens = result['candidate_additional_opens']
    require((unit == LOCAL and other in opens) or
            (unit in SHARED and chosen in opens and other not in opens),
            'unexpected resolved opens ' + unit)
    result['resolution'] = dict(symbol=sym, chosen=chosen, other=other, reason=reason)
    return result


def select(first, last, available, inputs=None):
    require(65 <= first <= last <= 567, 'invalid row range for abbreviation segment')
    return base.select(first, last, available, inputs, segment=sys.modules[__name__])
