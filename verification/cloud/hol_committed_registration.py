"""Exact source and registry checks for the committed trace and publication forms.

The caller must authenticate every input, the ordered replay and the decoded
states. The two GoodB successes in an accepted step mean a worker success
and a computed guard. No hypothesis of a successful guard is discarded.
"""
from hashlib import sha256
import re

import hol_knot_bytes_types as types
import hol_knot_tail_sources as tail
import hol_committed_tactics as tactics
import hol_committed_normalization as norm
import hol_committed_model as model
from hol_knot_abbrevs import PACKET, PACKET_TYPE
from hol_knot_audit import _extension
from hol_knot_types import _definitions
from hol_stage2_inductives import _type
from hol_stage2_linux_audit_v1 import BOOL, _same_terms, _term, require

UNIT = tactics.UNIT
OWNER = 'Source_actual_cached_publication'
ORIGINAL = [UNIT + '.' + name for name in norm.ORIGINAL_NAMES]
EXPANDED = [UNIT + '.' + name for name in norm.CLOSED_NAMES]
EQUIV = UNIT + '.' + norm.EQUIV
SURFACE = [UNIT + '.' + name for name in ('SOURCE_ACTUAL_CACHED_GOOD_B_SUCCESS', *tactics.NAMES)]
NUM, SLOT = model.NUM, model.SLOT
RESULT = _type('source_pub_result')
MAYBE_PACKET = _type('option', PACKET_TYPE)
SPECS = {
    'source_pub_result': (
        'source_pubWorkerResult', '8a075fca79a55daa4529c93ef3916ece964872f07f3b492e366003877e1cb4ad',
        [('SourcePubMissing', ()), ('SourcePubResult', (model.RESULT,))]),
    'source_pub_cell': (
        'source_pubOwner', '482acbd083548224910f67d2fc3718de65202884e2fb4007edec2fc63b9a8986',
        [('SourcePubCell', (_type('option', NUM), NUM, _type('option', RESULT),
                           _type('option', SLOT), MAYBE_PACKET))]),
    'source_pub_event': (
        'source_pubStep', '43508af24372bed1e1b35893e5cdb13fc4686b2ec71572b6d798c5f7884d37b0',
        [('SourcePubTake', (NUM, NUM, BOOL)), ('SourcePubEvaluate', (NUM, NUM)),
         ('SourcePubMarkResult', (NUM, NUM)), ('SourcePubMarkSlot', (NUM, NUM)),
         ('SourcePubNoMark', (NUM, NUM)), ('SourcePubResolveSlot', (NUM, NUM)),
         ('SourcePubCheck', (NUM, NUM)), ('SourcePubStore', (NUM, NUM)),
         ('SourcePubRead', (NUM, MAYBE_PACKET)), ('SourcePubCancel', (NUM,)),
         ('SourcePubReturn', (NUM, NUM, PACKET_TYPE)), ('SourcePubThrow', (NUM,)),
         ('SourcePubForce', (NUM, SLOT))]),
}


def source(data):
    require(sha256(data).hexdigest() == tactics.ORIGINAL[1393], 'different original induction source')
    clean, plain = tail.base.source_text(data, UNIT)
    found = list(tail.TRIPLE.finditer(clean))
    require(len(found) == 1 and list(found[0].groups()[:3]) == norm.ORIGINAL_NAMES
            and tail.sha(found[0][4]) == tail.COMMITTED and plain.count('new_inductive_definition') == 1,
            'different inductive binding')
    prefix = tail.base.QUOTED.findall(clean[:found[0].start()])
    require([name for name, _, _ in prefix] == ['SOURCE_ACTUAL_CACHED_GOOD_B',
            'SOURCE_ACTUAL_CACHED_GOOD_B_SUCCESS', 'SOURCE_ACTUAL_CACHED_GOOD_COMMIT']
            and prefix[0][1] == 'new_definition'
            and tail.sha(prefix[0][2]) == '3917e1ee13b625d65465bf1a4d4bd518155002882063c28163f21cd76d341812'
            and tail.sha(prefix[1][2]) == '7904e0bf27b829e14c3d350fd64fd76496bc13c18fb9b176a15093c5e34a837d',
            'changed prerequisites or reordered commitment')
    return dict(order=1393, unit=UNIT, head=model.HEAD, kind='new_inductive_definition',
                quotation=found[0][4], quotation_sha256=tail.COMMITTED, witnesses=ORIGINAL)


def packet(data):
    clean, plain = tail.base.source_text(data, OWNER)
    forms = tail.base.DATATYPE.findall(clean)
    require(clean.count(tail.PACKET) == plain.count('new_type_abbrev') == 1
            and [name for name,_,_ in forms] == [n + '_INDUCT' for n in SPECS]
            and clean.index(forms[0][2]) < clean.index(tail.PACKET) <
                clean.index('let SOURCE_PUB_WORKER_RESULT = new_definition') < clean.index(forms[1][2]),
            'different source_pub_packet boundary')
    return dict(order=1394, unit=OWNER, name=PACKET, source=tail.PACKET, sha256=tail.sha(tail.PACKET))


def names(plan):
    diagnostic = [*EXPANDED,EQUIV] if plan['committed_normalization'] else []
    return ORIGINAL + diagnostic + plan['expected_type_witnesses']


def registered(plan):
    return EXPANDED if plan['committed_normalization'] else ORIGINAL


def verify(old, new, plan, proofs, heads, surface):
    normalized = plan['committed_normalization']
    require(list(proofs) == names(plan) and list(surface) == SURFACE
            and old['constants'][model.WORKER] == model.WORKER_TYPE
            and model.GOOD not in old['constants'] and model.HEAD not in old['constants']
            and [row['name'] for row in plan['expected_type_bindings']] == list(SPECS),
            'unexpected incoming state, witness sequence or datatype selection')
    require(len(set(heads)) == len(heads) == 82 and heads[:2] == [model.GOOD, 'source_pubWorkerResult'],
            'wrong ordinary registration order')
    prior, current = old['terms']['DEFINITION'], new['terms']['DEFINITION']
    count = len(current) - len(prior)
    require(count == 115 and _extension(old,new,'type_rows') == [(n,0) for n in reversed(SPECS)],
            'unexpected publication type order or definition count')
    _same_terms(prior, current[count:], 'changed prior definitions')
    for key in ('AXIOM', 'REWRITE'):
        _same_terms(old['terms'][key], new['terms'][key], 'changed ' + key)
    rhs = _definitions(current[:count], new['constants'])
    model.check_registered(new, rhs, [proofs[n] for n in registered(plan)], normalized=normalized)
    model.check_surface(new, list(surface.values()))
    if normalized:
        model.check_bridge(new, [proofs[n] for n in ORIGINAL], proofs[EQUIV])
        # All four theorems were derived from the same open source term.
        errors = [model.generated(_term(proofs[n], new['types'], new['constants'], 0)['alpha'])
                  for n in ORIGINAL + [EQUIV]]
        require(all(err == errors[0] and len(err) == 1 for err in errors), 'changed bridge type identity')
    before, links = {}, {}
    for row in plan['expected_type_bindings']:
        anchor, digest, clauses = SPECS[row['name']]
        require(row['unit'] == OWNER and anchor not in before, 'wrong publication declaration anchor')
        created, defined, aliases = types.simple(row, clauses, digest, new, rhs, proofs)
        links.update(aliases)
        before[anchor] = created, defined
    # GoodB is a primitive registration BEFORE the relation at row 1393.
    constants, definitions = [], []
    for head in heads:
        if head in before:
            created, defined = before.pop(head)
            constants.extend(created)
            definitions.extend(defined)
        constants.append(head)
        definitions.append(head)
        if head == model.GOOD:
            constants.append(model.HEAD)
            definitions.append(model.HEAD)
    require(not before and len(set(constants)) == len(constants) == 121 and len(links) == 16
            and [n for n,_ in _extension(old,new,'constant_rows')] == constants[::-1]
            and list(rhs) == definitions[::-1], 'different publication extension order')
    delta = dict(new_types=dict.fromkeys(SPECS, 0), new_constants=len(constants),
                 new_definitions=count, constructor_links=links, witnesses=list(proofs),
                 bijections=sorted(set(constants)-set(definitions)), relations=[model.HEAD],
                 registered_witnesses=registered(plan), full_port_complete=False)
    return delta, {k:rhs[k] for k in heads}
