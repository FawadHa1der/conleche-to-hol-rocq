"""Mandatory checked GoodB expansion in the full 1393–1404 continuation.

The isolated experiment supplies a comparison digest only. Every proof
and registration below must be reproduced in the actual prior state. No
isolated kernel, typed signature, or experiment result is used as input.
"""
from hashlib import sha256
import json

import hol_knot_committed_segment as base
import hol_committed_publication as publication
from hol_knot_committed_segment import (FIRST, LAST, TAG, PROTOCOL, AUDITOR, TERMINAL,
                                        model, reg, norm, tactics, irun, knot, semantic,
                                        history, previous, tail)
from hol_stage2_linux_audit_v1 import BOOL, require

PLAN = '79338432184d21bfacee8db23c0a69c0d69e6f88c22879756588071d7f8bae19'
OBSERVER = '6d1b46696dec75ce618887b7bbbb084d8f18275c4e1a12d20497810c3c1909ac'
CONTINUATION = '662499311fce5af63e1a3b08732daa8adbe5e52eef4af8535379603d7f91a995'
REGISTERED_BODY_SHA256 = 'a7209244da787decf9e41cf6bc56ba9fcc724173e065818ee512c954451f2d8f'
SIGNATURES = {
    'source_andPinOk': model._fun(model.DECL,BOOL),
    'source_frozenCommitOK': model._fun(model.BASE,model.SLOTS,model.NUM,model.CS,model.TABLES,BOOL),
    'source_indexedVisible': model._fun(model.FE,model.NUM),
    model.WORKER: model.WORKER_TYPE,
    'source_indexedWorkerView': model._fun(model.BASE,model.SLOTS,model.NUM,model.FE),
    'source_indexedDelta': model._fun(model.FE,model.CS,model.TABLES,model.FE),
    'source_indexedPushPending': model._fun(model.PEND,model.NUM,model.NUM,model.GROUP,model.PEND),
}


def summary():
    return dict(inductive_relations=[model.HEAD], relation_witnesses=7,
                registered_body_sha256=REGISTERED_BODY_SHA256,
                deferred_orders=[], contiguous_through=LAST, diagnostic_normalization=True,
                generated_bindings=4, renamed_quotations=0, source_changes=2, statements_changed=0,
                changed_modules=[reg.UNIT,reg.OWNER],
                tactic_changes=[*tactics.NAMES,*(r[0] for r in publication.SITES)],
                original_source_sha256={reg.UNIT:tactics.ORIGINAL[FIRST],reg.OWNER:publication.ORIGINAL},
                staged_source_sha256={reg.UNIT:norm.SHA256,reg.OWNER:publication.STAGED[True]})


def body_digest(body):
    return sha256(json.dumps(body,separators=(',',':')).encode()).hexdigest()


def check_plan(plan):
    base.check_plan(plan)
    require(plan['committed_normalization'] is True and history.digest(plan) == PLAN
            and plan['staged_trace_sha256'] == norm.SHA256
            and reg.names(plan) == [*reg.ORIGINAL,*reg.EXPANDED,reg.EQUIV,*plan['expected_type_witnesses']]
            and reg.registered(plan) == reg.EXPANDED and len(reg.names(plan)) == 13
            and reg.OWNER == publication.UNIT
            and body_digest(model._alpha(model.model()[1][0])) == REGISTERED_BODY_SHA256,
            'wrong committed normalization or independent model')
    for row in plan['ordered_sources'][:2]:
        src = row['source']
        require(src['sha256'] == src['historical_sha256'] == summary()['original_source_sha256'][row['unit']],
                'different original closure or publication source')


def selection(prior,inputs):
    plan = base.selection(prior,inputs,normalized=True)
    check_plan(plan)
    return plan


def registry(prior,plan,units):
    check_plan(plan)
    base.registry(prior,plan,units)


def render(plan):
    check_plan(plan)
    result = base.render(plan)
    require(sha256(result).hexdigest() == OBSERVER, 'wrong normalized witness observer')
    return result


def continuation(plan,units):
    check_plan(plan)
    result = base.continuation(plan,units)
    require(sha256(result).hexdigest() == CONTINUATION, 'wrong normalized continuation')
    return result


def extension(prior,inputs):
    plan,files,units,opens = base.extension(prior,inputs,normalized=True)
    check_plan(plan)
    key = reg.OWNER.lower()+'.ml'
    files[key] = publication.repair(files[key],step=True)
    require(files[AUDITOR.lower()+'.ml'] == render(plan)
            and all(sha256(files[unit.lower()+'.ml']).hexdigest() == digest
                    for unit,digest in summary()['staged_source_sha256'].items()),
            'normalized staging differs')
    return plan,files,units,opens


def staged_bindings(build,plan):
    """Check the exact live proof bindings, then invert both reviewed files."""
    check_plan(plan)
    irun.sources.normal_bindings(build,plan)
    archive = semantic.root({})['ordered_units']
    exp,dec,ty = [],[],[]
    for row in plan['ordered_sources']:
        i,unit,src = row['order'],row['unit'],row['source']
        original = archive[i-1]
        path = build/(unit.lower()+'.ml')
        require(path.resolve(strict=True) == path and original['unit'] == unit
                and original['host_source'] == src['path']
                and original['host_source_sha256'] == src['historical_sha256'] == src['sha256']
                and original['export_arrays'] == row['original_export_arrays'],'wrong source ' + unit)
        data = path.read_bytes()
        if i == FIRST:
            data = norm.restore(data)
            require([reg.source(data)] == plan['expected_inductive_bindings'],'wrong induction source')
        if i == FIRST+1:
            data = publication.restore(data,step=True)
            require([reg.packet(data)] == plan['expected_abbreviations'],'wrong publication source')
        require(data == tail.base.read(tail.base.local(src['path']),src['sha256'],{}),
                'failed source inversion ' + unit)
        clean,masked = tail.base.source_text(data,unit)
        for dest,entries in zip((exp,dec,ty),tail.bindings(original,clean,masked),strict=True):
            dest.extend(entries)
    require(exp == plan['expected_exact_exports'] and dec == plan['expected_exact_declaration_bindings']
            and ty == plan['expected_type_bindings'],'changed normalized source bindings')


def audit_records(old,new,plan,rows,prior,units):
    check_plan(plan)
    require(all(old['constants'].get(name) == new['constants'].get(name) == ty
                for name,ty in SIGNATURES.items()), 'different committed dependency signatures')
    # The base checks each parse, primitive definition, inductive constant,
    # type, constructor and equality bridge. It also checks that the actual
    # registry contains the expanded triple in the required position.
    report = base.audit_records(old,new,plan,rows,prior,units)
    delta = report['registrations']
    names = reg.names(plan)
    require(report['diagnostic_normalization'] is True
            and list(report['auxiliary_witnesses']) == delta['witnesses'] == names
            and list(report['witnesses']) == plan['expected_type_witnesses']
            and delta['registered_witnesses'] == reg.EXPANDED and delta['relations'] == [model.HEAD]
            and (delta['new_constants'],delta['new_definitions']) == (121,115),
            'missing normalized witnesses or registrations')
    # Hash the observed primitive right-hand side, independently of model().
    definitions = new['terms']['DEFINITION'][:delta['new_definitions']]
    matches = [x['alpha'][2] for x in definitions if x['alpha'][1][2][1] == model.HEAD]
    require(len(matches) == 1 and body_digest(matches[0]) == REGISTERED_BODY_SHA256,
            'different observed induction body')
    report['registered_body_sha256'] = delta['registered_body_sha256'] = body_digest(matches[0])
    return report
