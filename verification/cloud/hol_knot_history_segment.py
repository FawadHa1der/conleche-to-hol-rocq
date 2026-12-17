"""Check rows 1002–1128 and finish the four delayed recursor-history modules.

Keep catalog IDs for all source and binding checks. Use execution slots only
when invoking the original dense observer. The enclosing driver authenticates
the predecessor, the source files, all commands and both adjacent states.
"""
from hashlib import sha256
import json
from pathlib import Path

import hol_knot_decoder_schedule as previous
import hol_knot_semantic_order as semantic
from hol_knot_decoder_schedule import decoder, irun, knot, require

sources = irun.sources
FIRST, LAST, SLOT = 1002, 1128, 998
TAG = 'HISTORY_'
AUDITOR, TERMINAL = 'Native_history_export_audit', 'Native_history_end'
PROTOCOL = (TAG, 'HABS_')
PLAN = '48ea86f24d02ca1c95ca386e1edbda39909ab6bf7ce522cd2694fa4e5ac67ba2'
OBSERVER = '8fb6073e62c33bcb84f49de8ce41cc68a130b05509a1e9255d9c684e037180f5'
CONTINUATION = '7d49c4150f6f9a98c20de9665c0a62675f79b1c99551dd3cfb065f582cb7007f'


def coverage():
    return dict(deferred_orders=[], restored_orders=list(semantic.DELAY), contiguous_through=LAST)


def digest(plan):
    return sha256((json.dumps(plan, indent=2, sort_keys=True) + '\n').encode()).hexdigest()


def execution_view(plan):
    """Original catalog IDs remain on disk and in every source audit."""
    require(digest(plan) == PLAN and plan['first'] == FIRST and plan['last'] == LAST
            and [r['order'] for r in plan['ordered_sources']] ==
            list(range(FIRST, LAST+1)) + list(semantic.DELAY)
            and all(plan[k] == v for k,v in coverage().items()), 'changed history plan')
    dense = semantic.execution_view(dict(plan, first=SLOT))
    sources.check_plan(dense)
    require(not irun.support(dense) and not irun.audit.names(dense)
            and not dense['expected_inductive_bindings'] and not dense['expected_type_bindings']
            and not dense['expected_type_witnesses'] and not dense['expected_abbreviations']
            and len(dense['ordered_sources']) == 131 and len(dense['expected_exact_exports']) == 261
            and len(dense['expected_exact_declaration_bindings']) == 16,
            'unexpected history operations')
    return dense


def registry(prior, plan, units):
    rows = previous.catalogue()
    ids = {row['unit']:row['order'] for row in rows}
    require(previous.DEFER == semantic.DELAY and prior[-2:] == [decoder.AUDITOR, decoder.TERMINAL]
            and [ids[u] for u in prior if u in ids] == semantic.schedule(1, SLOT-1)
            and units == [r['unit'] for r in plan['ordered_sources']] + [AUDITOR, TERMINAL]
            and [ids[u] for u in units[:-2]] == semantic.schedule(SLOT, LAST)
            and units[-6:-2] == list(previous.DEFERRED)
            and len({u.lower() for u in prior + units}) == len(prior + units),
            'incorrect history registry')
    available = set(prior)
    for row in plan['ordered_sources']:
        unit = row['unit']
        candidate = plan['interface_plan']['source_visibility_candidates'][unit]
        require(not candidate['unresolved'] and set(candidate['candidate_additional_opens'])
                <= set(row['dependency_units']) <= available, 'missing compiler input ' + unit)
        if row['order'] in (603, 612):
            require(all(rows[i-1]['unit'] in available for i in semantic.FUTURE.values()),
                    'missing HOL definition before ' + unit)
        available.add(unit)
    require({ids[u] for u in available if u in ids} == set(range(1, LAST+1)),
            'incomplete catalog prefix')


def render(plan):
    text = irun.render(execution_view(plan))
    a, b = b'Printf.printf "IRUN_', b'print_endline "IRUN_COMPLETE"'
    require(text.count(a) == 4 and text.count(b) == 1, 'wrong observer template')
    text = text.replace(a,b'Printf.printf "HISTORY_').replace(b,b'print_endline "HISTORY_COMPLETE"')
    require(sha256(text).hexdigest() == OBSERVER, 'changed history observer')
    return text


def continuation(plan, units):
    execution_view(plan)
    require(units == [r['unit'] for r in plan['ordered_sources']] + [AUDITOR, TERMINAL],
            'wrong continuation order')
    text = irun.continuation(plan, units)
    a,b = b'Printf.printf "IRUN_', b'emit_state "IRUN"'
    require(text.count(a) == 4 and text.count(b) == 1 and text.count(b'if List.mem name [] then') == 1
            and text.count(b'check_state ();\n    observe_relations name;') == 1
            and text.count(b'checked_abbrevs name;') == 1, 'wrong continuation template')
    text = text.replace(a,b'Printf.printf "HISTORY_').replace(b,b'emit_state "HISTORY"')
    require(sha256(text).hexdigest() == CONTINUATION, 'changed history continuation')
    return text


def extension(prior, inputs):
    """Pin the full source range once, then project exactly the remaining modules."""
    rows = previous.catalogue()
    names = {r['unit'] for r in rows}
    external = [u for u in prior if u not in names]
    canonical = sources.select(603, LAST, [r['unit'] for r in rows[:602]] + external, inputs)
    sources.source_bindings(sources.base.ROOT / 'hol-light', canonical)
    window = semantic.select_window(SLOT, LAST, prior, canonical, inputs)
    plan = dict(window, first=FIRST, **coverage())
    units = [row['unit'] for row in plan['ordered_sources']] + [AUDITOR,TERMINAL]
    registry(prior, plan, units)
    files, opens = {}, {}
    for row in plan['ordered_sources']:
        unit, src = row['unit'], row['source']
        files[unit.lower()+'.ml'] = sources.base.read(sources.base.local(src['path']), src['sha256'], inputs)
        opens[unit] = list(plan['interface_plan']['source_visibility_candidates'][unit]['candidate_additional_opens'])
    files[AUDITOR.lower()+'.ml'] = render(plan)
    files[TERMINAL.lower()+'.ml'] = b'let () = print_endline "HISTORY_END"\n'
    return plan, files, units, opens


def staged_bindings(build, plan):
    """Check every source byte and each original binding in actual initializer order."""
    execution_view(plan)
    sources.normal_bindings(build, plan)
    archive = previous.catalogue()
    actual = ([], [], [])
    for row in plan['ordered_sources']:
        name, src = row['unit'], row['source']
        original = archive[row['order']-1]
        require(original['unit'] == name and original['host_source'] == src['path']
                and original['host_source_sha256'] == src['historical_sha256'] == src['sha256']
                and original['export_arrays'] == row['original_export_arrays'],
                'wrong historical source ' + name)
        path = Path(build) / (name.lower()+'.ml')
        require(path.resolve(strict=True) == path, 'aliased staged file')
        data = sources.base.read(path,src['sha256'],{})
        require(data == sources.base.read(sources.base.local(src['path']),src['sha256'],{}),
                'staged source differs ' + name)
        pairs = sources.bindings(original,*sources.base.source_text(data,name))
        for dest, entries in zip(actual, pairs, strict=True):
            dest.extend(entries)
    for table, entries in zip(('expected_exact_exports','expected_exact_declaration_bindings',
                               'expected_type_bindings'), actual, strict=True):
        require(plan[table] == entries, 'wrong staged history bindings ' + table)


def audit_records(old, new, plan, rows, prior, units):
    """Verify both recursor-history changes and the full ordinary kernel delta."""
    execution_view(plan)
    registry(prior, plan, units)
    decoder._inherited(old)
    decoder._inherited(new)
    require(previous.DEFERRED_HEADS.isdisjoint(old['constants'])
            and previous.DEFERRED_HEADS <= new['constants'].keys()
            and semantic.FUTURE.keys() <= new['constants'].keys()
            and all((symbol in old['constants']) == (owner <= 1001)
                    for symbol,owner in semantic.FUTURE.items()), 'wrong recursor-history boundary')
    records, summary = irun.abbrevs.audit(rows, old, new, units, plan, TAG)
    result = knot.audit_records(old, new, plan, records, prior, units, AUDITOR, TERMINAL, TAG)
    delta = result['registrations']
    require(not result['witnesses'] and delta['new_types'] == {}
            and delta['new_constants'] == delta['new_definitions'] == 16 and summary['snapshots'] == 134,
            'unaccounted history registrations or snapshots')
    result.update(abbreviations=summary, auxiliary_witnesses={},
                  combined_registrations=dict(new_constants=16, new_definitions=16,
                                              auxiliaries=[], types=[], relations=[]))
    return result
