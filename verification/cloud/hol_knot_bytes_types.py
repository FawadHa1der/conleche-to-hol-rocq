"""Check closed nonrecursive datatypes and exact parser abbreviation transitions.

The caller authenticates source strings, witnesses and full adjacent states.
No names for hidden constructors are predicted or invented. Their signatures
and primitive bodies are determined by the original type clauses.
"""
from hashlib import sha256
import re

import hol_knot_abbrevs as a
from hol_knot_audit import _extension
from hol_knot_scan_types import body, layout, witnesses
from hol_knot_types import _definitions
from hol_stage2_inductives import _fun, _nested, _type
from hol_stage2_linux_audit_v1 import Decoder, _alpha, _same_terms, _term, require, unhex

NUM, DECL, NAME, ERROR, FAILURE = map(_type,('num','kdeclaration','kname','source_error','full_failure'))
PREPARED = (_type('list',DECL),NUM,_type('list',NAME))
SPECS = {
    'source_prepared': (
        'Source_preparation','source_preparedDecls',
        '53409e72c89d92f3ae0f3b6668880b567abca5139d49aaf404390964edff55b6',
        [('SourcePrepared',PREPARED)]),
    'source_byte_failure': (
        'Source_byte_pipeline','source_builtinPreludeE',
        '6859e07d636487347f4cecf1cb4c058382c17449744f9785688cbf7c35011a05',
        [('SourcePreludeFailure',(FAILURE,)),('SourceInputFailure',(FAILURE,)),('SourceCheckFailure',(ERROR,))]),
    'source_split_byte_failure': (
        'Source_split_bytes','source_splitRunStream',
        '26d8eedaa196a232041e9416ed782bb411f604d4090d64a8717c8d98594f238e',
        [('SourceSplitPreludeFailure',(FAILURE,)),('SourceSplitInputFailure',(FAILURE,)),
         ('SourceSplitCheckFailure',(ERROR,NUM))]),
}


def simple(row,clauses,digest,state,rhs,proofs):
    name = row['name']
    ty, slots = _type(name),layout(clauses)
    space = _type('recspace',_nested('prod',*slots))
    mk, dest = '_mk_'+name,'_dest_'+name
    constants = state['constants']
    keys = [row['unit']+'.'+name+suffix for suffix in ('_INDUCT','_RECURSION')]
    require(row['arity'] == state['types'][name] == 0 and row['witnesses'] == keys
            and sha256(row['quotation'].encode()).hexdigest() == row['quotation_sha256'] == digest
            and [(c['name'],c['tag'],c['arity']) for c in row['constructors']] ==
            [(c,i,len(fs)) for i,(c,fs) in enumerate(clauses)]
            and constants.get(mk) == _fun(space,ty) and constants.get(dest) == _fun(ty,space),
            'different datatype source or bijections ' + name)
    links = {}
    for i,(c,fields) in enumerate(clauses):
        alias = rhs.get(c)
        require(alias and alias[0] == 'c' and re.fullmatch(r'_[0-9]+',alias[1])
                and alias[1] not in links.values()
                and constants.get(c) == constants.get(alias[1]) == alias[2] == _fun(*fields,ty)
                and rhs.get(alias[1]) == _alpha(body(ty,slots,i,fields)), 'wrong constructor ' + c)
        links[c] = alias[1]
    for key,expected in zip(keys,witnesses(ty,clauses),strict=True):
        require(_term(proofs[key],state['types'],constants,0)['alpha'] == _alpha(expected),
                'wrong datatype witness ' + key)
    defined = [*links.values(),*links]
    return [mk,dest,*defined],defined,links


def verify(old,new,plan,proofs,heads):
    require(list(proofs) == plan['expected_type_witnesses'] and len(proofs) == 6
            and [row['name'] for row in plan['expected_type_bindings']] == list(SPECS),
            'wrong byte datatype witnesses')
    definitions = new['terms']['DEFINITION']
    n = len(definitions)-len(old['terms']['DEFINITION'])
    require(n == 78 and _extension(old,new,'type_rows') == [(k,0) for k in reversed(SPECS)],
            'wrong byte type order or primitive count')
    _same_terms(old['terms']['DEFINITION'],definitions[n:],'changed earlier definitions')
    for key in ('AXIOM','REWRITE'):
        _same_terms(old['terms'][key],new['terms'][key],'changed '+key)
    rhs = _definitions(definitions[:n],new['constants'])
    sequence,links,all_constants,all_definitions = {},{},[],[]
    for row in plan['expected_type_bindings']:
        unit,before,digest,clauses = SPECS[row['name']]
        require(row['unit'] == unit, 'different source module for '+row['name'])
        created,defined,names = simple(row,clauses,digest,new,rhs,proofs)
        links.update(names)
        sequence[before] = created,defined
    for head in heads:
        if head in sequence:
            created,defined = sequence.pop(head)
            all_constants.extend(created)
            all_definitions.extend(defined)
        all_constants.append(head)
        all_definitions.append(head)
    require(not sequence and len(set(all_constants)) == len(all_constants) == 84
            and [c for c,_ in _extension(old,new,'constant_rows')] == all_constants[::-1]
            and list(rhs) == all_definitions[::-1], 'wrong byte primitive registration order')
    delta = dict(new_types=dict.fromkeys(SPECS,0),new_constants=84,new_definitions=78,
                 constructor_links=links,bijections=sorted(set(all_constants)-set(all_definitions)),
                 witnesses=list(proofs),full_port_complete=False)
    return delta,{k:rhs[k] for k in heads}


def abbreviations(old,new,units,rows,tag,packet_unit=None):
    """Check the unchanged parser or exactly one packet abbreviation at its original load."""
    owner = 'Source_actual_cached_publication'
    require(packet_unit in (None,owner) and units.count(owner) == int(packet_unit is not None)
            and len(set(units)) == len(units), 'wrong publication unit boundary')
    table = {**a.PRIOR,a.PIN:a.PIN_TYPE}
    for state in (old,new):
        require(set(table).isdisjoint(state['types']) and a.PACKET not in state['types'],
                'unexpected kernel abbreviation')
        a.check_accessors(state)
    offset = 0

    def snapshot(phase,state):
        nonlocal offset
        for i,(key,ty) in enumerate(sorted(table.items())):
            require(offset < len(rows) and len(rows[offset]) == 5 and rows[offset][:4] ==
                    ['HABS_ROW',phase,str(i),key.encode().hex()], 'wrong abbreviation sequence ' + phase)
            decoder = Decoder(unhex(rows[offset][4]),state['types'])
            require(decoder.ty() == ty,'different parser abbreviation ' + key)
            decoder.finish()
            offset += 1
        require(offset < len(rows) and rows[offset] == ['HABS_END',phase,str(len(table))],
                'incomplete abbreviation snapshot ' + phase)
        offset += 1

    snapshot('BEFORE',old)
    retained = []
    for unit in units:
        require(offset < len(rows) and rows[offset] == [tag+'LOADING',unit],'missing unit before parser check')
        retained.append(rows[offset])
        offset += 1
        while offset < len(rows) and not rows[offset][0].startswith('HABS_'):
            require(rows[offset][0] not in (tag+'UNITS',tag+'LOADING'), 'missing parser check ' + unit)
            retained.append(rows[offset])
            offset += 1
        if unit == packet_unit:
            table[a.PACKET] = a.PACKET_TYPE
        snapshot(unit,new)
        require(offset < len(rows) and rows[offset][:2] == [tag+'UNITS',unit], 'missing unit registry')
        retained.append(rows[offset])
        offset += 1
    require(offset == len(rows),'extra byte events')
    return retained,dict(snapshots=len(units)+1,added=[a.PACKET] if packet_unit else [],
                         final_names=sorted(table),full_port_complete=False)
