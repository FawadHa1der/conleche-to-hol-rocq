"""Synthetic protocol-only fixture for independent negative tests.

Only the typed relation and publication constructor witnesses are modeled.
Unrelated proofs and ordinary equations are dummies. Never run under HOL,
load as evidence or consume as a proof or registration result.
"""
from copy import deepcopy
import unittest

from hol_stage2_inductives import _all, _app, _bind, _eq, _fun, _nested, _type
from hol_stage2_linux_audit_v1 import BOOL, _alpha
from test_hol_knot_scan_schedule import raw
from test_hol_knot_scan_stream import recursive
import test_hol_committed_static as static
from test_hol_committed_static import r, m, encode_term, symbolic_state, packet_state, packet_fixture
import hol_knot_committed_normalized as s


def complete():
    static.Static.setUpClass()
    prior = static.Static.prior
    plan,_,units,_ = s.extension(prior,{})
    orig,norm,eq,surface = m.model()
    old = symbolic_state()
    old['constants'].update(packet_state()['constants'])
    old['constants']['@'] = _fun(_fun(('var','A'),BOOL),('var','A'))
    true = ('c','T',BOOL)
    encode_term(true,old)
    for term in (*orig[1],*norm[1],eq,*surface):
        encode_term(term,old)
    del old['constants'][m.HEAD], old['constants'][m.GOOD]
    old['types'].update({key:0 for key in s.previous.types.SPECS})
    for name,(_,_,ty,_) in s.base.scan.types.SCHEMAS.items():
        old['types'][name] = len(ty[2])
    old['types'].update(packet_fixture(units,r.OWNER)[0]['types'])
    old['constants'].update(dict.fromkeys(set(s.base.split.RELATIONS) | set(s.previous.previous.previous.HISTORY_HEADS)
                                           | set(s.semantic.FUTURE),BOOL))
    ty,body,_ = s.irun.audit.relation(568)
    old['constants']['source_fueledRun'] = ty
    initial = dict(free_variables=0,alpha=_alpha(_eq(ty,('c','source_fueledRun',ty),body)))
    old['terms'] = dict(DEFINITION=[initial],AXIOM=[],REWRITE=[])
    old['type_rows'],old['constant_rows'] = list(old['types'].items()),list(old['constants'].items())
    new = deepcopy(old)
    by_name = dict(zip(r.SURFACE,surface,strict=True))
    proofs = dict(zip(r.ORIGINAL + r.EXPANDED + [r.EQUIV],list(map(raw,(*orig[1],*norm[1],eq))),strict=True))

    def register(name,ty,rhs=None):
        assert name not in new['constants'], name
        new['constants'][name] = ty
        new['constant_rows'].insert(0,(name,ty))
        if rhs is not None:
            proposition = _eq(ty,('c',name,ty),rhs)
            new['terms']['DEFINITION'].insert(0,dict(free_variables=0,alpha=_alpha(proposition)))

    def datatype(name,clauses):
        ty = _type(name)
        new['type_rows'].insert(0,(name,0))
        new['types'][name] = 0
        slots = r.types.layout(clauses)
        space = _type('recspace',_nested('prod',*slots))
        register('_mk_'+name,_fun(space,ty))
        register('_dest_'+name,_fun(ty,space))
        aliases = []
        for i,(constructor,fields) in enumerate(clauses):
            hidden = '_'+str(23000 + len(new['constant_rows']))
            schema = _fun(*fields,ty)
            register(hidden,schema,r.types.body(ty,slots,i,fields))
            aliases.append((constructor,schema,('c',hidden,schema)))
        for row in aliases:
            register(*row)
        for suffix,w in zip(('_INDUCT','_RECURSION'),r.types.witnesses(ty,clauses),strict=True):
            proofs[r.OWNER+'.'+name+suffix] = encode_term(w,new)

    tag = s.TAG
    audit = []
    for item in plan['expected_exact_exports']:
        label = item['name']
        statement = raw(by_name.get(label,true))
        audit.append([tag+'EXPORT',label,'0','0',statement,statement])
    for row in plan['expected_exact_declaration_bindings']:
        name, label = row['head'],row['name']
        for type_name,(before,_,clauses) in r.SPECS.items():
            if before == name:
                datatype(type_name,clauses)
        if name == m.GOOD:
            ty = m.good_type(m.ERR_VAR,m.GROUP_VAR)
            tmp,args = ty,[]
            while tmp != BOOL:
                args.append(('v','x'+str(len(args)),tmp[2][0]))
                tmp=tmp[2][1]
            rhs = _bind(None,args,true)
            claim = _all(args,_eq(BOOL,_app(('c',name,ty),*args),true))
        elif row['kind'] == 'new_recursive_definition':
            ty,rhs,claim,opened,parsed = recursive(name,False)
            audit.append([tag+'HEAD',label,name,raw(opened)])
        else:
            ty,rhs,claim = BOOL,true,_eq(BOOL,('c',name,BOOL),true)
        register(name,ty,rhs)
        encoded=encode_term(claim,new)
        audit.append([tag+'DECLARATION',label,'0','0',encoded,encoded])
        if name == m.GOOD:
            register(m.HEAD,m.HEAD_TYPE,norm[0])
    def open_head(tree):
        if tree == ('c',m.HEAD,m.HEAD_TYPE):
            return ('v',m.HEAD,m.HEAD_TYPE)
        return tuple(open_head(x) for x in tree) if isinstance(tree,tuple) else tree
    raw_original = orig[1][0]
    parsed = m.substitute(raw_original,{'?0':'?38'})
    audit.append([tag+'HEAD',r.ORIGINAL[0],m.HEAD,raw(open_head(parsed))])
    audit.append([tag+'REPARSE',r.ORIGINAL[0],raw(parsed)])
    audit.append([tag+'RULES',r.ORIGINAL[0],'0','0',raw(raw_original),raw(raw_original)])
    audit.extend([tag+'WITNESS',name,'0','0',proofs[name]] for name in r.names(plan))
    audit.append([tag+'COMPLETE'])
    records = []
    _,_,events = packet_fixture(units,r.OWNER)
    for row in events:
        if row[0] == tag+'UNITS':
            i=units.index(row[1])
            records.append([*row,*sorted(prior+units[:i+1])])
            continue
        records.append(row)
        if row[0] != tag+'LOADING':
            continue
        if row[1] == r.UNIT:
            records.append([tag+'REGISTER',r.UNIT,*(proofs[n] for n in r.EXPANDED)])
        if row[1] == s.AUDITOR:
            records.extend(audit)
        if row[1] == s.TERMINAL:
            records.append([tag+'END'])
    return old,new,plan,records,prior,units


class Fixture(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = complete()

    def test_audit(self):
        report = s.audit_records(*self.data)
        self.assertFalse(report['full_port_complete'] or report['proof_acceptance'])
        self.assertEqual(len(report['witnesses']),6)
        self.assertEqual(len(report['auxiliary_witnesses']),13)
        self.assertEqual(len(report['exports']),99)
        self.assertEqual(len(report['declarations']),82)
        self.assertEqual(report['registrations']['new_constants'],121)
        self.assertEqual(report['registrations']['new_definitions'],115)

    def test_mutations(self):
        old,new,plan,rows,prior,units = self.data
        for kind in ('LOADING','EXPORT','HEAD','DECLARATION','REGISTER','REPARSE',
                     'WITNESS','RULES','COMPLETE','END','UNITS'):
            i = next(i for i,row in enumerate(rows) if row[0]==s.TAG+kind)
            with self.subTest(kind=kind),self.assertRaises(ValueError):
                s.audit_records(old,new,plan,rows[:i]+rows[i+1:],prior,units)
        corrupt = rows.copy()
        i = next(i for i,row in enumerate(rows) if row[:2]==[s.TAG+'WITNESS',r.EQUIV])
        altered = raw(m.substitute(m.model()[2],{'?0':'?102'}))
        corrupt[i] = [*rows[i][:-1],altered]
        with self.assertRaisesRegex(ValueError, 'changed bridge type identity'):
            s.audit_records(old,new,plan,corrupt,prior,units)


if __name__ == '__main__':
    unittest.main()
