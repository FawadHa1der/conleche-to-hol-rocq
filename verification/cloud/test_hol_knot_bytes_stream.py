"""Synthetic 1364–1392 events and deltas for offline checks, without kernel jobs.

The constructor models, hoist mapping, prelude and projections carry exact
equations. Other declarations stand for protocol fixtures. They give no
replay credit and are never fed to a proof process.
"""
import copy
import unittest

from hol_stage2_inductives import _all, _app, _bind, _eq, _fun, _nested, _type
from hol_stage2_linux_audit_v1 import BOOL, _alpha
from test_hol_knot_abbrevs import state as pins
from test_hol_knot_bytes_schedule import prior, run, s
from test_hol_knot_lfp_segment import letter_codes
from test_hol_knot_prelude import states
from test_hol_knot_scan_schedule import diagnostic_fixture, raw
from test_hol_knot_scan_stream import primitive, recursive


prep, mapping, p, t = s.prepared, s.mapping, s.prelude, s.types


def recursive_rhs(name,ty,eq):
    code, key = letter_codes(name)
    g,n = ('v','g',_fun(key,ty)),('v','n',key)
    def subst(tree):
        if tree == ('c',name,ty):
            return _app(g,n)
        return tuple(subst(x) for x in tree) if isinstance(tree,tuple) else tree
    predicate = _bind(None,[g],_all([n],subst(eq)))
    return _app(('c','@',_fun(_fun(g[2],BOOL),g[2])),predicate,code)


def complete():
    earlier = prior()
    plan,files,units,opens = run.selection(earlier,{})
    _,old,_ = diagnostic_fixture()
    table,final,named = states(p.PIN.read_bytes())
    old['types'].update(pins()['types'],option=1,source_split_pending=0,kdeclaration=0,source_error=0)
    old['constants'].update(pins()['constants'])
    old['constants'].update(table['constants'])
    old['constants'].update(dict.fromkeys(set(run.split.RELATIONS) | set(run.previous.previous.HISTORY_HEADS)
                                           | set(run.semantic.FUTURE), BOOL))
    ty,body,_ = run.irun.audit.relation(568)
    old['constants']['source_fueledRun'] = ty
    old['terms']['DEFINITION'].append(dict(free_variables=0,alpha=_alpha(_eq(ty,('c','source_fueledRun',ty),body))))
    old['constants'][mapping.OLD] = mapping.ENV
    constant = ('c',mapping.OLD,mapping.ENV)
    old['terms']['DEFINITION'].append(dict(free_variables=0,alpha=_alpha(_eq(mapping.ENV,constant,constant))))
    old['type_rows'],old['constant_rows'] = list(old['types'].items()),list(old['constants'].items())
    new = copy.deepcopy(old)
    proofs = {}
    def register(name,ty,rhs=None,defined=None):
        assert name not in new['constants']
        new['constants'][name] = ty
        new['constant_rows'].insert(0,(name,ty))
        if rhs is not None:
            defined = primitive(name,ty,rhs,new)
        if defined:
            new['terms']['DEFINITION'].insert(0,defined)

    def datatype(name,unit,clauses):
        ty = _type(name)
        new['type_rows'].insert(0,(name,0))
        new['types'][name] = 0
        slots = t.layout(clauses)
        space = _type('recspace',_nested('prod',*slots))
        register('_mk_'+name,_fun(space,ty))
        register('_dest_'+name,_fun(ty,space))
        aliases = []
        for i,(constructor,fields) in enumerate(clauses):
            hidden = '_'+str(23000+len(new['constant_rows']))
            schema = _fun(*fields,ty)
            register(hidden,schema,t.body(ty,slots,i,fields))
            aliases.append((constructor,schema,('c',hidden,schema)))
        for row in aliases:
            register(*row)
        keys = [unit+'.'+name+suffix for suffix in ('_INDUCT','_RECURSION')]
        proofs.update(zip(keys,map(raw,t.witnesses(ty,clauses)),strict=True))

    audit = [['HBYTES_GENERATED',p.LINE_THM,'0','0',named[p.LINE_THM]],
             ['HBYTES_QUOTED',p.CHUNK_THM,'0','0',named[p.CHUNK_THM],named[p.CHUNK_THM]]]
    true = ('c','T',BOOL)
    for item in plan['expected_exact_exports']:
        audit.append(['BYTES_EXPORT',item['name'],'0','0',raw(true),raw(true)])
    table_rows = {row['alpha'][1][2][1]:row for row in final['terms']['DEFINITION']}
    bindings = {row['name']:row for key in ['expected_exact_declaration_bindings','prelude_bindings']
                for row in plan[key]}
    for label in [d for row in plan['ordered_sources'] for d in row['declaration_bindings']]:
        row = bindings[label]
        name = row['head']
        for type_name,(unit,before,_,clauses) in t.SPECS.items():
            if before == name:
                datatype(type_name,unit,clauses)
        if name in table_rows:
            register(name,p.TABLE,defined=table_rows[name])
            continue
        if label in prep.SPECS:
            ty,_,eq = prep.projection(label,'c',True)
            opened = prep.projection(label,'v',False)[2]
            public = prep.projection(label,'c',False)[2]
            header = prep.projection(label,'v',True)[2]
            rhs = recursive_rhs(name,ty,eq)
            audit.append(['BYTES_PREPARED',label,raw(opened),raw(public)])
            audit.append(['BYTES_HEAD',label,name,raw(header)])
        elif label == mapping.DECL:
            eq,definition = mapping.equations()
            ty,rhs = mapping.HOIST,definition[2]
        elif name == mapping.FROM:
            ty = _fun(mapping.DECLS,t.NUM,mapping.INDEX,mapping.INDEX)
            ds,i,idx = [('v',key,kind) for key,kind in [('ds',mapping.DECLS),('i',t.NUM),('idx',mapping.INDEX)]]
            def clause(head):
                return _all([ds,i,idx],_eq(mapping.INDEX,_app(head,ds,i,idx),idx))
            eq = clause(('c',name,ty))
            rhs = recursive_rhs(name,ty,eq)
            audit.append(['BYTES_HEAD',label,name,raw(clause(('v',name,ty)))])
        elif row['kind'] == 'new_recursive_definition':
            ty,rhs,eq,opened,parsed = recursive(name,name == 'source_indexGet')
            audit.append(['BYTES_HEAD',label,name,raw(opened)])
            if parsed is not None:
                audit.append(['BYTES_REPARSE',label,raw(parsed)])
        else:
            ty,rhs,eq = BOOL,true,_eq(BOOL,('c',name,BOOL),true)
        register(name,ty,rhs)
        audit.append(['BYTES_DECLARATION',label,'0','0',raw(eq),raw(eq)])
    audit.extend(['BYTES_WITNESS',key,'0','0',proof] for key,proof in proofs.items())
    audit.append(['BYTES_COMPLETE'])
    records = []
    a = t.a
    def snapshot(unit):
        table = {**a.PRIOR,a.PIN:a.PIN_TYPE}
        for i,(name,ty) in enumerate(sorted(table.items())):
            records.append(['HABS_ROW',unit,str(i),name.encode().hex(),raw(ty)])
        records.append(['HABS_END',unit,str(len(table))])
    snapshot('BEFORE')
    for i,unit in enumerate(units):
        records.append(['BYTES_LOADING',unit])
        if unit == s.AUDITOR:
            records.extend(audit)
        if unit == s.TERMINAL:
            records.append(['BYTES_END'])
        snapshot(unit)
        records.append(['BYTES_UNITS',unit,*sorted(earlier+units[:i+1])])
    return old,new,plan,records,earlier,units


class Protocol(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = complete()

    def test_complete(self):
        report = s.audit_records(*self.data)
        self.assertEqual([c['parameters'] for c in report['prepared_closures']],
                         [['n','moved','ds'],['ds','moved','n'],['ds','n','moved']])
        self.assertEqual(report['hoist']['new_head'],mapping.NEW)
        self.assertEqual(report['prelude']['bytes'],15700)
        self.assertEqual(len(report['witnesses']),6)
        self.assertEqual(len(report['declarations']),62)
        self.assertEqual(len(report['exports']),213)
        self.assertEqual(report['abbreviations']['snapshots'],33)
        self.assertEqual(report['registrations']['new_definitions'],78)
        self.assertEqual(report['registrations']['new_constants'],84)
        self.assertEqual(len(report['registrations']['declaration_bodies']),64)
        self.assertEqual(report['renamings'][0]['mapping'],{'?51':'?1','?52':'?2'})
        self.assertFalse(report['full_port_complete'] or report['proof_acceptance'])

    def test_mutations(self):
        old,new,plan,records,earlier,units = self.data
        for kind in ('BYTES_LOADING','BYTES_EXPORT','BYTES_DECLARATION','BYTES_HEAD','BYTES_REPARSE',
                     'BYTES_PREPARED','BYTES_WITNESS','HABS_ROW','HABS_END','BYTES_UNITS','BYTES_COMPLETE',
                     'BYTES_END','HBYTES_GENERATED','HBYTES_QUOTED'):
            i = next(i for i,r in enumerate(records) if r[0] == kind)
            bad = [*records[:i],*records[i+1:]]
            with self.subTest(kind=kind),self.assertRaises(ValueError):
                s.audit_records(old,new,plan,bad,earlier,units)

    def test_projection_alterations(self):
        _,new,_,records,_,_ = self.data
        for name in prep.SPECS:
            index = next(i for i,r in enumerate(records) if r[:2] == ['BYTES_PREPARED',name])
            for offset,pos in [(0,2),(0,3),(1,3),(2,4),(2,5)]:
                rows = records.copy()
                rows[index+offset] = list(rows[index+offset])
                rows[index+offset][pos] = raw(('c','T',BOOL))
                with self.subTest(name=name,offset=offset,pos=pos),self.assertRaises(ValueError):
                    prep.verify(rows,new)


if __name__ == '__main__':
    unittest.main()
