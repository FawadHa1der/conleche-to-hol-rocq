"""Adversarial synthetic records for the complete 1351–1363 protocol.

Construct artificial equations in the real registration positions, using the
real datatype models. This checks the audit logic only. The source and observer
are authenticated by separate tests. No kernel terms are imported or proved.
"""
import copy
import unittest

import hol_knot_scan_schedule as run
from hol_stage2_inductives import _all, _app, _bind, _eq, _fun, _type
from hol_stage2_linux_audit_v1 import BOOL, _alpha, _term
from test_hol_knot_abbrevs import state as pins
from test_hol_knot_lfp_segment import letter_codes
from test_hol_knot_scan_schedule import diagnostic_fixture, prior, raw, scan, terms, types


def primitive(name,ty,body,state):
    return _term(raw(_eq(ty,('c',name,ty),body)),state['types'],state['constants'],0)


def paired(name):
    fields,result,widths = terms.PAIRED[name]
    scheme = _fun(*fields,result)
    parameters = []
    def pattern(ty,width):
        if width == 1:
            x = ('v','p'+str(len(parameters)),ty)
            parameters.append(x)
            return x
        a,b = ty[2]
        return _app(('c',',',_fun(a,b,ty)),pattern(a,1),pattern(b,width-1))
    args = [pattern(t,w) for t,w in zip(fields,widths,strict=True)]
    value = _app(('c','@',_fun(_fun(result,BOOL),result)),('l',('v','z',result),('c','T',BOOL)))
    rhs = _bind(None,[('v','a'+str(i),t) for i,t in enumerate(fields)],value)
    eq = _all(parameters,_eq(result,_app(('c',name,scheme),*args),value))
    return scheme,rhs,eq


def recursive(name,generated):
    # One schematic pair instance exercises closed and open fresh-type checks.
    def type_pair(i):
        return _type('prod',('var','?'+str(i)),('var','?'+str(i+1)))
    ty = type_pair(1) if generated else BOOL
    scheme = _fun(ty,ty)
    x = ('v','x',ty)
    def clause(fn):
        return _all([x],_eq(ty,_app(fn,x),x))
    code, key = letter_codes(name)
    g,n = ('v','g',_fun(key,scheme)),('v','n',key)
    witness = _bind(None,[g],_all([n],clause(_app(g,n))))
    rhs = _app(('c','@',_fun(_fun(g[2],BOOL),g[2])),witness,code)
    opened = clause(('v',name,scheme))
    actual = clause(('c',name,scheme))
    parsed = None
    if generated:
        mapping = {'?1':'?51','?2':'?52'}
        opened = terms.substitute(opened,mapping)
        parsed = terms.substitute(actual,mapping)
    return scheme,rhs,actual,opened,parsed


def sorted_fixture():
    name = scan.ordering.HEAD
    a,b = ('var','?801'),('var','?802')
    fn = scan.ordering.proposition
    opened = fn(a,'v',False)[1]
    public = fn(b,'c',False)[1]
    header = fn(a,'v',True)[1]
    parse = fn(a,'c',True)[1]
    scheme,actual = fn(b,'c',True)
    code,key = letter_codes(name)
    g,n = ('v','g',_fun(key,scheme)),('v','n',key)
    def subst(node):
        if node == ('c',name,scheme):
            return _app(g,n)
        return tuple(subst(x) for x in node) if isinstance(node,tuple) else node
    predicate = _bind(None,[g],_all([n],subst(actual)))
    choice = ('c','@',_fun(_fun(g[2],BOOL),g[2]))
    return scheme,_app(choice,predicate,code),actual,opened,public,header,parse


def complete():
    earlier = prior()
    plan,files,units,opens = run.selection(earlier,{})
    old,aux,proofs = diagnostic_fixture()
    old['types'].update(pins()['types'],option=1,source_split_pending=0)
    old['constants'].update(pins()['constants'])
    old['constants'].update(dict.fromkeys(set(run.split.RELATIONS) | set(run.previous.previous.previous.DEFERRED_HEADS)
                                           | set(run.semantic.FUTURE), BOOL))
    a = ('var','A')
    old['constants']['ALL'] = _fun(_fun(a,BOOL),_type('list',a),BOOL)
    ty,body,_ = run.irun.audit.relation(568)
    old['constants']['source_fueledRun'] = ty
    old['terms']['DEFINITION'].append(dict(free_variables=0,alpha=_alpha(_eq(ty,('c','source_fueledRun',ty),body))))
    for name in ('BIT0','BIT1'):
        old['constants'][name] = _fun(types.NUM,types.NUM)
    old['type_rows'], old['constant_rows'] = list(old['types'].items()), list(old['constants'].items())
    new = copy.deepcopy(old)
    new['types'].update(aux['types'])
    new['constants'].update(aux['constants'])
    new['type_rows'][:0] = aux['type_rows'][:9]
    pending = aux['constant_rows'][:72][::-1]
    definitions = {r['alpha'][1][2][1]:r for r in aux['terms']['DEFINITION']}
    audit = []
    true = ('c','T',BOOL)
    for item in plan['expected_exact_exports']:
        audit.append(['SCAN_EXPORT',item['name'],'0','0',raw(true),raw(true)])
    # Number of chronologically preceding hidden/public constants introduced
    # by each define_type block. All surrounding ordinary operators remain.
    offsets = {'scan_result_map':40,'scan_payloads':10,'full_bind':16,'full_runPipeline':6}
    for row in plan['expected_exact_declaration_bindings']:
        name,label = row['head'],row['name']
        for _ in range(offsets.get(name,0)):
            c = pending.pop(0)
            new['constant_rows'].insert(0,c)
            if c[0] in definitions:
                new['terms']['DEFINITION'].insert(0,definitions[c[0]])
        if name == scan.ordering.HEAD:
            ty,rhs,eq,opened,public,header,parsed = sorted_fixture()
            audit.append(['SCAN_SORTED',label,raw(opened),raw(public)])
            audit.append(['SCAN_HEAD',label,name,raw(header)])
            audit.append(['SCAN_REPARSE',label,raw(parsed)])
        elif name in terms.PAIRED:
            ty,rhs,eq = paired(name)
        elif row['kind'] == 'new_recursive_definition':
            ty,rhs,eq,opened,parsed = recursive(name,name == 'scan_result_map')
            audit.append(['SCAN_HEAD',label,name,raw(opened)])
            if parsed is not None:
                audit.append(['SCAN_REPARSE',label,raw(parsed)])
        else:
            ty,rhs,eq = BOOL,true,_eq(BOOL,('c',name,BOOL),true)
        new['constants'][name] = ty
        new['constant_rows'].insert(0,(name,ty))
        new['terms']['DEFINITION'].insert(0,primitive(name,ty,rhs,new))
        audit.append(['SCAN_DECLARATION',label,'0','0',raw(eq),raw(eq)])
    audit.extend(['SCAN_WITNESS',key,'0','0',proof] for key,proof in proofs.items())
    audit.append(['SCAN_COMPLETE'])
    records = []
    a = run.irun.abbrevs
    def snapshot(unit):
        table = {**a.PRIOR,a.PIN:a.PIN_TYPE}
        for i,(name,ty) in enumerate(sorted(table.items())):
            records.append(['HABS_ROW',unit,str(i),name.encode().hex(),raw(ty)])
        records.append(['HABS_END',unit,str(len(table))])
    snapshot('BEFORE')
    for i,unit in enumerate(units):
        records.append(['SCAN_LOADING',unit])
        if unit == scan.AUDITOR:
            records.extend(audit)
        if unit == scan.TERMINAL:
            records.append(['SCAN_END'])
        snapshot(unit)
        records.append(['SCAN_UNITS',unit,*sorted(earlier+units[:i+1])])
    return old,new,plan,records,earlier,units


class Protocol(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = complete()

    def test_complete(self):
        report = scan.audit_records(*self.data)
        self.assertEqual(report['sorted_closure']['parameter'],'R')
        self.assertEqual(len(report['witnesses']),12)
        self.assertEqual(len(report['declarations']),208)
        self.assertEqual(len(report['exports']),82)
        self.assertEqual(report['abbreviations']['snapshots'],16)
        self.assertEqual(report['registrations']['new_definitions'],262)
        self.assertEqual(report['registrations']['new_constants'],280)
        self.assertEqual(report['renamings'][0]['mapping'],{'?51':'?1','?52':'?2'})
        self.assertFalse(report['full_port_complete'] or report['proof_acceptance'])

    def test_mutations(self):
        old,new,plan,records,earlier,units = self.data
        for kind in ('SCAN_LOADING','SCAN_EXPORT','SCAN_DECLARATION','SCAN_HEAD','SCAN_REPARSE',
                     'SCAN_SORTED','SCAN_WITNESS','HABS_ROW','HABS_END','SCAN_UNITS','SCAN_COMPLETE','SCAN_END'):
            i = next(i for i,r in enumerate(records) if r[0] == kind)
            bad = [*records[:i],*records[i+1:]]
            with self.subTest(kind=kind),self.assertRaises(ValueError):
                scan.audit_records(old,new,plan,bad,earlier,units)
        for kind in ('SCAN_EXPORT','SCAN_DECLARATION','SCAN_WITNESS'):
            mutated = records.copy()
            i = next(i for i,r in enumerate(records) if r[0] == kind)
            mutated[i] = list(records[i])
            mutated[i][2] = '1'
            with self.subTest(kind=kind),self.assertRaises(ValueError):
                scan.audit_records(old,new,plan,mutated,earlier,units)


if __name__ == '__main__':
    unittest.main()
