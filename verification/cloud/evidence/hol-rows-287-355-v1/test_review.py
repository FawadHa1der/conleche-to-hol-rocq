"""NAT review fixtures. All typed inputs are synthetic. No replay driver is imported."""
from copy import deepcopy
from io import BytesIO
from unittest import TestCase, main
from unittest.mock import patch

import review as r
from hol_stage2_inductives import _all, _app, _bind, _eq, _fun
from hol_stage2_linux_audit_v1 import BOOL, _alpha
from test_hol_knot_abbrevs import state, records, a
from test_hol_knot_next_types import encode


def encoded(term):
    return encode(term).encode().hex()


def formula(index,labels,*,corrupt=False,prefix=''):
    a,b,d = [('var','?'+str(i)) for i in labels[:3]]
    c = a if index==2 else ('var','?'+str(labels[3]))
    app = ('v',prefix+'app',_fun(a,b,c))
    value = ('v',prefix+'value',_fun(d,a))
    key = ('v',prefix+'key',d)
    x,y = ('v',prefix+'x',b),('v',prefix+'y',b)
    args = [app,value,key,x]
    first = ('c','source_natOp1',_fun(app[2],value[2],d,b,c))
    if index==1:
        head = first
        rhs = _app(app,_app(value,key),x) if not corrupt else _app(first,*args)
    else:
        head = ('c','source_natOp2',_fun(app[2],value[2],d,b,b,c))
        args.append(y)
        rhs = _app(app,_app(first,app,value,key,y if corrupt else x),x if corrupt else y)
    term = _all(args,_eq(c,_app(head,*args),rhs))
    primitive = _eq(head[2],head,_bind(None,args,rhs))
    return encoded(term),head[1:],dict(free_variables=0,alpha=_alpha(primitive))


def fixture():
    previous = ['Native_post_export_audit','Native_post_end']
    units = ['Source_nat_recurrence',r.AUDITOR,r.TERMINAL]
    old = state()
    old.update(terms=dict(AXIOM=[],DEFINITION=[],REWRITE=[]),
               constant_rows=list(old['constants'].items()),type_rows=list(old['types'].items()))
    new = deepcopy(old)
    decls,events,maps = [],[],[]
    for n,(name,(head,quote)) in enumerate(r.EQUATIONS.items(),1):
        decls.append(dict(name=name,head=head,kind='new_definition',quotation=quote,unit=units[0],
                          quotation_sha256=r.digest(quote.encode())))
        labels = [n*10+i for i in ([7,2,5,1] if n==1 else [0,4,9])]
        dst = [100+i for i in reversed(labels)]
        raw = formula(n,labels,prefix='new')[0]
        expected = formula(n,dst,prefix='new')[0]
        actual,registration,primitive = formula(n,dst)
        new['constant_rows'].insert(0,registration)
        new['constants'][head] = registration[1]
        new['terms']['DEFINITION'].insert(0,primitive)
        events.extend([['NAT_MULTI_PARSE',name,raw],['NAT_DECLARATION',name,'0','0',expected,actual]])
        maps.append(dict(name=name,raw=raw,mapping={'?'+str(x):'?'+str(y) for x,y in zip(labels,dst)}))
    name = units[0]+'.SAMPLE'
    head,ty = new['constant_rows'][0]
    term = encoded(_eq(ty,('c',head,ty),('c',head,ty)))
    events.insert(0,['NAT_EXPORT',name,'0','0',term,term])
    plan = dict(first=287,last=287,expected_exact_declaration_bindings=decls,
                expected_exact_exports=[dict(name=name,quotation='T',quotation_sha256=r.digest(b'T'))],
                expected_type_bindings=[],expected_type_witnesses=[])
    audit = dict(multi_types=maps,witnesses={},renamings=[],exports=[],declarations=[],
                 abbreviations=dict(snapshots=4,added=[],full_port_complete=False,
                                    final_names=['nat_pin_set','source_promise_payload','string']))
    def public(raw):
        return r.terms._public_term(r.terms._term(raw,new['types'],new['constants'],0))
    for key,tag in [('exports','NAT_EXPORT'),('declarations','NAT_DECLARATION')]:
        bindings = plan['expected_exact_exports' if key=='exports' else 'expected_exact_declaration_bindings']
        rows = [e for e in events if e[0]==tag]
        for row,spec in zip(rows,bindings,strict=True):
            audit[key].append(dict(name=row[1],quotation_sha256=spec['quotation_sha256'],
                                   expected=public(row[4]),actual=public(row[5])))
    declmap = {e[1]:e[5] for e in events if e[0]=='NAT_DECLARATION'}
    audit['registrations'] = r.knot.check_delta(old,new,plan,declmap,{})
    checked = dict(exports=1,declarations=2,new_types={},new_constants=2,new_definitions=2,
                   type_witnesses=0,renamings=0)
    return old,new,plan,events,audit,checked,previous,units


class Source(TestCase):
    def test_driver_pin_gate(self):
        data = (r.CLOUD/'hol_knot_nat.py').read_bytes()
        import re
        for name in ('RESULT286','REV286'):
            data = re.sub((r'^'+name+r' = .+$').encode(),(name+' = None').encode(),data,flags=re.M)
        with patch.object(r,'RESULT286',None),patch.object(r,'REV286',None):
            with self.assertRaises(ValueError):
                r.driver_hash(data)
        h,k = 'a'*64,'b'*64
        with patch.object(r,'RESULT286',h),patch.object(r,'REV286',k):
            fixed = data.replace(b'RESULT286 = None',("RESULT286 = '"+h+"'").encode())
            fixed = fixed.replace(b'REV286 = None',("REV286 = '"+k+"'").encode())
            self.assertEqual(r.driver_hash(fixed),r.digest(fixed))
            for changed in (data,fixed+b' ',fixed.replace(h.encode(),k.encode())):
                with self.assertRaises(ValueError):
                    r.driver_hash(changed)

    def test_original_equations_and_controls(self):
        self.assertFalse(r.source_fixture()['component_replay_accepted'])
        _,_,plan,_,_,_,_,units = fixture()
        plan['ordered_sources'] = [dict(unit=units[0],original_export_arrays=[dict(array='sample')])]
        observer = r.observer(plan)
        self.assertEqual(observer.count(b'NAT_MULTI_PARSE'),1)
        self.assertEqual(observer.count(b'NAT_COMPLETE'),1)
        for _,quote in r.EQUATIONS.values():
            self.assertIn(quote.encode(),observer)
        self.assertEqual(r.digest(r.continuation(units)),
                         '717c244d2d174edcb197bbbbcbbadcd190f2ab87ad6497cefe67c9c5fd6121f4')
        for field in ('head','name','quotation','quotation_sha256','kind'):
            bad = deepcopy(plan)
            bad['expected_exact_declaration_bindings'][0][field]+='X'
            with self.subTest(field=field),self.assertRaises(ValueError):
                r.operation_bindings(bad)


class Operation(TestCase):
    def setUp(self):
        self.old,self.new,self.plan,self.events,self.audit,self.checked,*_ = fixture()

    def verify(self,records):
        rows,maps = r.operation_events(self.new,self.plan,r.deque(records),self.audit)
        report = r.mathematical_review(self.old,self.new,self.plan,self.audit,self.checked,rows)
        return maps,report

    def test_complete_typed_operations(self):
        maps,report = self.verify(self.events)
        self.assertEqual([len(m['mapping']) for m in maps],[4,3])
        self.assertEqual(report['alpha_renamed_declarations'],2)
        self.assertEqual(report['bodies'],{'new_definition':2})

    def test_bad_aliases_and_syntax(self):
        for i,name in enumerate((r.OP1,r.OP2),1):
            index = 2*i-1
            for labels,error in (([1,2,3,4],True),([1,1,3,4],False),([117,120,141,148],False)):
                events = deepcopy(self.events)
                events[index][2] = formula(i,labels,corrupt=error)[0]
                with self.subTest(i=i,labels=labels),self.assertRaises(ValueError):
                    self.verify(events)
            events = deepcopy(self.events)
            events[index][2] = events[index+1][-1]
            with self.assertRaisesRegex(ValueError,'freshness'):
                self.verify(events)

    def test_missing_misplaced_or_changed_records(self):
        for i in range(len(self.events)):
            bad = list(self.events)
            bad.pop(i)
            with self.subTest(missing=i),self.assertRaises(ValueError):
                self.verify(bad)
        for index,field in ((2,2),(2,3),(4,2),(4,3),(0,2),(0,3)):
            altered = deepcopy(self.events)
            altered[index][field]='1'
            with self.subTest(index=index,field=field),self.assertRaises(ValueError):
                self.verify(altered)
        for bad in (self.events[::-1],self.events+self.events[-2:],self.events+[self.events[0]]):
            with self.assertRaises(ValueError):
                self.verify(bad)

    def test_changed_map_schema_and_primitive_body(self):
        with patch.dict(self.audit['multi_types'][0]['mapping'],{'?17':'?999'}),self.assertRaises(ValueError):
            self.verify(self.events)
        schema = self.new['constants']['source_natOp2']
        with patch.dict(self.new['constants'],source_natOp1=schema),self.assertRaises(ValueError):
            self.verify(self.events)
        self.new['terms']['DEFINITION'][0] = self.new['terms']['DEFINITION'][1]
        with self.assertRaises(ValueError):
            self.verify(self.events)


class Stream:
    def __init__(self,rows):
        self.data = ('\n'.join(rows)+'\n').encode()
    def open(self,mode):
        return BytesIO(self.data)


class Replay(TestCase):
    def test_full_protocol_and_rejections(self):
        old,new,plan,events,audit,checked,previous,units = fixture()
        counts = lambda xs: '\t'.join(map(str,xs))
        prefix = ['CLOUD_REMAINING100_PASS fixture','NEXT_END','PINS_BEGIN','PINS_END','POST_BEGIN',
                  'HABS_END\tBEFORE\t3','POST_END','CLOUD_STAGE2_STATE_TERM\tPOST\tfixture',
                  'CLOUD_STAGE2_STATE_END\tPOST\t'+counts(r.BASE)]
        replay = prefix+['NAT_BEGIN']
        table = dict(a.PRIOR,nat_pin_set=a.PIN_TYPE)
        for label,*tail in records(units,table):
            row = [label.replace('NEXT_','NAT_'),*tail]
            if row[0]=='NAT_UNITS':
                row.extend(sorted(previous+units[:units.index(row[1])+1]))
            replay.append('\t'.join(row))
            if row==['NAT_LOADING',r.AUDITOR]:
                replay.extend('\t'.join(event) for event in events)
                replay.append('NAT_COMPLETE')
            if row==['NAT_LOADING',r.TERMINAL]:
                replay.append('NAT_END')
        replay.extend(['CLOUD_STAGE2_STATE_TERM\tNAT\tfixture',
                       'CLOUD_STAGE2_STATE_END\tNAT\t'+counts(r.after_counts(plan))])
        def verify(lines):
            with patch.object(r,'final_state',side_effect=[old,new]):
                before,after,rows = r.raw_review(Stream(prefix),Stream(lines),previous,units,audit,plan)
            ordinary,maps = r.operation_events(after,plan,rows,audit)
            return r.mathematical_review(before,after,plan,audit,checked,ordinary)
        self.assertEqual(verify(replay)['bodies'],{'new_definition':2})
        for marker in ('NEXT_END','PINS_END','POST_END','NAT_BEGIN','HABS_ROW','NAT_UNITS',
                       'NAT_LOADING','NAT_COMPLETE','NAT_END','NAT_MULTI_PARSE','NAT_EXPORT'):
            changed = list(replay)
            changed.pop(next(i for i,row in enumerate(changed) if row.split('\t')[0]==marker))
            with self.subTest(marker=marker),self.assertRaises((ValueError,StopIteration)):
                verify(changed)
        for extra in ('NAT_END','noise','Exception:','Fatal error:','NAT_COMPLETE'):
            with self.subTest(extra=extra),self.assertRaises(ValueError):
                verify(replay+[extra])
        changed = list(replay)
        i = next(i for i,row in enumerate(changed) if row.startswith('HABS_ROW'))
        changed[i]+='00'
        with self.assertRaises(ValueError):
            verify(changed)


if __name__=='__main__':
    main()
