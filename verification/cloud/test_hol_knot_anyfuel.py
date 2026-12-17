"""Static and negative tests only. No replay or build access."""
import copy
import gzip
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import hol_knot_anyfuel as a
import hol_knot_split_long as parent
import test_hol_knot_abbrevs as abbrev
from test_hol_knot_next_types import encode
from test_hol_knot_split_long import templates
from hol_stage2_inductives import _alpha, _eq, _type, _fun
from hol_stage2_linux_audit_v1 import BOOL

def tuples(value):
    return tuple(map(tuples,value)) if isinstance(value,list) else value


def fake_prior():
    """Exercise the exact ID schedule and IRUN position with synthetic support names."""
    rows=a.previous.previous.catalogue()
    index=[rows[i-1]['unit'] for i in a.semantic.schedule(1,1128)]
    support=['Con_leche','Checker_foundation','Set_model_graphrec']+['Dummy'+str(i) for i in range(449)]
    return [*support,*index[:711],*parent.IRUN_PAIR,*index[711:997],a.decoder.AUDITOR,
            a.decoder.TERMINAL,*index[997:],a.history.AUDITOR,a.history.TERMINAL]


def fixture(before):
    """Padded synthetic history plus independent typed encodings for the four propositions."""
    data=gzip.decompress(Path(__file__).with_name('test_hol_anyfuel_terms.json.gz').read_bytes())
    a.require(a.sha256(data).hexdigest()=='cf7dc888c7e9f636c304ca69aa09b5a903446f6ad7f86494408859356957db3a',
              'wrong fixture')
    source=json.loads(data)
    state=abbrev.state()
    state['types'].update(source['types'])
    constants=state['constants']
    constants['?']=constants['!']
    constants.update({k:tuples(v) for k,v in source['constants'].items()})
    for head in parent.HISTORY_HEADS:
        constants.setdefault(head,BOOL)
    t=('var','T')
    audit=a.irun.audit
    constants.update(CONS=_fun(t,_type('list',t),_type('list',t)),NIL=_type('list',t),
       source_checkFullDecl=_fun(audit.CALLS,audit.PINS,audit.FULL,audit.DECL,
                                 _type('sum',audit.ERROR,audit.FULL)))
    for i in range(2875-len(constants)):constants['padded'+str(i)]=BOOL
    ty,body,_=a.irun.audit.relation(568)
    eq=_alpha(_eq(ty,('c','source_fueledRun',ty),body))
    blank=dict(free_variables=0,alpha=('c','T',BOOL))
    state.update(type_rows=list(state['types'].items()),constant_rows=list(constants.items()),
                 terms=dict(AXIOM=[blank]*3,DEFINITION=[dict(free_variables=0,alpha=eq)]+[blank]*2714,
                            REWRITE=[blank]*34))
    def snap(key):
        table=dict(a.irun.abbrevs.PRIOR,nat_pin_set=a.irun.abbrevs.PIN_TYPE)
        return [['HABS_ROW',key,str(i),name.encode().hex(),encode(ty).encode().hex()]
                for i,(name,ty) in enumerate(sorted(table.items()))]+[['HABS_END',key,'3']]
    rows=snap('BEFORE')
    for i,unit in enumerate(a.UNITS):
        rows.append([a.TAG+'LOADING',unit])
        if unit==a.AUDITOR:
            for u,(_,exports) in a.SOURCES.items():
                for symbol in exports:
                    term=source['expected'][symbol]
                    rows.append([a.TAG+'EXPORT',u+'.'+symbol,'0','0',term,term])
            rows.append([a.TAG+'COMPLETE'])
        if unit==a.TERMINAL:rows.append([a.TAG+'END'])
        rows.extend(snap(unit))
        rows.append([a.TAG+'UNITS',unit,*sorted(before+a.UNITS[:i+1])])
    return state,rows


class TestAdditive(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan,cls.files,cls.control=a.selection({})
        cls.before=fake_prior()
        cls.old,cls.rows=fixture(cls.before)
        cls.argv=a.monitor.expected()
        cls.origins=[(Path(cls.argv[i]),cls.argv[i+1]) for i in range(7,33,3)]

    def audit(self,rows=None,new=None):
        return a.audit_records(self.old,self.old if new is None else new,self.plan,
                               copy.deepcopy(self.rows if rows is None else rows),self.before,a.UNITS)

    def test_branch(self):
        with patch.object(a.common,'reviewed_recipe',side_effect=AssertionError),\
             patch.object(a.current,'execute',side_effect=AssertionError):
            out=a.static_preview()
        self.assertEqual((out['first'],out['last'],out['catalogue_rows_added']),(1128,1128,0))
        self.assertEqual((out['sources'],out['exports'],out['declarations']),(3,4,0))
        self.assertFalse(out['full_port_complete'] or out['proof_acceptance'] or out['predecessor_checked'])
        with self.assertRaises(ValueError):a.static_preview(1129)

    def test_history(self):
        exact=a.lineage(self.origins,a.monitor.REV1128)
        self.assertEqual(exact['knot1128_result_sha256'],a.monitor.RESULT1128)
        record=json.loads(a.checked_bytes(a.HISTORY/'component-review.json',a.monitor.REV1128))
        checked=json.loads(a.checked_bytes(a.HISTORY/'checked-replay.json',record['review_sha256']))
        parent.check_review(record,checked,self.origins)
        record['closed_exports']-=1
        with self.assertRaises(ValueError):parent.check_review(record,checked,self.origins)
        for i in range(9):
            moved=list(self.origins)
            moved[i]=(moved[i][0],'f'*64)
            with self.assertRaises(ValueError):a.lineage(moved,a.monitor.REV1128)

    def test_waitpid(self):
        self.assertEqual(a.monitor._execution(self.argv).RESULT,{a.monitor.DRIVER:'knot-result.json'})
        for i in (5,8,32,34,36,37):
            bad=self.argv.copy();bad[i]+='x'
            with self.assertRaises(ValueError):a.monitor._execution(bad)

    def test_schedule(self):
        prior=templates()
        jobs=a.schedule(a.monitor.BUILD,prior)
        self.assertEqual(len(jobs),7)
        self.assertEqual(jobs[-3:],prior[-3:])
        self.assertEqual([j['seconds']for j in jobs],[90]*5+[30,2400])
        prior[-1]['seconds']=3600
        with self.assertRaises(ValueError):a.schedule(a.monitor.BUILD,prior)

    def test_source_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp).resolve()
            for key,data in self.files.items():(root/key).write_bytes(data)
            self.assertEqual(a.load({},root)[0],self.plan)
            a.current.source_bindings(root,self.plan)
            for u in a.SOURCES:
                f=root/(u.lower()+'.ml');before=f.read_bytes()
                f.write_bytes(before+b'\n')
                with self.assertRaises(ValueError):a.load({},root)
                f.write_bytes(before)

    def test_controls(self):
        for marker in (b'observe_relations name;',b'checked_abbrevs name;',b'anyfuel_unchanged name;',
                       b'if List.mem name [] then',b'emit_state "ANYFUEL"'):
            self.assertEqual(self.control.count(marker),1)
        self.assertEqual(self.files[a.TERMINAL.lower()+'.ml'],b'let () = print_endline "ANYFUEL_END"\n')
        for k in ('PLAN','OBSERVER','CONTINUATION'):
            with patch.object(a,k,'f'*64),self.assertRaises(ValueError):a.selection({})

    def test_registry(self):
        a.registry(self.before,self.plan,a.UNITS)
        for i,name in ((0,'Missing'),(2,a.AUDITOR),(1164,'Wrong_irun'),(-1,'Other')):
            bad=list(self.before);bad[i]=name
            with self.assertRaises(ValueError):a.registry(bad,self.plan,a.UNITS)
        with self.assertRaises(ValueError):a.registry(self.before,self.plan,a.UNITS[::-1])

    def test_full_snapshot_transport(self):
        """Use real codecs and the full state scanner. The baseline is synthetic."""
        def snapshot(phase):
            def line(kind,*fields):
                return '\t'.join(['CLOUD_STAGE2_STATE_'+kind,phase,*map(str,fields)])+'\n'
            text=[]
            ty,body,_=a.irun.audit.relation(568)
            formula=_eq(ty,('c','source_fueledRun',ty),body)
            term=encode(('c','T',BOOL)).encode().hex()
            for kind,count in [('AXIOM',3),('DEFINITION',2715),('REWRITE',34)]:
                for j in range(count):
                    raw=(encode(formula).encode().hex() if kind=='DEFINITION' and j==0 else term)
                    text.append(line('TERM',kind,j,0,0,raw))
            for j,(name,n) in enumerate(self.old['type_rows']):
                text.append(line('TYPE',j,name.encode().hex(),n))
            for j,(name,t) in enumerate(self.old['constant_rows']):
                text.append(line('CONSTANT',j,name.encode().hex(),encode(t).encode().hex()))
            text.append(line('END',3,2715,34,83,2875))
            return ''.join(text).encode()
        prefix=b'CLOUD_REMAINING100_PASS synthetic\n'
        before=prefix+b'IRUN_REGISTER\tsource_fueledRun\nHISTORY_BEGIN\nHISTORY_END\n'+snapshot('HISTORY')
        after=before+b'ANYFUEL_BEGIN\n'+''.join('\t'.join(row)+'\n'for row in self.rows).encode()+snapshot('ANYFUEL')
        with tempfile.TemporaryDirectory() as temp:
            build=Path(temp).resolve()
            for key,data in self.files.items():(build/key).write_bytes(data)
            log=build/'evidence'/'attempt'/'command.log'
            log.parent.mkdir(parents=True)
            prior=build/'before.log';prior.write_bytes(before)
            def run(raw):
                log.write_bytes(raw)
                with patch.object(a,'summary',return_value=a.summary()),patch.object(a.monitor,'BUILD',build):
                    return a.audit_run(log,prior,self.before[:428],self.before[428:],a.UNITS,
                                       a.prefix_digest(io.BytesIO(prefix)),self.plan)
            self.assertEqual(len(run(after)['exports']),4)
            for k,v in ((b'synthetic',b'other'),(b'source_fueledRun',b'wrong'),
                        (b'ANYFUEL_BEGIN\n',b'OTHER\n'),(b'HISTORY_END\n',b'')):
                with self.assertRaises(ValueError):run(after.replace(k,v,1))
            with self.assertRaises(ValueError):run(after+b'ANYFUEL_END\n')

    def test_typed_trace(self):
        report=self.audit()
        self.assertEqual(report['registrations']['new_definitions'],0)
        self.assertEqual(report['abbreviations']['snapshots'],6)
        self.assertEqual(len(report['exports']),4)

    def test_coordinated_term(self):
        rows=copy.deepcopy(self.rows)
        rows1=[r for r in rows if r[0]=='ANYFUEL_EXPORT']
        rows1[0][-2:]=rows1[1][-2:]
        with self.assertRaisesRegex(ValueError,'unexpected typed conclusion'):self.audit(rows)

    def test_omission_reorder_or_open(self):
        for what in ('HABS_ROW','ANYFUEL_EXPORT','ANYFUEL_END','ANYFUEL_UNITS','ANYFUEL_COMPLETE'):
            rows=copy.deepcopy(self.rows)
            rows.pop(next(i for i,r in enumerate(rows) if r[0]==what))
            with self.assertRaises(ValueError):self.audit(rows)
        for index in (2,3):
            rows=copy.deepcopy(self.rows)
            next(r for r in rows if r[0]=='ANYFUEL_EXPORT')[index]='1'
            with self.assertRaises(ValueError):self.audit(rows)
        with self.assertRaises(ValueError):self.audit(self.rows+[['ANYFUEL_REGISTER','other']])

    def test_unchanged(self):
        for which in ('AXIOM','REWRITE','DEFINITION'):
            new=copy.deepcopy(self.old)
            new['terms'][which].pop()
            with self.assertRaises(ValueError):self.audit(new=new)
        for key in ('types','constants'):
            new=copy.deepcopy(self.old)
            new[key]['extra']=0
            with self.assertRaises(ValueError):self.audit(new=new)

if __name__=='__main__':unittest.main()
