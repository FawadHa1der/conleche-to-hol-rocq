"""Offline tests for review.py. All edited event streams remain in memory."""
from copy import deepcopy
from io import BytesIO
from unittest import TestCase, main
from unittest.mock import patch

import review as r
import hol_knot_post as driver
import test_hol_knot_abbrevs as samples


class Source(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.prior = r.read(r.PRIOR/'knot-result.json',r.OLD_RESULT)
        cls.earlier = cls.prior['baseline_units']+cls.prior['loaded_units']

    def test_controls_and_schedule(self):
        jobs = [dict(label=q['label'],outputs=list(q['outputs']),command=q['command'],
                     seconds={23:30,24:2400}.get(i,90))
                for i,q in enumerate(self.prior['commands'])]
        for last in (198,286,534,567):
            with self.subTest(last=last):
                build = r.NATIVE/f'hol-rows-198-{last}-v1'
                plan,files,units,opens = r.recipe(self.prior,last)
                expected = r.schedule(self.prior,units,opens,build)
                generated = driver.schedule(build,driver.pins.relocate(jobs,r.PRIOR,build),units,opens)
                self.assertEqual(expected,[(j['label'],j['command'],set(j['outputs'])) for j in generated])
                generated_plan,sources,names,opts = driver.post.extension(self.earlier,{},last)
                self.assertEqual((plan,units,opens),(generated_plan,names,opts))
                self.assertTrue(all(files[k]==v for k,v in sources.items()))
                self.assertEqual(files[r.ext.BOOT],(r.PRIOR/r.ext.BOOT).read_bytes()+
                                 driver.post.continuation(units))
                self.assertEqual(len(plan['expected_type_witnesses']),2*int(last>=534))

    def test_bad_input(self):
        plan,files,units,opens = r.recipe(self.prior,286)
        for k in ('singleton','quotation','collision','bytes','array'):
            bad = deepcopy(plan)
            staged = dict(files)
            if k=='singleton':
                bad['ordered_sources'][220-198]['expected_exports']=[]
            elif k=='quotation':
                q = bad['expected_exact_exports'][0]
                q['quotation'] += ' F'
                q['quotation_sha256'] = r.digest(q['quotation'].encode())
            elif k=='collision':
                bad['interface_plan']['source_visibility_candidates'][units[0]]['resolution']['chosen']='Other'
            elif k=='bytes':
                staged[units[0].lower()+'.ml']+=b' '
            else:
                bad['ordered_sources'][0]['original_export_arrays'][0]['named_exports'].reverse()
            with self.subTest(k=k),self.assertRaises(ValueError):
                r.source_review(bad,staged)


class Stream:
    def __init__(self,lines):
        self.blob=('\n'.join(lines)+'\n').encode()
    def open(self,mode):
        return BytesIO(self.blob)


class Events(TestCase):
    def test_round_trip_and_tampering(self):
        prior = ['Native_pins_export_audit','Native_pins_end']
        units = ['B', r.AUDITOR, r.TERMINAL]
        plan = dict(first=198,last=198,ordered_sources=[dict(order=198,unit='B')],
                    expected_abbreviations=[],expected_exact_exports=[],expected_exact_declaration_bindings=[],
                    expected_type_bindings=[],expected_type_witnesses=[])
        model = samples.state()
        model.update(terms={'AXIOM':[],'DEFINITION':[],'REWRITE':[]},type_rows=[],constant_rows=[])
        table = dict(samples.a.PRIOR,nat_pin_set=samples.a.PIN_TYPE)
        records = []
        for label,*tail in samples.records(units,table):
            row = [label.replace('NEXT_','POST_'),*tail]
            if label=='NEXT_UNITS':
                row.extend(sorted(prior+units[:units.index(tail[0])+1]))
            records.append(row)
            if row==['POST_LOADING',r.AUDITOR]:
                records.append(['POST_COMPLETE'])
            if row==['POST_LOADING',r.TERMINAL]:
                records.append(['POST_END'])
        audit = driver.post.audit_records(model,model,plan,deepcopy(records),prior,units)
        checked = dict(exports=0,declarations=0,renamings=0,new_constants=0,new_definitions=0,new_types={},
                       type_witnesses=0)
        counts = '\t'.join(map(str,r.BASE))
        before = ['CLOUD_REMAINING100_PASS x','NEXT_END','PINS_BEGIN','HABS_END\tBEFORE\t2','PINS_END',
                  'CLOUD_STAGE2_STATE_TERM\tPINS\tx','CLOUD_STAGE2_STATE_END\tPINS\t'+counts]
        replay = before+['POST_BEGIN']+['\t'.join(row) for row in records]+[
            'CLOUD_STAGE2_STATE_TERM\tPOST\tx','CLOUD_STAGE2_STATE_END\tPOST\t'+counts]
        def review(lines):
            with patch.object(r,'final_state',return_value=model):
                old,new,rows = r.raw_review(Stream(before),Stream(lines),prior,units,audit,plan)
            return r.mathematical_review(old,new,plan,audit,checked,rows)
        self.assertEqual(review(replay)['bodies'],{})
        for event in ('PINS_END','NEXT_END','POST_BEGIN','HABS_ROW','HABS_END','POST_LOADING',
                      'POST_COMPLETE','POST_END','POST_UNITS'):
            changed = list(replay)
            del changed[next(i for i,line in enumerate(changed) if line.split('\t')[0]==event)]
            with self.subTest(event=event),self.assertRaises((ValueError,StopIteration)):
                review(changed)
        for x in ('POST_END','extra','Fatal error:','Exception:'):
            with self.subTest(extra=x),self.assertRaises(ValueError):
                review(replay+[x])
        modified = list(replay)
        i = next(i for i,line in enumerate(modified) if line.startswith('HABS_ROW'))
        modified[i] += '00'
        with self.assertRaises(ValueError):
            review(modified)

    def test_typed_theorem_round_trip(self):
        model = samples.state()
        model.update(terms={'AXIOM':[],'DEFINITION':[],'REWRITE':[]},type_rows=[],constant_rows=[])
        def reflexivity(n,x):
            ty = ('var','?'+str(n))
            v = ('v',x,ty)
            return samples.encode(samples._all([v],samples._eq(ty,v,v))).encode().hex()
        parse,left,right = reflexivity(1,'x'),reflexivity(2,'x'),reflexivity(2,'y')
        name = 'B.TEST'
        plan = dict(first=198,last=198,expected_exact_exports=[dict(name=name,quotation_sha256='fixture')],
                    expected_exact_declaration_bindings=[],expected_type_witnesses=[],expected_type_bindings=[])
        def public(raw):
            return r.terms._public_term(r.terms._term(raw,model['types'],model['constants'],0))
        checked = dict(exports=1,declarations=0,renamings=1,type_witnesses=0,new_types={},
                       new_constants=0,new_definitions=0)
        renaming = {'name':name,'from':'?1','to':'?2','raw':parse}
        audit = dict(exports=[dict(name=name,expected=public(left),actual=public(right),
                                   quotation_sha256='fixture')],declarations=[],witnesses={},
                     registrations=r.knot.check_delta(model,model,plan,{},{}),renamings=[renaming])
        rows = [['POST_RENAME',name,'?1','?2',parse],['POST_EXPORT',name,'0','0',left,right]]
        def verify(events):
            return r.mathematical_review(model,model,plan,audit,checked,r.deque(events))
        self.assertEqual(verify(rows)['alpha_renamed_exports'],1)
        for index,col,value in ((0,2,'?0'),(0,3,'?1'),(1,2,'1'),(1,3,'1'),(1,5,left)):
            changed = deepcopy(rows)
            changed[index][col]=value
            with self.subTest(index=index,col=col),self.assertRaises(ValueError):
                verify(changed)


if __name__=='__main__':
    main()
