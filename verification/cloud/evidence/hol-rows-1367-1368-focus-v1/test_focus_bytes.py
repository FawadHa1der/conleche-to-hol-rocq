"""Offline tests only. Do not link a compiler, read live proofs, or supply registry credit."""
import unittest
from unittest.mock import patch

import focus_bytes as f
from hol_stage2_inductives import _fun
from test_hol_knot_bytes_stream import complete, raw


def fixture():
    """Project the synthetic byte stream to the isolated registration boundaries."""
    before,after,plan,events,_,_ = complete()
    b,n = f.audit.BOOL,f.prelude.NUM
    constants = dict(before['constants'])
    constants.update({'<':_fun(n,n,b),'<=':_fun(n,n,b),'+':_fun(n,n,n),'~':_fun(b,b)})
    initial = dict(before['types'])
    def add_type(ty):
        if ty[0] == "con":
            assert initial.setdefault(ty[1],len(ty[2])) == len(ty[2])
            for inner in ty[2]:
                add_type(inner)
    for ty in constants.values():
        add_type(ty)
    for name in f.PREREQ:
        initial.setdefault(name,0)
    lines = []

    def emit(*args):
        lines.append('\t'.join(map(str,args)))

    def state(label,types,items,defs):
        emit('FB_BEGIN',label)
        # Three markers for testing the state decoder, never used as proof inputs.
        for i in range(3):
            emit('FB_TERM','AXIOM',i,0,0,raw(('c','T',b)))
        for i,row in enumerate(defs):
            emit('FB_TERM','DEFINITION',i,0,0,row['hex'])
        for i,(name,arity) in enumerate(types.items()):
            emit('FB_TYPE',i,name.encode().hex(),arity)
        for i,(name,ty) in enumerate(items.items()):
            emit('FB_CONSTANT',i,name.encode().hex(),raw(ty))
        emit('FB_END',label)

    state('BEFORE',initial,constants,[])
    table = {r['alpha'][1][2][1]:r for r in after['terms']['DEFINITION']}
    hidden = table['SourcePrepared']['alpha'][2][1]
    heads = [v[0] for v in f.prepared.SPECS.values()]
    defs = [hidden,'SourcePrepared',*heads,f.prelude.LINES,f.prelude.CHUNKS]
    created = ['_mk_source_prepared','_dest_source_prepared',*defs]
    for r in events:
        if r[0] in ['HBYTES_GENERATED','HBYTES_QUOTED','BYTES_COMPLETE'] or (
                r[0] in ['BYTES_PREPARED','BYTES_DECLARATION','BYTES_HEAD'] and r[1] in f.prepared.SPECS
                ) or (r[0] == 'BYTES_WITNESS' and r[1].startswith('Source_preparation.')):
            emit(*r)
    state('AFTER',{'source_prepared':0,**initial},
          {**{key:after['constants'][key] for key in reversed(created)},**constants},
          [table[key] for key in reversed(defs)])
    emit('FOCUS_ARITH_BEGIN')
    for (key,_,_),term in zip(f.STEPS,f.arithmetic(),strict=True):
        emit('FOCUS_ARITH',key,raw(term))
    emit('FOCUS_COMPLETE')
    return lines


class TestSource(unittest.TestCase):
    def test_preview(self):
        with patch.object(f.runner,'run_trial',side_effect=AssertionError):
            code,pins,trial = f.prepare()
        self.assertEqual(f.digest(code),f.TRIAL)
        self.assertEqual(len(f.PREREQ),13)
        self.assertEqual(code.count(b' = define_type'),14)
        self.assertEqual(code.count(b'= new_recursive_definition'),3)
        self.assertEqual(code.count(b'let th = prove ('),9)
        self.assertIn(f.prelude.SOURCE.read_bytes(),code)
        self.assertIn(f.prepared.SUPPORT.encode(),code)
        self.assertIn(f.prelude.observer(),code)
        self.assertIn(f.prelude.tail.PRELUDE,pins.values())
        self.assertEqual(len(trial['prepared']['witnesses']),2)
        self.assertEqual(len(trial['projections']),3)
        self.assertEqual(len(trial['arithmetic']),9)
        self.assertFalse(any(s in code for s in [b'new_axiom',b'mk_thm',b'new_type ',b'new_constant']))
        self.assertFalse(any(trial[k] for k in f.FLAGS))

    def test_fail_closed(self):
        with patch.dict(f.ORIGINS,{'con_leche':'0'*64}),self.assertRaises(ValueError):
            f.prepare()
        with patch.object(f,'BEGIN',f.BEGIN+' '),self.assertRaises(ValueError):
            f.prepare()
        with patch.object(f,'STEPS',f.STEPS[::-1]),self.assertRaises(ValueError):
            f.prepare()

    def test_breaks(self):
        _,_,trial = f.prepare()
        with self.assertRaises(ValueError):
            f.check_trace(['FB_BEGIN\tAFTER'],trial)


class TestStream(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.trial = f.prepare()[2]
        cls.lines = fixture()

    def test_obligations(self):
        result = f.check_trace(self.lines,self.trial)
        self.assertEqual(result['closures'],[['n','moved','ds'],['ds','moved','n'],['ds','n','moved']])
        self.assertEqual(result['prelude']['lines_equation_bytes'],5630365)
        self.assertEqual(result['new_constants'],9)
        self.assertEqual(result['new_definitions'],7)
        self.assertEqual(len(result['arithmetic']),9)
        self.assertEqual(result['type_witnesses'],2)
        self.assertFalse(any(result[key] for key in f.FLAGS))

    def test_wrong_arithmetic(self):
        lines = self.lines.copy()
        left,right = [i for i,r in enumerate(lines) if r.startswith('FOCUS_ARITH\t')][:2]
        lines[left] = lines[left].rsplit('\t',1)[0] + '\t' + lines[right].rsplit('\t',1)[1]
        with self.assertRaisesRegex(ValueError,'arithmetic proposition'):
            f.check_trace(lines,self.trial)


if __name__ == '__main__':
    unittest.main()
