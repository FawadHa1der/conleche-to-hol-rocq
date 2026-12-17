"""Static tests. No .vo reads, subprocesses or proof checks."""
import re
import unittest
from pathlib import Path
from unittest.mock import patch
from types import SimpleNamespace
import analyze as a

def walk(start, graph):
    pending=set(start)
    seen=set()
    while pending:
        n=pending.pop()
        if n not in seen:
            seen.add(n)
            pending.update(graph[n]['imports'])
    return seen

class Static(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.g=a.modules.copy()
        cls.src={}
        for n in a.CASES:
            original=a.source(n)
            cls.src[n]=a.revision(n,original)
            cls.g[n]=dict(a.modules[n],imports=a.imports(SimpleNamespace(read_text=lambda:cls.src[n])))
    def test_reachability(self):
        for name,before,after in [('PiMove',6080,3522),('AfterPiCopy',6059,3511),('ScratchIwList',6089,3593)]:
            n=a.T+name
            self.assertEqual(len(walk([n],a.modules)),before)
            self.assertEqual(len(walk([n],self.g)),after)
            self.assertEqual(len(walk([n],self.g)),a.reach(self.g)[n].bit_count())
        self.assertEqual(walk(a.plan['targets'],self.g),set(a.modules))
        self.assertEqual(walk([a.queries['report']],self.g),walk([a.queries['report']],a.modules))
    def test_query_theorems(self):
        def nonproof(src):
            text=a.uncomment(src)
            return re.sub(r'(?s)\bProof\.(.*?)\bQed\.', '',text[a.header('',text).end():])
        for n,s in self.src.items():
            self.assertEqual(nonproof(s),nonproof(a.source(n)))
            for query in a.queries['queries'][n]:
                self.assertRegex(s,r'\b(?:Lemma|Theorem)\s+'+re.escape(query.split('.')[-1])+r'\b')
            if n!=a.AF+'PiCopy':
                self.assertEqual(s[a.header(n,s).end():],a.source(n)[a.header(n,a.source(n)).end():])
    def test_new_uses_rejected(self):
        for n,drop in a.CASES.items():
            for key in drop:
                with self.assertRaises(AssertionError):
                    a.revision(n,a.source(n)+'\nCheck '+a.AF+key+'.x.\n')
    def test_changed_lemma_rejected(self):
        n=a.AF+'PiCopy'
        old=a.source(n)
        src=a.source
        def altered(name):
            return src(name).replace('U address<1099511627776','U address<=1099511627776') if name=='AguaLArenaPoolCopy0Memory' else src(name)
        with patch.object(a,'source',side_effect=altered),self.assertRaises(AssertionError):
            a.revision(n,old)
    def test_irrelevant_removal(self):
        n=a.AF+'Scratch'
        self.assertEqual(walk([a.AF+'StoreCases'],a.modules)|{n},walk([n],a.modules))
        n=a.AF+'RomPaths'
        self.assertEqual(walk([a.AF+'RomCopy'],a.modules)|{n},walk([n],a.modules))
    def test_slow_and_fast(self):
        slow=a.measured(a.AF+'FrontierShape')
        fast=a.measured(a.AF+'Tier')
        self.assertLess(slow['imports'],fast['imports'])
        self.assertGreater(slow['closure'],fast['closure'])
        self.assertGreater(slow['seconds'],10*fast['seconds'])

if __name__=='__main__':
    unittest.main()
