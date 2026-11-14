#!/usr/bin/env python3
"""Check the identity of reviewed chunk-table, segment and compressed-run definitions.

Pure arrays are represented by list content. The source bodies below were
reviewed against the corresponding Rocq definitions; the kernel checks their
control and refinement theorems. This is not a cross-language compiler proof.
"""
import hashlib
import json
from pathlib import Path
from check_string_iteration_boundary import contains
ROOT = Path(__file__).resolve().parents[1]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
PINS = {'upstream-con-leche/ConLeche/Frontend/RoundsWork.lean': 'b00c145b937629de43bedacffea8bf6766553e182aef19c098ce9393cadb7ff7',
 'upstream-con-leche/ConLeche/Verify/Frontend/Rounds.lean': '031e86f1f8f61fa8792ced93abba07286725834b948530907cd2bf96f9ba5be1',
 'upstream-con-leche/ConLeche/Verify/Frontend/RoundsWork.lean': 'e2ac87bae33f74aeb0c57c0bdf7f38c37ec12f7da78bf940e54db65abefd5b88'}
MODULES = ['ExportRoundsKeys',
 'ExportRoundsKeysFind',
 'ExportRoundsKeysRep',
 'ExportRoundsChunkTable',
 'ExportRoundsSegment',
 'ExportRoundsSegmentLookup',
 'ExportRoundsPushRun',
 'ExportRoundsPushInvariant',
 'ExportRoundsKeyRuns',
 'ExportRoundsKeyRanks',
 'ExportRoundsIdsRuns',
 'ExportRoundsKeysRuns']
SOURCE_CONTROLS = {'Keys.keyOf': 'def Keys.keyOf (K : @& Keys) (k : Nat) : Nat :=\n'
               '  if K.ids.isEmpty then K.first + k else K.ids.getD k 0',
 'keysFind': 'def keysFind (ids : @& Array Nat) (j lo hi : Nat) : Nat :=\n'
             '  if lo < hi then\n'
             '    let mid := (lo + hi) / 2\n'
             '    if ids.getD mid 0 < j then keysFind ids j (mid + 1) hi else keysFind ids j lo mid\n'
             '  else lo\n'
             'termination_by hi - lo',
 'Keys.idx': 'def Keys.idx (K : @& Keys) (j : Nat) : Option Nat :=\n'
             '  if K.ids.isEmpty then\n'
             '    if K.first ≤ j ∧ j < K.first + K.cnt then some (j - K.first) else none\n'
             '  else\n'
             '    let k := keysFind K.ids j 0 K.ids.size\n'
             '    if k < K.cnt ∧ K.ids.getD k 0 == j then some k else none',
 'byteN': 'def byteN (a : @& ByteArray) (i : Nat) : UInt8 :=\n  if h : i < a.size then a[i] else 0',
 'lateVal': 'def lateVal (lv : @& Array α) (ldone : @& ByteArray) (s : Nat) : Option α :=\n'
            '  if byteN ldone s == 1 then\n'
            '    if h : s < lv.size then some lv[s] else none\n'
            '  else none',
 'slotGet': 'def slotGet (d0 : @& Array α) (late : @& ByteArray) (ls : @& Array Nat)\n'
            '    (lv : @& Array α) (ldone : @& ByteArray) (k : Nat) : Option α :=\n'
            '  if h : k < d0.size then\n'
            '    if byteN late k == 1 then lateVal lv ldone (ls.getD k 0) else some d0[k]\n'
            '  else none',
 'CTab.get': 'def CTab.get (t : @& CTab α) (k : Nat) : Option α :=\n'
             '  slotGet t.d0 t.late t.ls t.lv t.ldone k',
 'CTab.full': 'def CTab.full (t : @& CTab α) : Bool :=\n'
              '  t.ldone.size == t.lv.size && t.ldone.data.all (· == 1)',
 'Seg.findGo': 'def Seg.findGo (st : @& Array Nat) (j lo hi : Nat) : Nat :=\n'
               '  if lo + 1 < hi then\n'
               '    let mid := (lo + hi) / 2\n'
               '    if st.getD mid 0 ≤ j then Seg.findGo st j mid hi else Seg.findGo st j lo mid\n'
               '  else lo\n'
               'termination_by hi - lo',
 'Seg.getAt': 'def Seg.getAt (s : @& Seg α) (e k : Nat) : Option α :=\n'
              '  if h : e < s.tabs.size then s.tabs[e].get k else none',
 'Seg.atC': 'def Seg.atC (s : @& Seg α) (e j : Nat) : Option α :=\n'
            '  if h : e < s.keys.size then\n'
            '    match s.keys[e].idx j with\n'
            '    | some k => s.getAt e k\n'
            '    | none => none\n'
            '  else none',
 'Seg.getSlow': 'def Seg.getSlow (s : @& Seg α) (j : Nat) : Option α :=\n'
                '  go 0\n'
                'where\n'
                '  go (c : Nat) : Option α :=\n'
                '    if c < s.tabs.size then\n'
                '      if s.starts.getD c 0 ≤ j ∧ j < s.starts.getD (c + 1) 0 then s.atC c j\n'
                '      else go (c + 1)\n'
                '    else none\n'
                '  termination_by s.tabs.size - c',
 'Seg.get': 'def Seg.get (s : @& Seg α) (j : Nat) : Option α :=\n'
            '  let c := Seg.findGo s.starts j 0 s.tabs.size\n'
            '  if c < s.tabs.size ∧ s.starts.getD c 0 ≤ j ∧ j < s.starts.getD (c + 1) 0 then s.atC c j\n'
            '  else Seg.getSlow s j',
 'pushRun': 'def pushRun (rs : Array Run) (x : Run) : Array Run :=\n'
            '  match rs.back? with\n'
            '  | some y => if y.e == x.i && y.r + (y.e - y.i) == x.r then rs.pop.push ⟨y.i, x.e, y.r⟩\n'
            '    else rs.push x\n'
            '  | none => rs.push x',
 'idsRuns': 'def idsRuns (K : @& Keys) (base k : Nat) (acc : Array Run) : Array Run :=\n'
            '  if k < K.cnt then idsRuns K base (k + 1) (pushRun acc ⟨K.keyOf k, K.keyOf k + 1, base + k⟩)\n'
            '  else acc\n'
            'termination_by K.cnt - k',
 'keysRuns': 'def keysRuns (K : @& Keys) (base : Nat) (acc : Array Run) : Array Run :=\n'
             '  if K.cnt == 0 then acc\n'
             '  else if K.ids.isEmpty then pushRun acc ⟨K.first, K.first + K.cnt, base⟩\n'
             '  else idsRuns K base 0 acc'}
ROCQ_CONTROLS = {'ExportRoundsKeys': ['Definition keyOf keys k:=match ids keys with[]=>first keys+k|_=>nth k(ids keys)0 end.',
                      'Fixpoint findFuel fuel(ids:list nat)j lo hi:=match fuel with\n'
                      ' |0=>lo|S fuel=>if lo<?hi then let mid:=(lo+hi)/2 in\n'
                      '   if nth mid ids 0<?j then findFuel fuel ids j(S mid)hi else findFuel fuel ids j lo '
                      'mid\n'
                      '   else lo end.',
                      'Definition keysFind ids j lo hi:=findFuel(hi-lo)ids j lo hi.',
                      'Definition idx keys j:=match ids keys with\n'
                      ' |[]=>if(first keys<=?j)&&(j<?first keys+count keys)then Some(j-first keys)else None\n'
                      ' |_=>let k:=keysFind(ids keys)j 0(length(ids keys))in\n'
                      '   if(k<?count keys)&&(nth k(ids keys)0=?j)then Some k else None end.',
                      'Definition default:=mkKeys 0 0[].'],
 'ExportRoundsKeysFind': ['Definition Ordered ids:=forall a b,a<=b->b<length ids->nth a ids 0<=nth b ids 0.',
                          'Definition Choice ids j lo hi k:=lo<=k<=hi/\\\n'
                          ' (forall i,lo<=i<k->nth i ids 0<j)/\\(forall i,k<=i<hi->j<=nth i ids 0).',
                          'Definition Strict ids:=forall a b,a<b->b<length ids->nth a ids 0<nth b ids 0.'],
 'ExportRoundsKeysRep': ['Definition Shape keys values:=\n'
                         ' (ids keys=[]/\\forall k,k<length values->nth k values 0=first keys+k)\\/\n'
                         ' (ids keys<>[]/\\ids keys=values).',
                         'Definition Rep keys values:=count keys=length values/\\Shape keys values.'],
 'ExportRoundsChunkTable': ['Definition byteN(a:list nat)i:=nth i a 0.',
                            'Definition lateVal A(values:list A)done slot:=if byteN done slot=?1 then '
                            'nth_error values slot else None.',
                            'Definition slotGet A(initial:list A)late slots values done k:=\n'
                            ' match nth_error initial k with\n'
                            ' |None=>None|Some value=>if byteN late k=?1 then lateVal A values done(nth k '
                            'slots 0)else Some value end.',
                            'Definition get A(t:CTab A)k:=slotGet A(initial t)(late t)(slots t)(values '
                            't)(done t)k.',
                            'Definition full A(t:CTab A):=(length(done t)=?length(values t))&&forallb(fun '
                            'b=>b=?1)(done t).',
                            'Definition blank A:=mkCTab A[][][][][].',
                            'Definition SlotsOK A(t:CTab A):=forall k,k<length(initial t)->byteN(late '
                            't)k=1->nth k(slots t)0<length(values t).'],
 'ExportRoundsSegment': ['Definition startRuns starts:=map(fun i=>ExportRoundsRuns.mkRun i 0 0)starts.',
                         'Definition findGo starts j lo hi:=ExportRoundsRuns.runFind(startRuns starts)j lo '
                         'hi.',
                         'Definition getAt A(s:Seg A)e k:=match nth_error(tabs s)e with\n'
                         ' |None=>None|Some table=>ExportRoundsChunkTable.get A table k end.',
                         'Definition atC A(s:Seg A)e j:=match nth_error(keys s)e with\n'
                         ' |None=>None|Some key=>match ExportRoundsKeys.idx key j with None=>None|Some '
                         'k=>getAt A s e k end end.',
                         'Definition holds A(s:Seg A)c j:=(nth c(starts s)0<=?j)&&(j<?nth(S c)(starts s)0).',
                         'Fixpoint slowFuel A fuel(s:Seg A)j c:=match fuel with\n'
                         ' |0=>None|S fuel=>if c<?length(tabs s)then\n'
                         '   if holds A s c j then atC A s c j else slowFuel A fuel s j(S c)else None end.',
                         'Definition slowGo A(s:Seg A)j c:=slowFuel A(length(tabs s)-c)s j c.',
                         'Definition getSlow A(s:Seg A)j:=slowGo A s j 0.',
                         'Definition get A(s:Seg A)j:=let c:=findGo(starts s)j 0(length(tabs s))in\n'
                         ' if(c<?length(tabs s))&&holds A s c j then atC A s c j else getSlow A s j.'],
 'ExportRoundsPushRun': ['Definition back(rs:list Run):=match rev rs with[]=>None|r::_=>Some r end.',
                         'Definition pop(rs:list Run):=rev(tl(rev rs)).',
                         'Definition continues y x:=(ending y=?first x)&&(rankStart y+(ending y-first '
                         'y)=?rankStart x).',
                         'Definition fused y x:=mkRun(first y)(ending x)(rankStart y).',
                         'Definition pushRun rs x:=match back rs with\n'
                         ' |None=>rs++[x]|Some y=>if continues y x then pop rs++[fused y x]else rs++[x]end.',
                         'Definition orElse A(lhs rhs:option A):=match lhs with Some value=>Some '
                         'value|None=>rhs end.'],
 'ExportRoundsKeyRuns': ['Definition one keys base k:=ExportRoundsRuns.mkRun(ExportRoundsKeys.keyOf keys '
                         'k)(S(ExportRoundsKeys.keyOf keys k))(base+k).',
                         'Fixpoint idsFuel fuel keys base k acc:=match fuel with\n'
                         ' |0=>acc|S fuel=>if k<?ExportRoundsKeys.count keys then\n'
                         '   idsFuel fuel keys base(S k)(ExportRoundsPushRun.pushRun acc(one keys base '
                         'k))else acc end.',
                         'Definition idsRuns keys base k acc:=idsFuel(ExportRoundsKeys.count keys-k)keys '
                         'base k acc.',
                         'Definition keysRuns keys base acc:=if ExportRoundsKeys.count keys=?0 then acc '
                         'else\n'
                         ' match ExportRoundsKeys.ids keys with\n'
                         ' |[]=>ExportRoundsPushRun.pushRun '
                         'acc(ExportRoundsRuns.mkRun(ExportRoundsKeys.first keys)\n'
                         '    (ExportRoundsKeys.first keys+ExportRoundsKeys.count keys)base)\n'
                         ' |_=>idsRuns keys base 0 acc end.'],
 'ExportRoundsKeyRanks': ['Definition from keys base j k:=match idx keys j with\n'
                          ' |None=>None|Some slot=>if k<=?slot then Some(base+slot)else None end.']}

def main():
    for p, h in PINS.items():
        assert sha(ROOT.parent / p) == h, p
    source = (ROOT.parent / next(iter(PINS))).read_text()
    for body in SOURCE_CONTROLS.values():
        contains(source, body)
    for module, bodies in ROCQ_CONTROLS.items():
        text = (ROOT / "rocq" / (module + ".v")).read_text()
        for body in bodies:
            contains(text, body)
    print(json.dumps({"status": "passed", "source_files": PINS,
        "complete_source_controls": SOURCE_CONTROLS,
        "rocq_sources": {f"rocq/{m}.v": sha(ROOT / "rocq" / f"{m}.v") for m in MODULES},
        "endpoints": ["ExportRoundsKeys.source", "ExportRoundsKeysFind.correct", "ExportRoundsKeysRep.idx_iff",
            "ExportRoundsChunkTable.complete", "ExportRoundsSegment.find_source", "ExportRoundsSegment.slow_source",
            "ExportRoundsSegmentLookup.get_eq_slow", "ExportRoundsPushRun.find", "ExportRoundsPushInvariant.push",
            "ExportRoundsKeyRuns.source", "ExportRoundsIdsRuns.spec", "ExportRoundsKeysRuns.spec"],
        "scope": "Exact chunk-key binary search and dense/sparse lookup under source representation and strict ordering; full deferred tables supply every slot under the actual slot bounds. Segment lookup with its binary-search hint agrees with its linear fallback under monotone starts. Actual run append/fusion and measured sparse/dense key-run construction preserve RunsOK and publish precisely each key position plus its rank base. These are reviewed pure array/list source transcriptions with kernel-checked Rocq equations and refinement. Key collection, complete round execution, page publication, threaded owner protocol and native execution remain separate."}, indent=2))

if __name__ == "__main__":
    main()
