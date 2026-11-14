#!/usr/bin/env python3
"""Identity gate for reviewed complete first-round source contracts."""
import hashlib,json
from pathlib import Path
from check_string_iteration_boundary import contains
ROOT=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
PINS = {'upstream-con-leche/ConLeche/Verify/Frontend/RoundsWork.lean': 'e2ac87bae33f74aeb0c57c0bdf7f38c37ec12f7da78bf940e54db65abefd5b88'}
MODULES = ['ExportRoundsCounterLast',
 'ExportRoundsEmbedding',
 'ExportRoundsSelector',
 'ExportRoundsZeroReferences',
 'ExportRoundsZeroEntries',
 'ExportRoundsZeroGood',
 'ExportRoundsZeroGoodStep',
 'ExportRoundsZeroGoodRun',
 'ExportRoundsPending',
 'ExportRoundsPendingStep',
 'ExportRoundsPendingRun']
SOURCE_CONTROLS = {'upstream-con-leche/ConLeche/Verify/Frontend/RoundsWork.lean': {'Emb': '@[expose] def Emb (Γ : WCtx) (P : '
                                                                        'Prior) (c0 : Ctr) (off : Nat) (recs '
                                                                        ': Array LineRec) : Prop :=\n'
                                                                        '  Γ.P = P ∧ Γ.c0 = c0 ∧ off + '
                                                                        'recs.size ≤ Γ.rs.length ∧\n'
                                                                        '    ∀ q (h : q < recs.size), '
                                                                        'Γ.rs[off + q]? = some recs[q]',
                                                                 'GoodIn': '@[expose] def GoodIn (P : Prior) '
                                                                           '(c0 : Ctr) (recs : Array '
                                                                           'LineRec) (j : Nat) (v : TV) : '
                                                                           'Prop :=\n'
                                                                           '  ∀ Γ off, Emb Γ P c0 off recs → '
                                                                           'Good Γ j v',
                                                                 'TBI': 'structure TBI (P : Prior) (c0 : '
                                                                        'Ctr) (recs : Array LineRec) (t : '
                                                                        'Tb) (inj : α → TV) (p : Nat)\n'
                                                                        '    (d : Array α) (lt : ByteArray) '
                                                                        '(ls : Array Nat) (np f : Nat) (ids '
                                                                        ': Array Nat) (b : Nat) :\n'
                                                                        '    Prop where\n'
                                                                        '  size : d.size = (idsT t '
                                                                        '(recs.toList.take p)).length\n'
                                                                        '  ltsz : lt.size = d.size\n'
                                                                        '  lssz : ls.size = d.size\n'
                                                                        '  shape : (ids.isEmpty = true ∧ ∀ k '
                                                                        '(h : k < (idsT t (recs.toList.take '
                                                                        'p)).length),\n'
                                                                        '      (idsT t (recs.toList.take '
                                                                        'p))[k] = f + k) ∨\n'
                                                                        '    (ids.isEmpty = false ∧ '
                                                                        'ids.toList = idsT t '
                                                                        '(recs.toList.take p))\n'
                                                                        '  incr : Incr (idsT t '
                                                                        '(recs.toList.take p))\n'
                                                                        '  last : ∀ i, (idsT t '
                                                                        '(recs.toList.take p)).getLast? = '
                                                                        'some i → b = i + 1\n'
                                                                        '  head : ∀ i, (idsT t '
                                                                        '(recs.toList.take p)).head? = some '
                                                                        'i → f = i\n'
                                                                        '  lsLt : ∀ k, k < d.size → byteN lt '
                                                                        'k = 1 → ls.getD k 0 < np\n'
                                                                        "  lsInj : ∀ k k', k < d.size → k' < "
                                                                        'd.size → byteN lt k = 1 → byteN lt '
                                                                        "k' = 1 →\n"
                                                                        "    ls.getD k 0 = ls.getD k' 0 → k "
                                                                        "= k'\n"
                                                                        '  good : ∀ k v, d[k]? = some v → '
                                                                        'byteN lt k ≠ 1 →\n'
                                                                        '    GoodIn P c0 recs ((idsT t '
                                                                        '(recs.toList.take p)).getD k 0) '
                                                                        '(inj v)',
                                                                 'TB.lateAt': '@[expose] def TB.lateAt (t : '
                                                                              'TB α) (k s : Nat) : Prop :=\n'
                                                                              '  k < t.d.size ∧ byteN t.late '
                                                                              'k = 1 ∧ t.ls.getD k 0 = s',
                                                                 'PendI': '@[expose] def PendI (recs : Array '
                                                                          'LineRec) (p : Nat) (pend : Array '
                                                                          'Pend) (tn : TB Name)\n'
                                                                          '    (tl : TB Level) (te : TB '
                                                                          'Expr) : Prop :=\n'
                                                                          '  ∀ e ∈ pend.toList, e.pos < p ∧\n'
                                                                          '    e.kn = (idsT .n '
                                                                          '(recs.toList.take e.pos)).length '
                                                                          '∧\n'
                                                                          '    e.kl = (idsT .l '
                                                                          '(recs.toList.take e.pos)).length '
                                                                          '∧\n'
                                                                          '    e.ke = (idsT .e '
                                                                          '(recs.toList.take e.pos)).length '
                                                                          '∧\n'
                                                                          '    (match recs[e.pos]? with\n'
                                                                          '     | some (.name _ _) => '
                                                                          'tn.lateAt e.kn e.s\n'
                                                                          '     | some (.level _ _) => '
                                                                          'tl.lateAt e.kl e.s\n'
                                                                          '     | some (.expr _ _) => '
                                                                          'te.lateAt e.ke e.s\n'
                                                                          '     | _ => False)',
                                                                 'TB.I': '@[expose] def TB.I (P : Prior) (c0 '
                                                                         ': Ctr) (recs : Array LineRec) (t : '
                                                                         'Tb) (inj : α → TV) (p : Nat)\n'
                                                                         '    (x : TB α) : Prop :=\n'
                                                                         '  TBI P c0 recs t inj p x.d x.late '
                                                                         'x.ls x.np x.first x.ids x.b',
                                                                 'R0I': 'structure R0I (P : Prior) (c0 : '
                                                                        'Ctr) (recs : Array LineRec) (p : '
                                                                        'Nat) (tn : TB Name)\n'
                                                                        '    (tl : TB Level) (te : TB Expr) '
                                                                        '(pend : Array Pend) : Prop where\n'
                                                                        '  n : tn.I P c0 recs .n TV.n p\n'
                                                                        '  l : tl.I P c0 recs .l TV.l p\n'
                                                                        '  e : te.I P c0 recs .e TV.e p\n'
                                                                        '  pend : PendI recs p pend tn tl '
                                                                        'te'}}
ROCQ_CONTROLS = {'ExportRoundsEmbedding': ['Definition Emb G P c0 off recs:=prior G=P/\\start G=c0/\\off+length '
                           'recs<=length(records G)/\\\n'
                           ' forall q r,nth_error recs q=Some r->nth_error(records G)(off+q)=Some r.\n',
                           'Definition GoodIn P c0 recs j v:=forall G off,Emb G P c0 off recs->Good G j '
                           'v.\n'],
 'ExportRoundsSelector': ['Inductive Sel:Type->Type:=Names:Sel Name|Levels:Sel Level|Expressions:Sel Expr.\n',
                          'Definition table A(Sel:Sel A):Tb:=match Sel with '
                          'Names=>N|Levels=>L|Expressions=>E end.\n',
                          'Definition inject A(Sel:Sel A):A->TV:=match Sel in Sel B return B->TV with\n'
                          ' |Names=>NameValue|Levels=>LevelValue|Expressions=>ExprValue end.\n',
                          'Definition pages A(Sel:Sel A):ExportRoundsPages.Prior->ExportRoundsPages.Pages '
                          'A:=match Sel in Sel B return ExportRoundsPages.Prior->ExportRoundsPages.Pages B '
                          'with\n'
                          ' '
                          '|Names=>ExportRoundsPages.names|Levels=>ExportRoundsPages.levels|Expressions=>ExportRoundsPages.expressions '
                          'end.\n'],
 'ExportRoundsZeroReferences': ['Definition Entries A(Sel:Sel A)P c0 recs(t:ExportRoundsBuilder.TB '
                                'A)values:=forall k v,\n'
                                ' nth_error(ExportRoundsBuilder.data t)k=Some '
                                'v->ExportRoundsChunkTable.byteN(ExportRoundsBuilder.late t)k<>1->\n'
                                ' GoodIn P c0 recs(nth k values 0)(inject A Sel v).\n'],
 'ExportRoundsZeroGood': ['Definition EntriesAll P c0 recs s prefix:=\n'
                          ' ExportRoundsZeroReferences.Entries Name ExportRoundsSelector.Names P c0 '
                          'recs(ExportRoundsZero.names s)\n'
                          '  (ExportRoundsRecordKeys.idsT ExportRoundsZeroLookup.NameTable prefix)/\\\n'
                          ' ExportRoundsZeroReferences.Entries Level ExportRoundsSelector.Levels P c0 '
                          'recs(ExportRoundsZero.levels s)\n'
                          '  (ExportRoundsRecordKeys.idsT ExportRoundsZeroLookup.LevelTable prefix)/\\\n'
                          ' ExportRoundsZeroReferences.Entries Expr ExportRoundsSelector.Expressions P c0 '
                          'recs(ExportRoundsZero.expressions s)\n'
                          '  (ExportRoundsRecordKeys.idsT ExportRoundsZeroLookup.ExprTable prefix).\n'],
 'ExportRoundsPending': ['Definition LateAt A(t:ExportRoundsBuilder.TB A)k '
                         'slot:=k<length(ExportRoundsBuilder.data t)/\\\n'
                         ' ExportRoundsChunkTable.byteN(ExportRoundsBuilder.late t)k=1/\\nth '
                         'k(ExportRoundsBuilder.slots t)0=slot.\n',
                         'Definition RecordOK recs p n l e pe:=pos pe<p/\\\n'
                         ' kn pe=length(ExportRoundsRecordKeys.idsT NameTable(firstn(pos pe)recs))/\\\n'
                         ' kl pe=length(ExportRoundsRecordKeys.idsT LevelTable(firstn(pos pe)recs))/\\\n'
                         ' ke pe=length(ExportRoundsRecordKeys.idsT ExprTable(firstn(pos pe)recs))/\\\n'
                         ' match nth_error recs(pos pe)with\n'
                         ' |Some(LRName _ _)=>LateAt Name n(kn pe)(slot pe)\n'
                         ' |Some(LRLevel _ _)=>LateAt Level l(kl pe)(slot pe)\n'
                         ' |Some(LRExpr _ _)=>LateAt Expr e(ke pe)(slot pe)|_=>False end.\n',
                         'Definition PendI recs p ps n l e:=forall pe,In pe ps->RecordOK recs p n l e pe.\n',
                         'Definition Invariant recs p s:=PendI recs p(pend s)(names s)(levels s)(expressions '
                         's).\n']}
SCOPE = ('Complete source round0_spec: every successful actual first-round execution has exact key/count, ordering, '
 'last/first key, byte/slot size and unique late-number invariants; every completed entry is GoodIn in every '
 'containing source window; every pending entry has its original record position, all three prefix counts '
 'and its actual allocated late slot. Lookup success derives source Good and allowed-reference bounds from '
 'the actual prior/own-table branches. These are reviewed transcriptions of the pinned source definitions '
 'and proofs. Later-round lookup/execution, accepted-window assembly, owner protocol and native execution '
 'remain open.')
def main():
    for p,h in PINS.items():
        assert sha(ROOT.parent/p)==h,p
        for body in SOURCE_CONTROLS[p].values():contains((ROOT.parent/p).read_text(),body)
    for m,bodies in ROCQ_CONTROLS.items():
        for body in bodies:contains((ROOT/'rocq'/f'{m}.v').read_text(),body)
    print(json.dumps({'status':'passed','source_files':PINS,'complete_source_controls':SOURCE_CONTROLS,
      'rocq_sources':{f'rocq/{m}.v':sha(ROOT/'rocq'/f'{m}.v')for m in MODULES},
      'endpoints':['ExportRoundsEmbedding.nonempty_counter','ExportRoundsZeroReferences.refs',
        'ExportRoundsZeroGood.entry','ExportRoundsZeroGoodRun.computed_entries',
        'ExportRoundsPendingStep.step_pending','ExportRoundsPendingRun.round0_spec'],'scope':SCOPE},indent=2))
if __name__=='__main__':main()
