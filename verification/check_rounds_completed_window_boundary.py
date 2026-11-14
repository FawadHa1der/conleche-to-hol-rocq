#!/usr/bin/env python3
"""Identity gate for reviewed completed-window serial publication contracts."""
import hashlib,json
from pathlib import Path
from check_string_iteration_boundary import contains
ROOT=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
PINS = {'upstream-con-leche/ConLeche/Frontend/RoundsWork.lean': 'b00c145b937629de43bedacffea8bf6766553e182aef19c098ce9393cadb7ff7',
 'upstream-con-leche/ConLeche/Verify/Frontend/Rounds.lean': '031e86f1f8f61fa8792ced93abba07286725834b948530907cd2bf96f9ba5be1',
 'upstream-con-leche/ConLeche/Verify/Frontend/RoundsWork.lean': 'e2ac87bae33f74aeb0c57c0bdf7f38c37ec12f7da78bf940e54db65abefd5b88'}
MODULES = ['ExportRoundsIncreasing',
 'ExportRoundsWindowOrder',
 'ExportRoundsWindowLimits',
 'ExportRoundsWindowFull',
 'ExportRoundsWindowGeometry',
 'ExportRoundsWindowSegment',
 'ExportRoundsWindowPublication',
 'ExportRoundsWindowPositions',
 'ExportRoundsLookupWitness',
 'ExportRoundsWindowBinding',
 'ExportRoundsWindowGoodTables',
 'ExportRoundsDeclarations',
 'ExportRoundsDeclarationView',
 'ExportRoundsDeclarationSpec',
 'ExportRoundsWindowDeclarations',
 'ExportRoundsWindowSerial']
SOURCE_CONTROLS = {'upstream-con-leche/ConLeche/Frontend/RoundsWork.lean': {'vN': '@[inline] def vN (P : @& Prior) (W : @& '
                                                                'Win) (b j : Nat) : Except String Name :=\n'
                                                                '  match (if j < b then (if j < W.c0.n then '
                                                                'P.n.get j else W.n.get j) else none) with\n'
                                                                '  | some n => pure n\n'
                                                                '  | none => throw s!"undefined name index '
                                                                '{j}"',
                                                          'vL': '@[inline] def vL (P : @& Prior) (W : @& '
                                                                'Win) (b j : Nat) : Except String Level :=\n'
                                                                '  match (if j < b then (if j < W.c0.l then '
                                                                'P.l.get j else W.l.get j) else none) with\n'
                                                                '  | some l => pure l\n'
                                                                '  | none => throw s!"undefined level index '
                                                                '{j}"',
                                                          'vE': '@[inline] def vE (P : @& Prior) (W : @& '
                                                                'Win) (b j : Nat) : Except String Expr :=\n'
                                                                '  match (if j < b then (if j < W.c0.e then '
                                                                'P.e.get j else W.e.get j) else none) with\n'
                                                                '  | some e => pure e\n'
                                                                '  | none => throw s!"undefined expr index '
                                                                '{j}"',
                                                          'chunkDeclsGo': 'def chunkDeclsGo (P : @& Prior) '
                                                                          '(W : @& Win) (d : @& Array '
                                                                          'LineRec) (i : Nat) (ct : Ctr)\n'
                                                                          '    (acc : Array Declaration) : '
                                                                          'Option (Array Declaration) :=\n'
                                                                          '  if h : i < d.size then\n'
                                                                          '    match d[i] with\n'
                                                                          '    | .decl r =>\n'
                                                                          '      match declOfF (vN P W ct.n) '
                                                                          '(vL P W ct.l) (vE P W ct.e) r '
                                                                          'with\n'
                                                                          '      | .ok (.inl x) => '
                                                                          'chunkDeclsGo P W d (i + 1) ct '
                                                                          '(acc.push x)\n'
                                                                          '      | _ => none\n'
                                                                          '    | r => chunkDeclsGo P W d (i '
                                                                          '+ 1) (ct.step r) acc\n'
                                                                          '  else some acc\n'
                                                                          'termination_by d.size - i',
                                                          'chunkDecls': 'def chunkDecls (P : @& Prior) (W : '
                                                                        '@& Win) (c : Nat) (d : @& Array '
                                                                        'LineRec) :\n'
                                                                        '    Option (Array Declaration) :=\n'
                                                                        '  chunkDeclsGo P W d 0 (W.start c) '
                                                                        '#[]'},
 'upstream-con-leche/ConLeche/Verify/Frontend/Rounds.lean': {'SegOK': 'structure SegOK (s : Seg α) (lo hi : '
                                                                      'Nat) : Prop where\n'
                                                                      '  tabs : s.tabs.size = s.keys.size\n'
                                                                      '  mono : s.mono\n'
                                                                      '  lo : s.starts.getD 0 0 = lo\n'
                                                                      '  hi : s.starts.getD s.keys.size 0 = '
                                                                      'hi\n'
                                                                      '  keys : ∀ c (h : c < s.keys.size), ∃ '
                                                                      'l, s.keys[c].Rep l ∧ Incr l ∧\n'
                                                                      '    ∀ k, k < s.keys[c].cnt → '
                                                                      's.starts.getD c 0 ≤ s.keys[c].keyOf k '
                                                                      '∧\n'
                                                                      '      s.keys[c].keyOf k < '
                                                                      's.starts.getD (c + 1) 0\n'
                                                                      '  full : ∀ c (h : c < s.keys.size) k, '
                                                                      'k < s.keys[c].cnt → (s.getAt c '
                                                                      'k).isSome'},
 'upstream-con-leche/ConLeche/Verify/Frontend/RoundsWork.lean': {'ViewBelow': '@[expose] def ViewBelow (Γ : '
                                                                              'WCtx) (P : Prior) (W : Win) '
                                                                              '(off n : Nat) (T : Tabs) : '
                                                                              'Prop :=\n'
                                                                              '  ∀ q, q ≤ n → ∀ {α : Type} '
                                                                              '(S : Sel α) j, j < (Γ.ctr '
                                                                              '(off + q)).at S.tb →\n'
                                                                              '    S.tab T j = if j < '
                                                                              'W.c0.at S.tb then (S.pages '
                                                                              'P).get j else (S.seg W).get '
                                                                              'j'}}
ROCQ_CONTROLS = {'ExportRoundsWindowPublication': ['Definition PriorInv P c:=ExportRoundsPublishedPages.Inv '
                                   'Name(ExportRoundsPages.names P)(ExportRoundsCounters.names c)/\\\n'
                                   ' ExportRoundsPublishedPages.Inv Level(ExportRoundsPages.levels '
                                   'P)(ExportRoundsCounters.levels c)/\\\n'
                                   ' ExportRoundsPublishedPages.Inv Expr(ExportRoundsPages.expressions '
                                   'P)(ExportRoundsCounters.expressions c).\n',
                                   'Definition default_for A(Sel:Sel A):ExportRoundsZero.Defaults->A:=match '
                                   'Sel in Sel B return ExportRoundsZero.Defaults->B with\n'
                                   ' '
                                   '|Names=>ExportRoundsZero.defaultName|Levels=>ExportRoundsZero.defaultLevel|Expressions=>ExportRoundsZero.defaultExpr '
                                   'end.\n',
                                   'Definition published A default P seg '
                                   'owners:=ExportRoundsPublishedPages.after A P seg\n'
                                   ' (ExportRoundsPagePartition.join _ (ExportRoundsPageSlices.finSlice A '
                                   'default P seg owners)owners).\n',
                                   'Definition prior_after defaults P W owners:=ExportRoundsPages.mkPrior\n'
                                   ' (published Name(ExportRoundsZero.defaultName '
                                   'defaults)(ExportRoundsPages.names P)(ExportRoundsWindow.names W)owners)\n'
                                   ' (published Level(ExportRoundsZero.defaultLevel '
                                   'defaults)(ExportRoundsPages.levels P)(ExportRoundsWindow.levels '
                                   'W)owners)\n'
                                   ' (published Expr(ExportRoundsZero.defaultExpr '
                                   'defaults)(ExportRoundsPages.expressions '
                                   'P)(ExportRoundsWindow.expressions W)owners).\n'],
 'ExportRoundsLookupWitness': ['Definition Witness A(s:Seg A)j v:=exists c K k,nth_error(keys s)c=Some '
                               'K/\\ExportRoundsKeys.idx K j=Some k/\\getAt A s c k=Some v.\n'],
 'ExportRoundsWindowGoodTables': ["Definition View P W P':=forall A(Sel:Sel A)j,ExportRoundsPages.get "
                                  "A(pages A Sel P')j=\n"
                                  ' ExportRoundsPublishedLookup.pageView A(pages A Sel '
                                  'P)(ExportRoundsLaterContext.segment A Sel W)\n'
                                  ' (atTable(ExportRoundsWindow.c0 W)(table A '
                                  'Sel))(atTable(ExportRoundsWindow.cEnd W)(table A Sel))j.\n'],
 'ExportRoundsDeclarations': ['Definition view A prior seg lo j:=if j<?lo then ExportRoundsPages.get A prior '
                              'j else ExportRoundsSegment.get A seg j.\n',
                              'Definition vN P W b:=lookup Name ExportC.Names(view '
                              'Name(ExportRoundsPages.names P)(ExportRoundsWindow.names '
                              'W)(names(ExportRoundsWindow.c0 W)))b.\n',
                              'Definition vL P W b:=lookup Level ExportC.Levels(view '
                              'Level(ExportRoundsPages.levels P)(ExportRoundsWindow.levels '
                              'W)(levels(ExportRoundsWindow.c0 W)))b.\n',
                              'Definition vE P W b:=lookup Expr ExportC.Expressions(view '
                              'Expr(ExportRoundsPages.expressions P)(ExportRoundsWindow.expressions '
                              'W)(expressions(ExportRoundsWindow.c0 W)))b.\n',
                              'Definition lk P W ct:=ExportC.mkLk(vN P W(names ct))(vL P W(levels ct))(vE P '
                              'W(expressions ct)).\n',
                              'Fixpoint runList P W records ct acc:=match records with\n'
                              ' |[]=>Some acc\n'
                              ' |LRDecl d::rs=>match ExportC.declOf(lk P W ct)d with inr value=>runList P W '
                              'rs ct(acc++[value])|inl _=>None end\n'
                              ' |r::rs=>runList P W rs(step ct r)acc end.\n',
                              'Definition go P W records i ct acc:=runList P W(skipn i records)ct acc.\n',
                              'Definition chunkDecls P W c records:=go P W records '
                              '0(ExportRoundsWindow.start W c)[].\n'],
 'ExportRoundsDeclarationSpec': ['Fixpoint Declared T ct records:Prop:=match records with\n'
                                 ' |[]=>True|LRDecl d::rs=>(exists value,ExportC.declOf(cutLk T ct)d=inr '
                                 'value)/\\Declared T ct rs\n'
                                 ' |r::rs=>Declared T(step ct r)rs end.\n']}
SCOPE = ('Actual accepted completed windows derive serially increasing original records, exact endpoint counters, '
 'segment geometry/fullness, and valid prior tables from actual joined owner page slices. Every original '
 'binding is readable and every returned stored value is Good; these derive the complete source GoodTabs '
 'contract. The exact chunkDeclsGo/chunkDecls pass uses source prior/window cut lookups; its successful '
 'execution establishes every serial declaration builder and the exact declaration order. Actual completed '
 'rounds, successful chunk declaration passes and prior-held state therefore compose to the serial record '
 'fold, final held state, final counters and valid published prior. Owner completion/scheduling/protocol, '
 'byte-level chunkStep composition and native execution remain to be connected.')
def main():
    for p,h in PINS.items():
        assert sha(ROOT.parent/p)==h,p
        for body in SOURCE_CONTROLS[p].values():contains((ROOT.parent/p).read_text(),body)
    for m,bodies in ROCQ_CONTROLS.items():
        for body in bodies:contains((ROOT/'rocq'/f'{m}.v').read_text(),body)
    print(json.dumps({'status':'passed','source_files':PINS,'complete_source_controls':SOURCE_CONTROLS,
      'rocq_sources':{f'rocq/{m}.v':sha(ROOT/'rocq'/f'{m}.v')for m in MODULES},
      'endpoints':['ExportRoundsWindowOrder.increasing','ExportRoundsWindowSegment.complete','ExportRoundsWindowGoodTables.published','ExportRoundsWindowDeclarations.all','ExportRoundsWindowSerial.serial'],'scope':SCOPE},indent=2))
if __name__=='__main__':main()
