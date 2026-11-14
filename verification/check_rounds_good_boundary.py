#!/usr/bin/env python3
"""Identity gate for reviewed Good/Dense source transcriptions and contracts."""
import hashlib,json
from pathlib import Path
from check_string_iteration_boundary import contains
ROOT=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
PINS = {'upstream-con-leche/ConLeche/Verify/Frontend/Good.lean': '90388ca4e5d2cc7d1e54a44d6ea784778c0bf3e37d67f28235c8603af7ac325e',
 'upstream-con-leche/ConLeche/Verify/Frontend/Dense.lean': 'd553329b1a2392f60f847372428d0ab36c9ccb611bb0bd364ee0f1e0d52f9fc8'}
MODULES = ['ExportRoundsCounterOrder',
 'ExportRoundsTagged',
 'ExportRoundsGood',
 'ExportRoundsGoodTables',
 'ExportLookupCongruence',
 'ExportRoundsHolds',
 'ExportRoundsLineOK',
 'ExportRoundsAllOK',
 'ExportRoundsGoodGaps',
 'ExportRoundsGoodSerial']
SOURCE_CONTROLS = {'upstream-con-leche/ConLeche/Verify/Frontend/Good.lean': {'Tb': 'inductive Tb where\n'
                                                                 '  | n\n'
                                                                 '  | l\n'
                                                                 '  | e\n'
                                                                 '  deriving DecidableEq',
                                                           'ctrAt': '@[expose] def ctrAt (c : Ctr) (rs : '
                                                                    'List LineRec) (p : Nat) : Ctr := '
                                                                    'c.stepAll (rs.take p)',
                                                           'WCtx': 'structure WCtx where\n'
                                                                   '  P : Prior\n'
                                                                   '  c0 : Ctr\n'
                                                                   '  rs : List LineRec',
                                                           'TV': 'inductive TV where\n'
                                                                 '  | n (x : Name)\n'
                                                                 '  | l (x : Level)\n'
                                                                 '  | e (x : Expr)',
                                                           'TV.tb': '@[expose] def TV.tb : TV → Tb\n'
                                                                    '  | .n _ => .n\n'
                                                                    '  | .l _ => .l\n'
                                                                    '  | .e _ => .e',
                                                           'Tabs.at': '@[expose] def Tabs.at (T : Tabs) : Tb '
                                                                      '→ Nat → Option TV\n'
                                                                      '  | .n, j => (T.n j).map .n\n'
                                                                      '  | .l, j => (T.l j).map .l\n'
                                                                      '  | .e, j => (T.e j).map .e',
                                                           'lkAt': '@[expose] def lkAt {ε : Type} (nm : Nat '
                                                                   '→ Except ε Name) (lv : Nat → Except ε '
                                                                   'Level)\n'
                                                                   '    (ex : Nat → Except ε Expr) : Tb → '
                                                                   'Nat → Option TV\n'
                                                                   '  | .n, i => match nm i with | .ok w => '
                                                                   'some (.n w) | .error _ => none\n'
                                                                   '  | .l, i => match lv i with | .ok w => '
                                                                   'some (.l w) | .error _ => none\n'
                                                                   '  | .e, i => match ex i with | .ok w => '
                                                                   'some (.e w) | .error _ => none',
                                                           'ExtAt': "@[expose] def ExtAt {ε ε' : Type} (nm : "
                                                                    'Nat → Except ε Name) (lv : Nat → Except '
                                                                    'ε Level)\n'
                                                                    "    (ex : Nat → Except ε Expr) (nm' : "
                                                                    "Nat → Except ε' Name) (lv' : Nat → "
                                                                    "Except ε' Level)\n"
                                                                    "    (ex' : Nat → Except ε' Expr) : Prop "
                                                                    ':=\n'
                                                                    '  ∀ t i v, lkAt nm lv ex t i = some v → '
                                                                    "lkAt nm' lv' ex' t i = some v",
                                                           'lineVal': '@[expose] def lineVal {ε : Type} (nm '
                                                                      ': Nat → Except ε Name) (lv : Nat → '
                                                                      'Except ε Level)\n'
                                                                      '    (ex : Nat → Except ε Expr) : '
                                                                      'LineRec → Option (Except ε TV)\n'
                                                                      '  | .name _ x => some (TV.n <$> '
                                                                      'nameOfF nm lv ex x)\n'
                                                                      '  | .level _ x => some (TV.l <$> '
                                                                      'levelOfF nm lv ex x)\n'
                                                                      '  | .expr _ x => some (TV.e <$> '
                                                                      'exprOfF nm lv ex x)\n'
                                                                      '  | _ => none',
                                                           'Good': 'inductive Good (Γ : WCtx) : Nat → TV → '
                                                                   'Prop where\n'
                                                                   '  | prior {t : Tb} {j : Nat} {v : TV} : '
                                                                   'j < Γ.c0.at t → Γ.P.tabs.at t j = some v '
                                                                   '→ Good Γ j v\n'
                                                                   '  | line {ε : Type} {p j : Nat} {r : '
                                                                   'LineRec} {t : Tb} {v : TV} (nm : Nat → '
                                                                   'Except ε Name)\n'
                                                                   '      (lv : Nat → Except ε Level) (ex : '
                                                                   'Nat → Except ε Expr) :\n'
                                                                   '      Γ.rs[p]? = some r → r.idAt t = '
                                                                   'some j →\n'
                                                                   "      (∀ t' i w, lkAt nm lv ex t' i = "
                                                                   'some w → Good Γ i w) →\n'
                                                                   "      (∀ t' i w, lkAt nm lv ex t' i = "
                                                                   "some w → i < Γ.c0.at t' ∨ i < (Γ.ctr "
                                                                   "p).at t') →\n"
                                                                   '      lineVal nm lv ex r = some (.ok v) '
                                                                   '→ Good Γ j v',
                                                           'GoodTabs': 'structure GoodTabs (Γ : WCtx) (T : '
                                                                       'Tabs) : Prop where\n'
                                                                       '  inc : IncAll Γ.c0 Γ.rs\n'
                                                                       '  keep : ∀ t j, j < Γ.c0.at t → T.at '
                                                                       't j = Γ.P.tabs.at t j\n'
                                                                       '  good : ∀ t j v, Γ.c0.at t ≤ j → '
                                                                       'T.at t j = some v → Good Γ j v\n'
                                                                       '  full : ∀ t p (h : p < Γ.rs.length) '
                                                                       'i, Γ.rs[p].idAt t = some i → (T.at t '
                                                                       'i).isSome',
                                                           'BoundBefore': 'def BoundBefore (Γ : WCtx) (t : '
                                                                          'Tb) (j n : Nat) : Prop :=\n'
                                                                          '  ∀ q (hq : q < Γ.rs.length), '
                                                                          'Γ.rs[q].idAt t = some j → q < n'},
 'upstream-con-leche/ConLeche/Verify/Frontend/Dense.lean': {'Holds': 'structure Holds (st : StateD) (T : '
                                                                     'Tabs) (c : Ctr) : Prop where\n'
                                                                     '  n : ∀ j, st.names.get? j = if j < '
                                                                     'c.n then T.n j else none\n'
                                                                     '  l : ∀ j, st.levels.get? j = if j < '
                                                                     'c.l then T.l j else none\n'
                                                                     '  e : ∀ j, st.exprs.get? j = if j < '
                                                                     'c.e then T.e j else none',
                                                            'LineOK': '@[expose] def LineOK (T : Tabs) (c : '
                                                                      'Ctr) : LineRec → Prop\n'
                                                                      '  | .name i r => c.n ≤ i ∧ (∀ j, c.n '
                                                                      '≤ j → j < i → T.n j = none) ∧\n'
                                                                      '      ∃ v, T.n i = some v ∧ nameOf '
                                                                      '(cutLk T c) r = .ok v\n'
                                                                      '  | .level i r => c.l ≤ i ∧ (∀ j, c.l '
                                                                      '≤ j → j < i → T.l j = none) ∧\n'
                                                                      '      ∃ v, T.l i = some v ∧ levelOf '
                                                                      '(cutLk T c) r = .ok v\n'
                                                                      '  | .expr i r => c.e ≤ i ∧ (∀ j, c.e '
                                                                      '≤ j → j < i → T.e j = none) ∧\n'
                                                                      '      ∃ v, T.e i = some v ∧ exprOf '
                                                                      '(cutLk T c) r = .ok v\n'
                                                                      '  | .decl d => ∃ x, declOf (cutLk T '
                                                                      'c) d = .ok (.inl x)\n'
                                                                      '  | .header => True\n'
                                                                      '  | .blank => True',
                                                            'lineDecl': '@[expose] def lineDecl (T : Tabs) '
                                                                        '(c : Ctr) : LineRec → Option '
                                                                        'Declaration\n'
                                                                        '  | .decl d => match declOf (cutLk '
                                                                        'T c) d with\n'
                                                                        '    | .ok (.inl x) => some x\n'
                                                                        '    | _ => none\n'
                                                                        '  | _ => none',
                                                            'AllOK': '@[expose] def AllOK (T : Tabs) : Ctr → '
                                                                     'List LineRec → Prop\n'
                                                                     '  | _, [] => True\n'
                                                                     '  | c, r :: rs => LineOK T c r ∧ AllOK '
                                                                     'T (c.step r) rs',
                                                            'declsAlong': '@[expose] def declsAlong (T : '
                                                                          'Tabs) : Ctr → List LineRec → '
                                                                          'Array Declaration → Array '
                                                                          'Declaration\n'
                                                                          '  | _, [], acc => acc\n'
                                                                          '  | c, r :: rs, acc => declsAlong '
                                                                          'T (c.step r) rs\n'
                                                                          '      (match lineDecl T c r with\n'
                                                                          '       | some x => acc.push x\n'
                                                                          '       | none => acc)',
                                                            'IncAll': '@[expose] def IncAll : Ctr → List '
                                                                      'LineRec → Prop\n'
                                                                      '  | _, [] => True\n'
                                                                      '  | c, r :: rs => c.fits r = true ∧ '
                                                                      'IncAll (c.step r) rs'}}
ROCQ_CONTROLS = {'ExportRoundsCounterOrder': ['Inductive Tb:=N|L|E.\n',
                              'Definition atTable c table:=match table with N=>names c|L=>levels '
                              'c|E=>expressions c end.\n',
                              'Definition wt table:=match table with '
                              'N=>ExportRoundsZeroLookup.NameTable|L=>ExportRoundsZeroLookup.LevelTable|E=>ExportRoundsZeroLookup.ExprTable '
                              'end.\n',
                              'Definition idAt table record:=ExportRoundsRecordKeys.idAt(wt table)record.\n',
                              'Definition ctrAt c records p:=stepAll c(firstn p records).\n'],
 'ExportRoundsTagged': ['Inductive TV:=NameValue(v:Name)|LevelValue(v:Level)|ExprValue(v:Expr).\n',
                        'Definition tag v:=match v with NameValue _=>N|LevelValue _=>L|ExprValue _=>E end.\n',
                        'Definition tableAt(T:ExportRoundsCounters.Tabs)t j:=match t with\n'
                        ' |N=>option_map NameValue(ExportRoundsCounters.tabNames T j)\n'
                        ' |L=>option_map LevelValue(ExportRoundsCounters.tabLevels T j)\n'
                        ' |E=>option_map ExprValue(ExportRoundsCounters.tabExpressions T j)end.\n',
                        'Definition answer Err A(r:(Err+A)%type):=match r with inl _=>None|inr v=>Some v '
                        'end.\n',
                        'Definition lkAt Err(Lk:ExportRoundBuilders.Lk Err)t j:=match t with\n'
                        ' |N=>option_map NameValue(answer Err Name(ExportRoundBuilders.name Err Lk j))\n'
                        ' |L=>option_map LevelValue(answer Err Level(ExportRoundBuilders.level Err Lk j))\n'
                        ' |E=>option_map ExprValue(answer Err Expr(ExportRoundBuilders.expr Err Lk j))end.\n',
                        'Definition mapResult Err A B(f:A->B)(r:(Err+A)%type):(Err+B)%type:=match r with inl '
                        'e=>inl e|inr v=>inr(f v)end.\n',
                        'Definition lineVal Err bad Lk record:=match record with\n'
                        ' |LRName _ x=>Some(mapResult Err Name TV NameValue(ExportRoundBuilders.nameOf Err '
                        'Lk x))\n'
                        ' |LRLevel _ x=>Some(mapResult Err Level TV LevelValue(ExportRoundBuilders.levelOf '
                        'Err Lk x))\n'
                        ' |LRExpr _ x=>Some(mapResult Err Expr TV ExprValue(ExportRoundBuilders.exprOf Err '
                        'bad Lk x))\n'
                        ' |_=>None end.\n',
                        "Definition ExtAt Err Err'(a:ExportRoundBuilders.Lk Err)(b:ExportRoundBuilders.Lk "
                        "Err'):=\n"
                        " forall t j v,lkAt Err a t j=Some v->lkAt Err' b t j=Some v.\n"],
 'ExportRoundsGood': ['Record '
                      'WCtx:=mkWCtx{prior:ExportRoundsPages.Prior;start:ExportRoundsCounters.Ctr;records:list '
                      'LineRec}.\n',
                      'Definition ctr G p:=ctrAt(start G)(records G)p.\n',
                      'Definition Allowed G p t j:=j<atTable(start G)t\\/j<atTable(ctr G p)t.\n',
                      'Inductive Good(G:WCtx):nat->TV->Prop:=\n'
                      ' |GoodPrior:forall t j v,j<atTable(start G)t->tableAt(ExportRoundsPages.tabs(prior '
                      'G))t j=Some v->Good G j v\n'
                      ' |GoodLine:forall Err(bad:Err)p j r t v(Lk:ExportRoundBuilders.Lk Err),\n'
                      '  nth_error(records G)p=Some r->idAt t r=Some j->\n'
                      "  (forall t' i w,lkAt Err Lk t' i=Some w->Good G i w)->\n"
                      "  (forall t' i w,lkAt Err Lk t' i=Some w->Allowed G p t' i)->\n"
                      '  lineVal Err bad Lk r=Some(inr v)->Good G j v.\n',
                      'Record GoodTabs G T:Prop:=mkGoodTabs{\n'
                      ' increasing:ExportRoundsCounters.Increasing(start G)(records G);\n'
                      ' keep:forall t j,j<atTable(start G)t->tableAt T t '
                      'j=tableAt(ExportRoundsPages.tabs(prior G))t j;\n'
                      ' good:forall t j v,atTable(start G)t<=j->tableAt T t j=Some v->Good G j v;\n'
                      ' full:forall t p r j,nth_error(records G)p=Some r->idAt t r=Some j->exists v,tableAt '
                      'T t j=Some v}.\n',
                      'Definition BoundBefore G t j n:=forall q r,nth_error(records G)q=Some r->idAt t '
                      'r=Some j->q<n.\n',
                      'Definition Has T j v:=tableAt T(tag v)j=Some v.\n',
                      'Definition GoodPrefix G T n:=forall j v,Good G j v->BoundBefore G(tag v)j n->Has T j '
                      'v.\n'],
 'ExportRoundsHolds': ['Record Holds st T c:Prop:=mkHolds{\n'
                       ' names:forall j,table_get(st_names st)j=if j<?ExportRoundsCounters.names c then '
                       'tabNames T j else None;\n'
                       ' levels:forall j,table_get(st_levels st)j=if j<?ExportRoundsCounters.levels c then '
                       'tabLevels T j else None;\n'
                       ' expressions:forall j,table_get(st_exprs st)j=if j<?ExportRoundsCounters.expressions '
                       'c then tabExpressions T j else None}.\n'],
 'ExportRoundsLineOK': ['Definition LineOK T c record:=match record with\n'
                        ' |LRName i r=>ExportRoundsCounters.names c<=i/\\(forall '
                        'j,ExportRoundsCounters.names c<=j->j<i->tabNames T j=None)/\\\n'
                        '   exists v,tabNames T i=Some v/\\ExportC.nameOf(cutLk T c)r=inr v\n'
                        ' |LRLevel i r=>ExportRoundsCounters.levels c<=i/\\(forall '
                        'j,ExportRoundsCounters.levels c<=j->j<i->tabLevels T j=None)/\\\n'
                        '   exists v,tabLevels T i=Some v/\\ExportC.levelOf(cutLk T c)r=inr v\n'
                        ' |LRExpr i r=>ExportRoundsCounters.expressions c<=i/\\(forall '
                        'j,ExportRoundsCounters.expressions c<=j->j<i->tabExpressions T j=None)/\\\n'
                        '   exists v,tabExpressions T i=Some v/\\ExportC.exprOf(cutLk T c)r=inr v\n'
                        ' |LRDecl d=>exists value,ExportC.declOf(cutLk T c)d=inr value\n'
                        ' |_=>True end.\n',
                        'Definition lineDecl T c record:=match record with\n'
                        ' |LRDecl d=>match ExportC.declOf(cutLk T c)d with inr value=>Some value|_=>None '
                        'end|_=>None end.\n'],
 'ExportRoundsAllOK': ['Fixpoint AllOK T c records:Prop:=match records with[]=>True|r::rs=>LineOK T c '
                       'r/\\AllOK T(step c r)rs end.\n',
                       'Fixpoint declsAlong T c records acc:=match records with[]=>acc|r::rs=>\n'
                       ' declsAlong T(step c r)rs(match lineDecl T c r with Some '
                       'value=>acc++[value]|None=>acc end)end.\n'],
 'ExportRoundsGoodSerial': ['Definition DeclsOK G T:=forall p d,nth_error(records G)p=Some(LRDecl d)->\n'
                            ' exists value,ExportC.declOf(ExportRoundsCounters.cutLk T(ctr G p))d=inr '
                            'value.\n']}
SCOPE = ('The exact source Good invariant and GoodTabs hypotheses imply that every table record has its serial value '
 'and skipped index gaps are empty. Increasing counters locate bindings uniquely. With successful '
 'declaration builders and a serial state holding the initial cut tables, the complete actual '
 'Stream.applyList succeeds with exact final cut lookups, line count and declaration order. All serial '
 'declaration builders respect pointwise lookup equality without functional extensionality. These are '
 'reviewed source proof transcriptions; actual round0/roundR entry semantics, pending provenance, '
 'accepted-window assembly, owner protocol and native execution must still establish the hypotheses.')
def main():
    for p,h in PINS.items():
        assert sha(ROOT.parent/p)==h,p
        for body in SOURCE_CONTROLS[p].values():contains((ROOT.parent/p).read_text(),body)
    for m,bodies in ROCQ_CONTROLS.items():
        for body in bodies:contains((ROOT/'rocq'/f'{m}.v').read_text(),body)
    print(json.dumps({'status':'passed','source_files':PINS,'complete_source_controls':SOURCE_CONTROLS,
      'rocq_sources':{f'rocq/{m}.v':sha(ROOT/'rocq'/f'{m}.v')for m in MODULES},
      'endpoints':['ExportRoundsCounterOrder.unique','ExportRoundsTagged.line_mono','ExportRoundsGood.good_line',
        'ExportRoundsGoodTables.all_good_has','ExportLookupCongruence.declaration','ExportRoundsLineOK.serial_line',
        'ExportRoundsAllOK.serial','ExportRoundsGoodGaps.table_none','ExportRoundsGoodSerial.serial'],'scope':SCOPE},indent=2))
if __name__=='__main__':main()
