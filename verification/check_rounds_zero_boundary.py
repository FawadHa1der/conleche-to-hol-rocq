#!/usr/bin/env python3
"""Identity gate for reviewed first-round source transcriptions and contracts."""
import hashlib,json
from pathlib import Path
from check_string_iteration_boundary import contains
ROOT=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
PINS = {'upstream-con-leche/ConLeche/Frontend/ExportC.lean': 'c8d03e0252ef264cf5dfd5c0bb743434441f9e80f4004041148d9f0aa9c482f6',
 'upstream-con-leche/ConLeche/Frontend/RoundsWork.lean': 'b00c145b937629de43bedacffea8bf6766553e182aef19c098ce9393cadb7ff7'}
MODULES = ['ExportRoundBuilders',
 'ExportRoundBuilderRefinement',
 'ExportRoundsKeysPush',
 'ExportRoundsZeroLookup',
 'ExportRoundsBuilder',
 'ExportRoundsBuilderShape',
 'ExportRoundsZero',
 'ExportRoundsRecordKeys',
 'ExportRoundsZeroInvariant',
 'ExportRoundsZeroShape']
SOURCE_CONTROLS = {'upstream-con-leche/ConLeche/Frontend/ExportC.lean': {'nameOfF': '@[inline] def nameOfF (nm : Nat → Except '
                                                                  'ε Name) (_lv : Nat → Except ε Level) (_ex '
                                                                  ': Nat → Except ε Expr) (r : NameRec) : '
                                                                  'Except ε Name :=\n'
                                                                  '  match r with\n'
                                                                  '  | .str pre s => do pure (Name.str (← nm '
                                                                  'pre) s)\n'
                                                                  '  | .num pre n => do pure (Name.num (← nm '
                                                                  'pre) n)',
                                                       'levelOfF': '@[inline] def levelOfF (nm : Nat → '
                                                                   'Except ε Name) (lv : Nat → Except ε '
                                                                   'Level) (_ex : Nat → Except ε Expr) (r : '
                                                                   'LevelRec) : Except ε Level :=\n'
                                                                   '  match r with\n'
                                                                   '  | .succ u => do pure (Level.succ (← lv '
                                                                   'u))\n'
                                                                   '  | .max a b => do pure (Level.max (← lv '
                                                                   'a) (← lv b))\n'
                                                                   '  | .imax a b => do pure (Level.imax (← '
                                                                   'lv a) (← lv b))\n'
                                                                   '  | .param n => do pure (Level.param (← '
                                                                   'nm n))',
                                                       'exprOfF': '@[inline] def exprOfF (nm : Nat → Except '
                                                                  'ε Name) (lv : Nat → Except ε Level) (ex : '
                                                                  'Nat → Except ε Expr) (r : ExprRec) : '
                                                                  'Except ε Expr :=\n'
                                                                  '  match r with\n'
                                                                  '  | .bvar k => pure (Expr.mkBvar k)\n'
                                                                  '  | .sort u => do pure (Expr.mkSort (← lv '
                                                                  'u))\n'
                                                                  '  | .const n us => do\n'
                                                                  '    let nm ← nm n\n'
                                                                  '    let ls ← us.mapM lv\n'
                                                                  '    pure (Expr.mkConst nm ls)\n'
                                                                  '  | .app f a => do pure (Expr.mkApp (← ex '
                                                                  'f) (← ex a))\n'
                                                                  '  | .lam ty bd => do\n'
                                                                  '    pure (Expr.mkLam (← ex ty) (← ex '
                                                                  'bd))\n'
                                                                  '  | .forallE ty bd => do\n'
                                                                  '    pure (Expr.mkForallE (← ex ty) (← ex '
                                                                  'bd))\n'
                                                                  '  | .letE ty vl bd => do\n'
                                                                  '    pure (Expr.mkLetE (← ex ty) (← ex vl) '
                                                                  '(← ex bd))\n'
                                                                  '  | .proj tn ix s => do\n'
                                                                  '    pure (Expr.mkProj (← nm tn) ix (← ex '
                                                                  's))\n'
                                                                  '  | .natVal n => pure (Expr.mkLit '
                                                                  '(.natVal n))\n'
                                                                  '  | .strVal s => pure (Expr.mkLit '
                                                                  '(.strVal s))'},
 'upstream-con-leche/ConLeche/Frontend/RoundsWork.lean': {'WT': 'inductive WT where\n'
                                                                '  | none\n'
                                                                '  | name\n'
                                                                '  | level\n'
                                                                '  | expr\n'
                                                                '  deriving Inhabited',
                                                          'Miss': 'inductive Miss where\n'
                                                                  '  /-- not done yet: slot `k` of table `t` '
                                                                  'of chunk `c` (`t = .none`: not\n'
                                                                  '  known which) -/\n'
                                                                  '  | defer (c k : Nat) (t : WT)\n'
                                                                  '  | fail',
                                                          'TB': 'structure TB (α : Type) where\n'
                                                                '  d : Array α\n'
                                                                '  late : ByteArray\n'
                                                                '  ls : Array Nat\n'
                                                                '  np : Nat\n'
                                                                '  first : Nat\n'
                                                                '  ids : Array Nat\n'
                                                                '  b : Nat',
                                                          'keysPush': '@[inline] def keysPush (n first b : '
                                                                      'Nat) (ids : Array Nat) (id : Nat) : '
                                                                      'Array Nat :=\n'
                                                                      '  if n == 0 then ids\n'
                                                                      '  else if ids.isEmpty then\n'
                                                                      '    if id == b then ids else '
                                                                      '((Array.range n).map (first + '
                                                                      '·)).push id\n'
                                                                      '  else ids.push id',
                                                          'TB.keys': '@[inline] def TB.keys (t : TB α) : '
                                                                     'Keys := ⟨t.first, t.d.size, t.ids⟩',
                                                          'r0Look': '@[inline] def r0Look (pg : @& Pages α) '
                                                                    '(c0t c : Nat) (t : WT) (d : @& Array '
                                                                    'α)\n'
                                                                    '    (lt : @& ByteArray) (f : Nat) (ids '
                                                                    ': @& Array Nat) (b j : Nat) : Except '
                                                                    'Miss α :=\n'
                                                                    '  if j < c0t then\n'
                                                                    '    match pg.get j with\n'
                                                                    '    | some x => .ok x\n'
                                                                    '    | none => .error .fail\n'
                                                                    '  else if d.size == 0 then .error '
                                                                    '(.defer 0 0 .none)\n'
                                                                    '  else if j < b then\n'
                                                                    '    if f ≤ j then\n'
                                                                    '      let k := if ids.isEmpty then j - '
                                                                    'f else keysFind ids j 0 ids.size\n'
                                                                    '      if h : k < d.size then\n'
                                                                    '        if ids.isEmpty || ids.getD k 0 '
                                                                    '== j then\n'
                                                                    '          if byteN lt k == 1 then '
                                                                    '.error (.defer c k t) else .ok d[k]\n'
                                                                    '        else .error .fail\n'
                                                                    '      else .error .fail\n'
                                                                    '    else .error (.defer 0 0 .none)\n'
                                                                    '  else .error .fail',
                                                          'Pend': 'structure Pend where\n'
                                                                  '  pos : Nat\n'
                                                                  '  kn : Nat\n'
                                                                  '  kl : Nat\n'
                                                                  '  ke : Nat\n'
                                                                  '  s : Nat\n'
                                                                  '  wc : Nat\n'
                                                                  '  wk : Nat\n'
                                                                  '  wt : WT',
                                                          'R0': 'structure R0 where\n'
                                                                '  n : TB Name\n'
                                                                '  l : TB Level\n'
                                                                '  e : TB Expr\n'
                                                                '  pend : Array Pend\n'
                                                                '  prog : Nat\n'
                                                                '  bad : Bool',
                                                          'round0Go': 'def round0Go (P : @& Prior) (c0 : '
                                                                      'Ctr) (c : Nat) (d : @& Array LineRec) '
                                                                      '(p : Nat)\n'
                                                                      '    (dn : Array Name) (ltn : '
                                                                      'ByteArray) (lsn : Array Nat) (npn fn '
                                                                      ': Nat) (idn : Array Nat)\n'
                                                                      '    (bn : Nat)\n'
                                                                      '    (dl : Array Level) (ltl : '
                                                                      'ByteArray) (lsl : Array Nat) (npl fl '
                                                                      ': Nat) (idl : Array Nat)\n'
                                                                      '    (bl : Nat)\n'
                                                                      '    (de : Array Expr) (lte : '
                                                                      'ByteArray) (lse : Array Nat) (npe fe '
                                                                      ': Nat) (ide : Array Nat)\n'
                                                                      '    (be : Nat)\n'
                                                                      '    (pend : Array Pend) (prog : Nat) '
                                                                      ': R0 :=\n'
                                                                      '  if h : p < d.size then\n'
                                                                      '    match d[p] with\n'
                                                                      '    | .name id x =>\n'
                                                                      '      if dn.size != 0 && id < bn '
                                                                      'then\n'
                                                                      '        ⟨⟨dn, ltn, lsn, npn, fn, idn, '
                                                                      'bn⟩, ⟨dl, ltl, lsl, npl, fl, idl, '
                                                                      'bl⟩,\n'
                                                                      '         ⟨de, lte, lse, npe, fe, ide, '
                                                                      'be⟩, pend, prog, true⟩\n'
                                                                      '      else\n'
                                                                      '        let n := dn.size\n'
                                                                      '        match nameOfF (r0Look P.n '
                                                                      'c0.n c .name dn ltn fn idn bn)\n'
                                                                      '            (r0Look P.l c0.l c .level '
                                                                      'dl ltl fl idl bl) (r0Look P.e c0.e c '
                                                                      '.expr de lte fe ide be)\n'
                                                                      '            x with\n'
                                                                      '        | .ok v => round0Go P c0 c d '
                                                                      '(p + 1) (dn.push v) (ltn.push 0) '
                                                                      '(lsn.push 0) npn (if n == 0 then id '
                                                                      'else fn) (keysPush n fn bn idn id)\n'
                                                                      '            (id + 1) dl ltl lsl npl '
                                                                      'fl idl bl de lte lse npe fe ide be '
                                                                      'pend (prog + 1)\n'
                                                                      '        | .error (.defer wc wk wt) '
                                                                      '=>\n'
                                                                      '          let pe : Pend := ⟨p, n, '
                                                                      'dl.size, de.size, npn, wc, wk, wt⟩\n'
                                                                      '          round0Go P c0 c d (p + 1) '
                                                                      '(dn.push default) (ltn.push 1) '
                                                                      '(lsn.push npn) (npn + 1) (if n == 0 '
                                                                      'then id else fn)\n'
                                                                      '            (keysPush n fn bn idn id) '
                                                                      '(id + 1) dl ltl lsl npl fl idl bl de '
                                                                      'lte lse npe fe ide be (pend.push pe) '
                                                                      'prog\n'
                                                                      '        | .error .fail =>\n'
                                                                      '          ⟨⟨dn, ltn, lsn, npn, fn, '
                                                                      'idn, bn⟩, ⟨dl, ltl, lsl, npl, fl, '
                                                                      'idl, bl⟩,\n'
                                                                      '           ⟨de, lte, lse, npe, fe, '
                                                                      'ide, be⟩, pend, prog, true⟩\n'
                                                                      '    | .level id x =>\n'
                                                                      '      if dl.size != 0 && id < bl '
                                                                      'then\n'
                                                                      '        ⟨⟨dn, ltn, lsn, npn, fn, idn, '
                                                                      'bn⟩, ⟨dl, ltl, lsl, npl, fl, idl, '
                                                                      'bl⟩,\n'
                                                                      '         ⟨de, lte, lse, npe, fe, ide, '
                                                                      'be⟩, pend, prog, true⟩\n'
                                                                      '      else\n'
                                                                      '        let n := dl.size\n'
                                                                      '        match levelOfF (r0Look P.n '
                                                                      'c0.n c .name dn ltn fn idn bn)\n'
                                                                      '            (r0Look P.l c0.l c .level '
                                                                      'dl ltl fl idl bl) (r0Look P.e c0.e c '
                                                                      '.expr de lte fe ide be)\n'
                                                                      '            x with\n'
                                                                      '        | .ok v => round0Go P c0 c d '
                                                                      '(p + 1) dn ltn lsn npn fn idn bn '
                                                                      '(dl.push v) (ltl.push 0)\n'
                                                                      '            (lsl.push 0) npl (if n == '
                                                                      '0 then id else fl) (keysPush n fl bl '
                                                                      'idl id) (id + 1) de lte lse npe fe '
                                                                      'ide be pend (prog + 1)\n'
                                                                      '        | .error (.defer wc wk wt) '
                                                                      '=>\n'
                                                                      '          let pe : Pend := ⟨p, '
                                                                      'dn.size, n, de.size, npl, wc, wk, '
                                                                      'wt⟩\n'
                                                                      '          round0Go P c0 c d (p + 1) '
                                                                      'dn ltn lsn npn fn idn bn (dl.push '
                                                                      'default) (ltl.push 1)\n'
                                                                      '            (lsl.push npl) (npl + 1) '
                                                                      '(if n == 0 then id else fl) (keysPush '
                                                                      'n fl bl idl id) (id + 1) de lte lse '
                                                                      'npe fe ide be (pend.push pe)\n'
                                                                      '            prog\n'
                                                                      '        | .error .fail =>\n'
                                                                      '          ⟨⟨dn, ltn, lsn, npn, fn, '
                                                                      'idn, bn⟩, ⟨dl, ltl, lsl, npl, fl, '
                                                                      'idl, bl⟩,\n'
                                                                      '           ⟨de, lte, lse, npe, fe, '
                                                                      'ide, be⟩, pend, prog, true⟩\n'
                                                                      '    | .expr id x =>\n'
                                                                      '      if de.size != 0 && id < be '
                                                                      'then\n'
                                                                      '        ⟨⟨dn, ltn, lsn, npn, fn, idn, '
                                                                      'bn⟩, ⟨dl, ltl, lsl, npl, fl, idl, '
                                                                      'bl⟩,\n'
                                                                      '         ⟨de, lte, lse, npe, fe, ide, '
                                                                      'be⟩, pend, prog, true⟩\n'
                                                                      '      else\n'
                                                                      '        let n := de.size\n'
                                                                      '        match exprOfF (r0Look P.n '
                                                                      'c0.n c .name dn ltn fn idn bn)\n'
                                                                      '            (r0Look P.l c0.l c .level '
                                                                      'dl ltl fl idl bl) (r0Look P.e c0.e c '
                                                                      '.expr de lte fe ide be)\n'
                                                                      '            x with\n'
                                                                      '        | .ok v => round0Go P c0 c d '
                                                                      '(p + 1) dn ltn lsn npn fn idn bn dl '
                                                                      'ltl lsl npl fl idl bl\n'
                                                                      '            (de.push v) (lte.push 0) '
                                                                      '(lse.push 0) npe (if n == 0 then id '
                                                                      'else fe) (keysPush n fe be ide id) '
                                                                      '(id + 1) pend (prog + 1)\n'
                                                                      '        | .error (.defer wc wk wt) '
                                                                      '=>\n'
                                                                      '          let pe : Pend := ⟨p, '
                                                                      'dn.size, dl.size, n, npe, wc, wk, '
                                                                      'wt⟩\n'
                                                                      '          round0Go P c0 c d (p + 1) '
                                                                      'dn ltn lsn npn fn idn bn dl ltl lsl '
                                                                      'npl fl idl bl\n'
                                                                      '            (de.push default) '
                                                                      '(lte.push 1) (lse.push npe) (npe + 1) '
                                                                      '(if n == 0 then id else fe) (keysPush '
                                                                      'n fe be ide id) (id + 1) (pend.push '
                                                                      'pe)\n'
                                                                      '            prog\n'
                                                                      '        | .error .fail =>\n'
                                                                      '          ⟨⟨dn, ltn, lsn, npn, fn, '
                                                                      'idn, bn⟩, ⟨dl, ltl, lsl, npl, fl, '
                                                                      'idl, bl⟩,\n'
                                                                      '           ⟨de, lte, lse, npe, fe, '
                                                                      'ide, be⟩, pend, prog, true⟩\n'
                                                                      '    | _ => round0Go P c0 c d (p + 1) '
                                                                      'dn ltn lsn npn fn idn bn dl ltl lsl '
                                                                      'npl fl idl bl\n'
                                                                      '        de lte lse npe fe ide be pend '
                                                                      'prog\n'
                                                                      '  else\n'
                                                                      '    ⟨⟨dn, ltn, lsn, npn, fn, idn, '
                                                                      'bn⟩, ⟨dl, ltl, lsl, npl, fl, idl, '
                                                                      'bl⟩,\n'
                                                                      '     ⟨de, lte, lse, npe, fe, ide, '
                                                                      'be⟩, pend, prog, false⟩\n'
                                                                      'termination_by d.size - p',
                                                          'round0': 'def round0 (P : @& Prior) (c0 : Ctr) (c '
                                                                    ': Nat) (recs : @& Array LineRec) : R0 '
                                                                    ':=\n'
                                                                    '  round0Go P c0 c recs 0 #[].markLinear '
                                                                    'ByteArray.empty.markLinear '
                                                                    '#[].markLinear 0 0 #[] 0\n'
                                                                    '    #[].markLinear '
                                                                    'ByteArray.empty.markLinear '
                                                                    '#[].markLinear 0 0 #[] 0\n'
                                                                    '    #[].markLinear '
                                                                    'ByteArray.empty.markLinear '
                                                                    '#[].markLinear 0 0 #[] 0 #[].markLinear '
                                                                    '0',
                                                          'zeroBytes': 'def zeroBytes (n : Nat) : ByteArray '
                                                                       ':= ⟨Array.replicate n 0⟩',
                                                          'TB.tab': 'def TB.tab [Inhabited α] (t : TB α) : '
                                                                    'CTab α :=\n'
                                                                    '  ⟨t.d, t.late, t.ls, Array.replicate '
                                                                    't.np default, zeroBytes t.np⟩'}}
ROCQ_CONTROLS = {'ExportRoundBuilders': ['Definition Result(A:Type):=(E+A)%type.\n',
                         'Definition bind {A B} (r : Result A) (f : A -> Result B) : Result B :=\n'
                         '  match r with inl e => inl e | inr a => f a end.\n',
                         'Fixpoint mapM {A B} (f : A -> Result B) (xs : list A) : Result (list B) :=\n'
                         '  match xs with [] => inr [] | x :: xs => y <- f x ;; ys <- mapM f xs ;; inr '
                         '(y::ys) end.\n',
                         'Record Lk:=mkLk{name:nat->Result Name;level:nat->Result Level;expr:nat->Result '
                         'Expr}.\n',
                         'Definition nameOf (L : Lk) r : Result Name :=\n'
                         '  match r with NRStr pre s => n <- name L pre ;; inr (NStr n s)\n'
                         '    | NRNum pre n => p <- name L pre ;; inr (NNum p n) end.\n',
                         'Definition levelOf (L : Lk) r : Result Level :=\n'
                         "  match r with LRSucc u => u' <- level L u ;; inr (LSucc u')\n"
                         "  | LRMax a b => a' <- level L a ;; b' <- level L b ;; inr (LMax a' b')\n"
                         "  | LRIMax a b => a' <- level L a ;; b' <- level L b ;; inr (LIMax a' b')\n"
                         "  | LRParam n => n' <- name L n ;; inr (LParam n') end.\n",
                         'Definition exprOf (bad:E) (L : Lk) r : Result Expr :=\n'
                         '  match r with\n'
                         '  | ERBvar k => inr (EBVar k)\n'
                         "  | ERSort u => u' <- level L u ;; inr (ESort u')\n"
                         "  | ERConst n us => n' <- name L n ;; us' <- mapM (level L) us ;; inr (EConst n' "
                         "us')\n"
                         "  | ERApp f a => f' <- expr L f ;; a' <- expr L a ;; inr (EApp f' a')\n"
                         "  | ERLam t b => t' <- expr L t ;; b' <- expr L b ;; inr (ELam t' b')\n"
                         "  | ERForall t b => t' <- expr L t ;; b' <- expr L b ;; inr (EForall t' b')\n"
                         "  | ERLet t v b => t' <- expr L t ;; v' <- expr L v ;; b' <- expr L b ;; inr (ELet "
                         "t' v' b')\n"
                         "  | ERProj n i s => n' <- name L n ;; s' <- expr L s ;; inr (EProj n' i s')\n"
                         '  | ERNatVal n => inr (ELit (LitNat n))\n'
                         '  | ERStrVal s => match Scan.decodeUTF8 s with Some cs => inr (ELit (LitStr cs))\n'
                         '      | None => inl bad end\n'
                         '  end.\n',
                         'Definition fromExport(L:ExportC.Lk):=mkLk ExportC.Failure(ExportC.name '
                         'L)(ExportC.level L)(ExportC.expr L).\n'],
 'ExportRoundBuilderRefinement': ['Definition Refines E F A(r:(E+A)%type)(s:(F+A)%type):=forall v,r=inr '
                                  'v->s=inr v.\n'],
 'ExportRoundsKeysPush': ['Definition keysPush n first bound ids id:=if n=?0 then ids else match ids with\n'
                          ' |[]=>if id=?bound then ids else map(fun k=>first+k)(seq 0 n)++[id]\n'
                          ' |_=>ids++[id]end.\n',
                          'Definition pushed keys bound id:=mkKeys(if count keys=?0 then id else first '
                          'keys)(S(count keys))\n'
                          ' (keysPush(count keys)(first keys)bound(ids keys)id).\n',
                          'Definition LastCounter(values:list nat)bound:=values=[]\\/bound=S(nth(length '
                          'values-1)values 0).\n'],
 'ExportRoundsZeroLookup': ['Inductive WT:=NoTable|NameTable|LevelTable|ExprTable.\n',
                            'Inductive Miss:=Defer(c k:nat)(table:WT)|Fail.\n',
                            'Definition unknown:=Defer 0 0 NoTable.\n',
                            'Definition empty{A}(xs:list A):=match xs with []=>true|_=>false end.\n',
                            'Definition r0Look A(default:A)(pg:ExportRoundsPages.Pages A)c0 c table(d:list '
                            'A)late first ids bound j:(Miss+A)%type:=\n'
                            ' if j<?c0 then match ExportRoundsPages.get A pg j with Some v=>inr v|None=>inl '
                            'Fail end\n'
                            ' else if length d=?0 then inl unknown\n'
                            ' else if j<?bound then if first<=?j then\n'
                            '  let k:=if empty ids then j-first else ExportRoundsKeys.keysFind ids j '
                            '0(length ids)in\n'
                            '  if k<?length d then if empty ids||(nth k ids 0=?j)then\n'
                            '   if ExportRoundsChunkTable.byteN late k=?1 then inl(Defer c k table)else '
                            'inr(nth k d default)\n'
                            '   else inl Fail else inl Fail\n'
                            ' else inl unknown else inl Fail.\n'],
 'ExportRoundsBuilder': ['Record TB(A:Type):=mkTB{data:list A;late:list nat;slots:list '
                         'nat;pending:nat;first:nat;ids:list nat;bound:nat}.\n',
                         'Definition keys A(t:TB A):=ExportRoundsKeys.mkKeys(first t)(length(data t))(ids '
                         't).\n',
                         'Definition blank A:=mkTB A[][][]0 0[]0.\n',
                         'Definition tab A(default:A)(t:TB A):=ExportRoundsChunkTable.mkCTab A(data t)(late '
                         't)(slots t)\n'
                         ' (repeat default(pending t))(repeat 0(pending t)).\n',
                         'Definition push A(t:TB A)id value(waiting:bool):=mkTB A(data t++[value])\n'
                         ' (late t++[if waiting then 1 else 0])(slots t++[if waiting then pending t else '
                         '0])\n'
                         ' (if waiting then S(pending t)else pending t)\n'
                         ' (if length(data t)=?0 then id else first t)\n'
                         ' (ExportRoundsKeysPush.keysPush(length(data t))(first t)(bound t)(ids t)id)(S '
                         'id).\n',
                         'Definition Fits A(t:TB A)id:=length(data t)=0\\/bound t<=id.\n',
                         'Record Inv A(t:TB A)values:Prop:=mkInv{\n'
                         ' key_rep:ExportRoundsKeysRep.Rep(keys A t)values;\n'
                         ' increasing:ExportRoundsKeysFind.Strict values;\n'
                         ' last_counter:ExportRoundsKeysPush.LastCounter values(bound t);\n'
                         ' late_length:length(late t)=length(data t);\n'
                         ' slots_length:length(slots t)=length(data t);\n'
                         ' late_slot:forall k,k<length(data t)->ExportRoundsChunkTable.byteN(late t)k=1->nth '
                         'k(slots t)0<pending t}.\n'],
 'ExportRoundsBuilderShape': ['Definition Head A(t:TB A)values:=forall i,nth_error values 0=Some i->first '
                              't=i.\n',
                              "Definition Unique A(t:TB A):=forall k k',k<length(data t)->k'<length(data "
                              't)->\n'
                              ' ExportRoundsChunkTable.byteN(late t)k=1->ExportRoundsChunkTable.byteN(late '
                              "t)k'=1->\n"
                              " nth k(slots t)0=nth k'(slots t)0->k=k'.\n"],
 'ExportRoundsZero': ['Record Defaults:=mkDefaults{defaultName:Name;defaultLevel:Level;defaultExpr:Expr}.\n',
                      'Record '
                      'Pend:=mkPend{pos:nat;kn:nat;kl:nat;ke:nat;slot:nat;waitChunk:nat;waitKey:nat;waitTable:WT}.\n',
                      'Record R0:=mkR0{names:TB Name;levels:TB Level;expressions:TB Expr;pend:list '
                      'Pend;progress:nat;bad:bool}.\n',
                      'Definition finish s b:=mkR0(names s)(levels s)(expressions s)(pend s)(progress s)b.\n',
                      'Definition pendingLine p s lateSlot c k t:=mkPend p(length(data(names '
                      's)))(length(data(levels s)))\n'
                      ' (length(data(expressions s)))lateSlot c k t.\n',
                      'Definition initial:=mkR0(blank Name)(blank Level)(blank Expr)[]0 false.\n',
                      'Definition look A default pg c0 c table(t:TB A)j:=\n'
                      ' r0Look A default pg c0 c table(data t)(late t)(first t)(ids t)(bound t)j.\n',
                      'Definition lk defaults P c0 c s:=ExportRoundBuilders.mkLk Miss\n'
                      ' (look Name(defaultName defaults)(ExportRoundsPages.names '
                      'P)(ExportRoundsCounters.names c0)c NameTable(names s))\n'
                      ' (look Level(defaultLevel defaults)(ExportRoundsPages.levels '
                      'P)(ExportRoundsCounters.levels c0)c LevelTable(levels s))\n'
                      ' (look Expr(defaultExpr defaults)(ExportRoundsPages.expressions '
                      'P)(ExportRoundsCounters.expressions c0)c ExprTable(expressions s)).\n',
                      'Definition outOfOrder A(t:TB A)id:=negb(length(data t)=?0)&&(id<?bound t).\n',
                      'Definition step defaults P c0 c p record s:=\n'
                      ' let L:=lk defaults P c0 c s in match record with\n'
                      ' |LRName id x=>if outOfOrder Name(names s)id then finish s true else\n'
                      '   match ExportRoundBuilders.nameOf Miss L x with\n'
                      '   |inr v=>mkR0(push Name(names s)id v false)(levels s)(expressions s)(pend '
                      's)(S(progress s))false\n'
                      '   |inl(Defer wc wk wt)=>mkR0(push Name(names s)id(defaultName defaults)true)(levels '
                      's)(expressions s)\n'
                      '     (pend s++[pendingLine p s(pending(names s))wc wk wt])(progress s)false\n'
                      '   |inl Fail=>finish s true end\n'
                      ' |LRLevel id x=>if outOfOrder Level(levels s)id then finish s true else\n'
                      '   match ExportRoundBuilders.levelOf Miss L x with\n'
                      '   |inr v=>mkR0(names s)(push Level(levels s)id v false)(expressions s)(pend '
                      's)(S(progress s))false\n'
                      '   |inl(Defer wc wk wt)=>mkR0(names s)(push Level(levels s)id(defaultLevel '
                      'defaults)true)(expressions s)\n'
                      '     (pend s++[pendingLine p s(pending(levels s))wc wk wt])(progress s)false\n'
                      '   |inl Fail=>finish s true end\n'
                      ' |LRExpr id x=>if outOfOrder Expr(expressions s)id then finish s true else\n'
                      '   match ExportRoundBuilders.exprOf Miss Fail L x with\n'
                      '   |inr v=>mkR0(names s)(levels s)(push Expr(expressions s)id v false)(pend '
                      's)(S(progress s))false\n'
                      '   |inl(Defer wc wk wt)=>mkR0(names s)(levels s)(push Expr(expressions '
                      's)id(defaultExpr defaults)true)\n'
                      '     (pend s++[pendingLine p s(pending(expressions s))wc wk wt])(progress s)false\n'
                      '   |inl Fail=>finish s true end\n'
                      ' |_=>finish s false end.\n',
                      'Fixpoint runList defaults P c0 c p records s:=match records with\n'
                      ' |[]=>finish s false\n'
                      ' |r::rs=>let next:=step defaults P c0 c p r s in\n'
                      '   if bad next then next else runList defaults P c0 c(S p)rs next end.\n',
                      'Definition go defaults P c0 c records p s:=runList defaults P c0 c p(skipn p '
                      'records)s.\n',
                      'Definition round0 defaults P c0 c records:=go defaults P c0 c records 0 initial.\n'],
 'ExportRoundsRecordKeys': ['Definition idAt table record:=match table,record with\n'
                            ' |NameTable,LRName id _|LevelTable,LRLevel id _|ExprTable,LRExpr id _=>Some '
                            'id|_,_=>None end.\n',
                            'Fixpoint idsT table records:=match records with\n'
                            ' |[]=>[]|r::rs=>match idAt table r with Some id=>id::idsT table rs|None=>idsT '
                            'table rs end end.\n'],
 'ExportRoundsZeroInvariant': ['Definition TablesInv s records:=Inv Name(names s)(idsT NameTable '
                               'records)/\\\n'
                               ' Inv Level(levels s)(idsT LevelTable records)/\\Inv Expr(expressions s)(idsT '
                               'ExprTable records).\n'],
 'ExportRoundsZeroShape': ['Definition Strong A t values:=Inv A t values/\\ExportRoundsBuilderShape.Head A t '
                           'values/\\ExportRoundsBuilderShape.Unique A t.\n',
                           'Definition TablesInv s records:=Strong Name(names s)(idsT NameTable records)/\\\n'
                           ' Strong Level(levels s)(idsT LevelTable records)/\\Strong Expr(expressions '
                           's)(idsT ExprTable records).\n']}
SCOPE = ('Actual first-round table builders, r0Look and round0Go are transcribed with exact anomaly/defer/success '
 'branches. A checked source equation recovers indexed recursion from the list-tail implementation. '
 'Successful error-polymorphic builders refine the serial builders. Every non-anomalous round0 run derives '
 'its exact record keys, strict order, final counters, first keys, array lengths, bounded late slots and '
 'injective late-slot numbering. Fillers are explicit Inhabited parameters. String-byte decoding is an '
 'explicit representation extension; its error branch is irrelevant on valid source strings. These are '
 'reviewed pure-source transcriptions, not a cross-language compiler proof. Entry-value Good semantics, '
 'pending-record provenance, later rounds, accepted-window geometry, owner protocol and native execution '
 'remain separate.')
def main():
    for p,h in PINS.items():
        assert sha(ROOT.parent/p)==h,p
        for body in SOURCE_CONTROLS[p].values():contains((ROOT.parent/p).read_text(),body)
    for m,bodies in ROCQ_CONTROLS.items():
        for body in bodies:contains((ROOT/'rocq'/f'{m}.v').read_text(),body)
    print(json.dumps({'status':'passed','source_files':PINS,'complete_source_controls':SOURCE_CONTROLS,
      'rocq_sources':{f'rocq/{m}.v':sha(ROOT/'rocq'/f'{m}.v')for m in MODULES},
      'endpoints':['ExportRoundBuilderRefinement.serial_expr','ExportRoundsZeroLookup.ok','ExportRoundsKeysPush.rep',
        'ExportRoundsBuilder.push_inv','ExportRoundsBuilderShape.push_unique','ExportRoundsZero.source',
        'ExportRoundsZeroInvariant.round0_inv','ExportRoundsZeroShape.round0_inv'],'scope':SCOPE},indent=2))
if __name__=='__main__':main()
