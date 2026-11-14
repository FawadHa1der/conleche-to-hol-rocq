#!/usr/bin/env python3
"""Identity gate for reviewed completed-window serial publication contracts."""
import hashlib,json
from pathlib import Path
from check_string_iteration_boundary import contains
ROOT=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
PINS = {'upstream-con-leche/ConLeche/Driver/OwnerParse.lean': 'a903ea38a2af7c705432733f3e7b959fd7445fb7802a89a51af0803c6e75c656'}
MODULES = ['ExportOwnerReply',
 'ExportOwnerEquality',
 'ExportOwnerGather',
 'ExportOwnerState',
 'ExportOwnerStart',
 'ExportOwnerFinish',
 'ExportOwnerRound',
 'ExportOwnerCollected']
SOURCE_CONTROLS = {'upstream-con-leche/ConLeche/Driver/OwnerParse.lean': {'sameB': '@[inline] def sameB {α : Type} [BEq α] '
                                                                 '[LawfulBEq α] (a b : α) : Bool :=\n'
                                                                 '  withPtrEq a b (fun _ => a == b) (fun h '
                                                                 '=> by simp [h])',
                                                        'ORes': 'structure ORes (β : Type) (Q : Nat → '
                                                                'ByteArray → β → Prop) where\n'
                                                                '  c : Nat\n'
                                                                '  b : ByteArray\n'
                                                                '  ok : Bool\n'
                                                                '  v : β\n'
                                                                '  h : ok = true → Q c b v',
                                                        'ORes.none': 'def ORes.none [Inhabited β] {Q : Nat → '
                                                                     'ByteArray → β → Prop} (c : Nat) : ORes '
                                                                     'β Q :=\n'
                                                                     '  ⟨c, .empty, false, default, by simp⟩',
                                                        'R0Q': 'def R0Q (P : Prior) (c0 : Ctr) (c : Nat) (b '
                                                               ': ByteArray) (x : R0 × Nat × Nat) : Prop :=\n'
                                                               '  x.1 = { round0 P c0 c (recsOf b) with pend '
                                                               ':= #[] } ∧ x.2.2 = (recsOf b).size',
                                                        'RRQ': 'def RRQ (P : Prior) (W : Win) (c : Nat) (b : '
                                                               'ByteArray) (x : RR × Nat) : Prop :=\n'
                                                               '  RRok P W c b x.1',
                                                        'Mine': 'structure Mine where\n'
                                                                '  b : ByteArray\n'
                                                                '  sc : ScannedChunk\n'
                                                                '  h : sc = scanChunk b',
                                                        'Keep': 'structure Keep where\n'
                                                                '  n : Array Name\n'
                                                                '  l : Array Level\n'
                                                                '  e : Array Expr',
                                                        'Keep.none': 'def Keep.none : Keep := ⟨#[], #[], '
                                                                     '#[]⟩',
                                                        'Hold': 'structure Hold where\n'
                                                                '  tn : TB Name\n'
                                                                '  tl : TB Level\n'
                                                                '  te : TB Expr\n'
                                                                '  out : Keep',
                                                        'Hold.none': 'def Hold.none : Hold := ⟨⟨#[], .empty, '
                                                                     '#[], 0, 0, #[], 0⟩, ⟨#[], .empty, #[], '
                                                                     '0, 0, #[], 0⟩,\n'
                                                                     '  ⟨#[], .empty, #[], 0, 0, #[], 0⟩, '
                                                                     '.none⟩',
                                                        'Cur': 'structure Cur where\n'
                                                               '  b : ByteArray\n'
                                                               '  sc : ScannedChunk\n'
                                                               '  hsc : sc = scanChunk b\n'
                                                               '  P : Prior\n'
                                                               '  c0 : Ctr\n'
                                                               '  c : Nat\n'
                                                               '  pend : Array Pend\n'
                                                               '  hp : PendOK P c0 c sc.recs pend\n'
                                                               '  /-- the late entries the last round copied '
                                                               'from -/\n'
                                                               '  inp : Keep := .none\n'
                                                               "  /-- this window's tables, held (`Hold`) "
                                                               '-/\n'
                                                               '  hold : Hold := .none\n'
                                                               "  /-- the window before's tables, held until "
                                                               'the first message after\n'
                                                               "  this window's round 0 -/\n"
                                                               '  prevHold : Hold := .none',
                                                        'Cur.is': '@[inline] def Cur.is (x : Cur) (P : '
                                                                  'Prior) (c0 : Ctr) : Bool :=\n'
                                                                  '  x.c0.beq c0 && sameB x.P P',
                                                        'ownerLoop': 'partial def ownerLoop (bx : Box) '
                                                                     '(noMark : Bool) (cur : Option Cur) '
                                                                     '(nxt : Option Mine)\n'
                                                                     '    (fin : Hold) : IO Unit := do\n'
                                                                     '  match ← bx.recv with\n'
                                                                     '  | .stop => return\n'
                                                                     '  | .chunk b =>\n'
                                                                     '    ownerLoop bx noMark cur (some ⟨b, '
                                                                     'scanChunkCap (b.size / 32) b, '
                                                                     'scanChunkCap_eq _ _⟩) fin\n'
                                                                     '  | .start P c0 c out =>\n'
                                                                     '    match nxt with\n'
                                                                     '    | some ⟨b, sc, hx⟩ =>\n'
                                                                     '      let o := round0 P c0 c sc.recs\n'
                                                                     '      markSlots noMark o.n.d o.n.late; '
                                                                     'markSlots noMark o.l.d o.l.late\n'
                                                                     '      markSlots noMark o.e.d o.e.late\n'
                                                                     '      out.resolve ⟨c, b, true, ({ o '
                                                                     'with pend := #[] }, o.pend.size, '
                                                                     'sc.recs.size),\n'
                                                                     '        by intro _; subst hx; exact '
                                                                     '⟨rfl, rfl⟩⟩\n'
                                                                     "      -- the next window's chunk is "
                                                                     'now the current one\n'
                                                                     '      ownerLoop bx noMark (some ⟨b, '
                                                                     'sc, hx, P, c0, c, o.pend, '
                                                                     'pendOK_round0 _ _ _ _,\n'
                                                                     '        .none, ⟨o.n, o.l, o.e, .none⟩, '
                                                                     'fin⟩) none .none\n'
                                                                     '    | none =>\n'
                                                                     '      -- no chunk: the window falls '
                                                                     'back\n'
                                                                     '      out.resolve (.none c)\n'
                                                                     '      ownerLoop bx noMark none none '
                                                                     'fin\n'
                                                                     '  | .round P W out =>\n'
                                                                     '    match cur with\n'
                                                                     '    | some x =>\n'
                                                                     '      if hi : x.is P W.c0 then\n'
                                                                     '        let o := roundR P W x.c '
                                                                     'x.sc.recs x.pend\n'
                                                                     '        markEach noMark o.fn; markEach '
                                                                     'noMark o.fl; markEach noMark o.fe\n'
                                                                     '        out.resolve ⟨x.c, x.b, '
                                                                     '!o.bad,\n'
                                                                     '          ({ o with pend := #[], fn := '
                                                                     '#[], fl := #[], fe := #[] }, '
                                                                     'o.pend.size), by\n'
                                                                     '            intro hb\n'
                                                                     '            obtain ⟨h1, h2⟩ := '
                                                                     'Cur.is_eq hi\n'
                                                                     '            have hr : recsOf x.b = '
                                                                     'x.sc.recs := by rw [recsOf, ← x.hsc]\n'
                                                                     '            refine ⟨x.pend, ?_, ?_, '
                                                                     '?_⟩\n'
                                                                     '            · rw [hr, ← h1, ← h2]; '
                                                                     'exact x.hp\n'
                                                                     '            · rw [hr]; rfl\n'
                                                                     '            · rw [hr]; simpa using '
                                                                     'hb⟩\n'
                                                                     '        let inp : Keep := '
                                                                     '⟨(W.n.tabs.getD x.c .blank).lv, '
                                                                     '(W.l.tabs.getD x.c .blank).lv,\n'
                                                                     '          (W.e.tabs.getD x.c '
                                                                     '.blank).lv⟩\n'
                                                                     '        let hold : Hold := { x.hold '
                                                                     'with out := ⟨o.vn, o.vl, o.ve⟩ }\n'
                                                                     "        let x' : Cur := { x with\n"
                                                                     '          pend := o.pend\n'
                                                                     '          hp := x.hp.afterRound P W\n'
                                                                     '          inp := inp\n'
                                                                     '          hold := hold\n'
                                                                     '          prevHold := .none }\n'
                                                                     "        ownerLoop bx noMark (some x') "
                                                                     'nxt fin\n'
                                                                     '      else\n'
                                                                     '        out.resolve (.none x.c)\n'
                                                                     '        ownerLoop bx noMark cur nxt '
                                                                     'fin\n'
                                                                     '    | none =>\n'
                                                                     '      out.resolve (.none 0)\n'
                                                                     '      ownerLoop bx noMark cur nxt fin\n'
                                                                     '  | .finish P W m c out =>\n'
                                                                     '    let pn := finSlice P.n W.n m c\n'
                                                                     '    let pl := finSlice P.l W.l m c\n'
                                                                     '    let pe := finSlice P.e W.e m c\n'
                                                                     '    match cur with\n'
                                                                     '    | some x =>\n'
                                                                     '      if x.is P W.c0 && x.c == c then\n'
                                                                     '        let ds := chunkDecls P W c '
                                                                     'x.sc.recs\n'
                                                                     '        if let some d := ds then '
                                                                     'markEach noMark d\n'
                                                                     '        out.resolve ⟨c, x.b, scanEnds '
                                                                     'x.b x.sc && W.fullAt c && ds.isSome,\n'
                                                                     '          ⟨pn, pl, pe, ds.getD #[]⟩, '
                                                                     'by\n'
                                                                     '            intro h\n'
                                                                     '            simp only '
                                                                     '[Bool.and_eq_true] at h\n'
                                                                     '            obtain ⟨⟨he, hf⟩, hd⟩ := '
                                                                     'h\n'
                                                                     '            have hr : recsOf x.b = '
                                                                     'x.sc.recs := by rw [recsOf, ← x.hsc]\n'
                                                                     '            refine ⟨rfl, rfl, rfl, by '
                                                                     'rw [← x.hsc]; exact he, hf, ?_⟩\n'
                                                                     '            rw [hr]\n'
                                                                     '            show ds = some (ds.getD '
                                                                     '#[])\n'
                                                                     '            obtain ⟨d, hd⟩ := '
                                                                     'Option.isSome_iff_exists.mp hd\n'
                                                                     '            rw [hd]; rfl⟩\n'
                                                                     '      else out.resolve (.none c)\n'
                                                                     '    | none => out.resolve (.none c)\n'
                                                                     "    -- this window's tables, held into "
                                                                     'the next window\n'
                                                                     '    ownerLoop bx noMark none nxt '
                                                                     '(match cur with | some x => x.hold | '
                                                                     'none => .none)',
                                                        'gather': 'def gather {β : Type} {Q : Nat → '
                                                                  'ByteArray → β → Prop} (bs : Array '
                                                                  'ByteArray)\n'
                                                                  '    (rs : Array (Option (ORes β Q))) '
                                                                  '(dflt : (i : Nat) → Option {v : β // ∀ b, '
                                                                  'Q i b v})\n'
                                                                  '    (acc : Array β) (hacc : ∀ i (h : i < '
                                                                  'acc.size) (hb : i < bs.size), Q i bs[i] '
                                                                  'acc[i]) :\n'
                                                                  '    Option {vs : Array β // vs.size = '
                                                                  'bs.size ∧\n'
                                                                  '      ∀ i (h : i < vs.size) (hb : i < '
                                                                  'bs.size), Q i bs[i] vs[i]} :=\n'
                                                                  '  if hc : acc.size < rs.size then\n'
                                                                  '    match rs[acc.size] with\n'
                                                                  '    | none =>\n'
                                                                  '      match dflt acc.size with\n'
                                                                  '      | some ⟨v, hv⟩ => gather bs rs dflt '
                                                                  '(acc.push v) (gather_push hacc fun _ => '
                                                                  'hv _)\n'
                                                                  '      | none => none\n'
                                                                  '    | some x =>\n'
                                                                  '      if hx : x.ok && x.c == acc.size &&\n'
                                                                  '          (match bs[acc.size]? with | '
                                                                  'some b => sameB x.b b | none => false) '
                                                                  'then\n'
                                                                  '        gather bs rs dflt (acc.push x.v) '
                                                                  '(gather_push hacc fun hb => by\n'
                                                                  '          simp only [Bool.and_eq_true, '
                                                                  'beq_iff_eq, Array.getElem?_eq_getElem hb, '
                                                                  'sameB_iff] at hx\n'
                                                                  '          obtain ⟨⟨hok, hcc⟩, hbb⟩ := hx\n'
                                                                  '          have := x.h hok\n'
                                                                  '          rw [hcc, hbb] at this; exact '
                                                                  'this)\n'
                                                                  '      else none\n'
                                                                  '  else if h : acc.size = bs.size then '
                                                                  'some ⟨acc, h, hacc⟩ else none\n'
                                                                  'termination_by rs.size - acc.size',
                                                        'idleRR': 'def idleRR (W : Win) (c : Nat) : RR :=\n'
                                                                  '  ⟨(W.n.tabs.getD c .blank).lv, '
                                                                  '(W.n.tabs.getD c .blank).ldone,\n'
                                                                  '   (W.l.tabs.getD c .blank).lv, '
                                                                  '(W.l.tabs.getD c .blank).ldone,\n'
                                                                  '   (W.e.tabs.getD c .blank).lv, '
                                                                  '(W.e.tabs.getD c .blank).ldone, #[], #[], '
                                                                  '#[], #[], 0, false⟩'}}
ROCQ_CONTROLS = {'ExportOwnerReply': ['Fixpoint sameBytes(a b:list nat):bool:=match a,b with\n'
                      ' |[],[]=>true|x::xs,y::ys=>(x=?y)&&sameBytes xs ys|_,_=>false end.\n',
                      'Record ORes A(Q:nat->list nat->A->Prop):=mkORes{\n'
                      ' chunk:nat;bytes:list nat;ok:bool;value:A;sound:ok=true->Q chunk bytes value}.\n',
                      'Definition accept A Q(bs:list(list nat))i(x:ORes A Q):=\n'
                      ' ok x&&(chunk x=?i)&&(match nth_error bs i with Some b=>sameBytes(bytes '
                      'x)b|None=>false end).\n',
                      'Definition choose A Q bs i(dflt:forall i,option{v:A|forall b,Q i b '
                      'v})(reply:option(ORes A Q)):option A:=\n'
                      ' match reply with\n'
                      ' |None=>match dflt i with Some v=>Some(proj1_sig v)|None=>None end\n'
                      ' |Some x=>if accept A Q bs i x then Some(value x)else None end.\n'],
 'ExportOwnerEquality': ['Fixpoint array A(eq:A->A->bool)(xs ys:list A):bool:=match xs,ys with\n'
                         ' |[],[]=>true|x::xs,y::ys=>eq x y&&array A eq xs ys|_,_=>false end.\n',
                         'Definition run a b:=(ExportRoundsRuns.first a=?ExportRoundsRuns.first b)&&\n'
                         ' (ExportRoundsRuns.ending a=?ExportRoundsRuns.ending '
                         'b)&&(ExportRoundsRuns.rankStart a=?ExportRoundsRuns.rankStart b).\n',
                         'Definition pages A eq(a b:ExportRoundsPages.Pages A):=\n'
                         ' array _ (array A eq)(ExportRoundsPages.pages a)(ExportRoundsPages.pages b)&&\n'
                         ' array _ run(ExportRoundsPages.runs a)(ExportRoundsPages.runs '
                         'b)&&(ExportRoundsPages.count a=?ExportRoundsPages.count b).\n',
                         'Definition expr a b:=if expr_eq_dec a b then true else false.\n',
                         'Definition prior a b:=pages Name Name_eqb(ExportRoundsPages.names '
                         'a)(ExportRoundsPages.names b)&&\n'
                         ' pages Level Level_eqb(ExportRoundsPages.levels a)(ExportRoundsPages.levels b)&&\n'
                         ' pages Expr expr(ExportRoundsPages.expressions a)(ExportRoundsPages.expressions '
                         'b).\n',
                         "Definition current P c0 P' c0':=ExportRoundsCounters.beq c0 c0'&&prior P P'.\n"],
 'ExportOwnerGather': ['Definition Prefix A(Q:nat->list nat->A->Prop)bs(acc:list A):=\n'
                       ' forall i b v,nth_error bs i=Some b->nth_error acc i=Some v->Q i b v.\n',
                       'Fixpoint run A Q bs(dflt:forall i,option{v:A|forall b,Q i b v})rs acc:=match rs '
                       'with\n'
                       ' |[]=>if length acc=?length bs then Some acc else None\n'
                       ' |reply::rest=>match choose A Q bs(length acc)dflt reply with\n'
                       '   |Some v=>run A Q bs dflt rest(acc++[v])|None=>None end end.\n',
                       'Definition go A Q bs replies dflt acc:=run A Q bs dflt(skipn(length '
                       'acc)replies)acc.\n'],
 'ExportOwnerState': ['Record Mine width:=mkMine{mineBytes:list '
                      'nat;mineScan:ExportStreamScan.Chunk;mineScanOK:mineScan=ExportStreamScan.scanChunk '
                      'width mineBytes}.\n',
                      'Definition scanned width b:=mkMine width b(ExportStreamScan.scanChunk width '
                      'b)eq_refl.\n',
                      'Record Keep:=mkKeep{keepNames:list Name;keepLevels:list Level;keepExprs:list Expr}.\n',
                      'Definition noKeep:=mkKeep[][][].\n',
                      'Record Hold:=mkHold{heldNames:ExportRoundsBuilder.TB '
                      'Name;heldLevels:ExportRoundsBuilder.TB Level;heldExprs:ExportRoundsBuilder.TB '
                      'Expr;heldOutput:Keep}.\n',
                      'Definition noHold:=mkHold(ExportRoundsBuilder.blank Name)(ExportRoundsBuilder.blank '
                      'Level)(ExportRoundsBuilder.blank Expr)noKeep.\n',
                      'Record Cur defaults width:=mkCur{\n'
                      ' curBytes:list '
                      'nat;curScan:ExportStreamScan.Chunk;curScanOK:curScan=ExportStreamScan.scanChunk width '
                      'curBytes;\n'
                      ' '
                      'curPrior:ExportRoundsPages.Prior;curStart:ExportRoundsCounters.Ctr;curChunk:nat;curPending:list '
                      'ExportRoundsZero.Pend;\n'
                      ' curPendingOK:ExportRoundsWindowRound.PendOK defaults curPrior curStart '
                      'curChunk(ExportStreamScan.records curScan)curPending;\n'
                      ' input:Keep;held:Hold;previous:Hold}.\n',
                      'Definition isCurrent defaults width(x:Cur defaults width)P '
                      'c0:=ExportOwnerEquality.current(curPrior x)(curStart x)P c0.\n',
                      'Definition start defaults width(P:ExportRoundsPages.Prior)c0 c(m:Mine width)fin:Cur '
                      'defaults width:=\n'
                      ' let o:=ExportRoundsZero.round0 defaults P c0 c(ExportStreamScan.records(mineScan '
                      'm))in\n'
                      ' mkCur defaults width(mineBytes m)(mineScan m)(mineScanOK width m)P c0 '
                      'c(ExportRoundsZero.pend o)\n'
                      ' (zero_pending defaults P c0 c(ExportStreamScan.records(mineScan m)))noKeep\n'
                      ' (mkHold(ExportRoundsZero.names o)(ExportRoundsZero.levels '
                      'o)(ExportRoundsZero.expressions o)noKeep)fin.\n'],
 'ExportOwnerStart': ['Definition absent A Q(filler:A)(c:nat):ORes A Q.\n',
                      'Definition Payload:Type:=(ExportRoundsZero.R0*(nat*nat))%type.\n',
                      'Definition R0Q defaults width P c0 c b(x:Payload):=\n'
                      ' fst x=ExportRoundsWindowInvariant.discard(ExportRoundsZero.round0 defaults P c0 '
                      'c(ExportRoundsChunkOffsets.recsOf width b))/\\\n'
                      ' snd(snd x)=length(ExportRoundsChunkOffsets.recsOf width b).\n',
                      'Definition defaultPayload:Payload:=(ExportRoundsZero.finish ExportRoundsZero.initial '
                      'true,(0,0)).\n',
                      'Definition reply defaults width P c0(c:nat)(m:Mine width):ORes Payload(R0Q defaults '
                      'width P c0).\n',
                      'Definition fromNext defaults width P c0 c(m:option(Mine width)):=match m with\n'
                      ' |Some x=>reply defaults width P c0 c x|None=>absent Payload(R0Q defaults width P '
                      'c0)defaultPayload c end.\n'],
 'ExportOwnerFinish': ['Definition defaultPart:=mkFinPart[][][][].\n',
                       'Definition isSome A(x:option A):=match x with Some _=>true|None=>false end.\n',
                       'Definition getDecls(x:option(list Declaration)):=match x with Some '
                       'ds=>ds|None=>[]end.\n',
                       'Definition buildPart defaults P W owners c decls:=mkFinPart\n'
                       ' (ExportRoundsPageSlices.finSlice Name(ExportRoundsZero.defaultName '
                       'defaults)(ExportRoundsPages.names P)(ExportRoundsWindow.names W)owners c)\n'
                       ' (ExportRoundsPageSlices.finSlice Level(ExportRoundsZero.defaultLevel '
                       'defaults)(ExportRoundsPages.levels P)(ExportRoundsWindow.levels W)owners c)\n'
                       ' (ExportRoundsPageSlices.finSlice Expr(ExportRoundsZero.defaultExpr '
                       'defaults)(ExportRoundsPages.expressions P)(ExportRoundsWindow.expressions W)owners '
                       'c)decls.\n',
                       'Definition computed defaults width P W owners(c:nat)(x:Cur defaults width):ORes '
                       'FinPart(FinOK defaults width P W owners).\n',
                       'Definition reply defaults width P W owners c(cur:option(Cur defaults width)):=match '
                       'cur with\n'
                       ' |None=>ExportOwnerStart.absent FinPart(FinOK defaults width P W owners)defaultPart '
                       'c\n'
                       ' |Some x=>if isCurrent defaults width x P(ExportRoundsWindow.c0 W)&&(curChunk x=?c)\n'
                       '   then computed defaults width P W owners c x\n'
                       '   else ExportOwnerStart.absent FinPart(FinOK defaults width P W owners)defaultPart '
                       'c end.\n'],
 'ExportOwnerRound': ['Definition Payload:Type:=(ExportRoundsLater.RR*nat)%type.\n',
                      'Definition RRQ defaults width P W c b(x:Payload):=ExportRoundsWindowRound.RRok '
                      'defaults width P W c b(fst x).\n',
                      'Definition discard r:=ExportRoundsLater.mkRR(ExportRoundsLater.vn '
                      'r)(ExportRoundsLater.dn r)\n'
                      ' (ExportRoundsLater.vl r)(ExportRoundsLater.dl r)(ExportRoundsLater.ve '
                      'r)(ExportRoundsLater.de r)\n'
                      ' [][][][](ExportRoundsLater.progress r)(ExportRoundsLater.bad r).\n',
                      'Definition defaultPayload:Payload:=(ExportRoundsLater.mkRR[][][][][][][][][][]0 '
                      'true,0).\n',
                      'Definition result defaults width P W(x:Cur defaults width):=\n'
                      ' ExportRoundsLater.roundR P W(curChunk x)(ExportStreamScan.records(curScan '
                      'x))(curPending x).\n',
                      'Definition computed defaults width P W(x:Cur defaults width)(Same:curStart '
                      'x=ExportRoundsWindow.c0 W/\\curPrior x=P):ORes Payload(RRQ defaults width P W).\n',
                      'Definition reply defaults width P W(cur:option(Cur defaults width)):ORes Payload(RRQ '
                      'defaults width P W).\n',
                      'Definition next defaults width P W(x:Cur defaults width):Cur defaults width:=\n'
                      ' let o:=result defaults width P W x in\n'
                      ' let tn:=nth(curChunk x)(ExportRoundsSegment.tabs(ExportRoundsWindow.names '
                      'W))(ExportRoundsChunkTable.blank Name)in\n'
                      ' let tl:=nth(curChunk x)(ExportRoundsSegment.tabs(ExportRoundsWindow.levels '
                      'W))(ExportRoundsChunkTable.blank Level)in\n'
                      ' let te:=nth(curChunk x)(ExportRoundsSegment.tabs(ExportRoundsWindow.expressions '
                      'W))(ExportRoundsChunkTable.blank Expr)in\n'
                      ' mkCur defaults width(curBytes x)(curScan x)(curScanOK defaults width x)(curPrior '
                      'x)(curStart x)(curChunk x)(ExportRoundsLater.pend o)\n'
                      ' (pending defaults width P W x)(mkKeep(ExportRoundsChunkTable.values '
                      'tn)(ExportRoundsChunkTable.values tl)(ExportRoundsChunkTable.values te))\n'
                      ' (mkHold(heldNames(held x))(heldLevels(held x))(heldExprs(held '
                      'x))(mkKeep(ExportRoundsLater.vn o)(ExportRoundsLater.vl o)(ExportRoundsLater.ve '
                      'o)))noHold.\n'],
 'ExportOwnerCollected': ['Definition idleDefault defaults width P W '
                          'c:option{v:ExportOwnerRound.Payload|forall b,ExportOwnerRound.RRQ defaults width '
                          'P W c b v}:=\n'
                          ' Some(exist _ (ExportRoundsLater.initial W c,0)(idle defaults width P W c)).\n']}
SCOPE = ('Exact value projections of owner round-zero, later-round and finish computations construct the same source '
 'ORes contracts from their executed operations, including retained previous/current arrays and pending '
 'provenance. Lawful prior/current-window and byte/index guards are proved. Exact gather recursion checks '
 'replies against the coordinator original bytes and proves final size plus per-chunk contracts. Collected '
 'actual round-zero replies construct WinInv, collected later outputs preserve it, and collected finish '
 'outputs advance the source GOK invariant. Pointer-first equality is represented by its lawful Boolean '
 'observation; persistence marks preserve these values. Full mailbox/promise/IO scheduling traces, '
 'coordinator round/stream loops and fallback state reconstruction remain to be connected; native runtime '
 'memory behavior and final compiler execution remain outside these value proofs.')
def main():
    for p,h in PINS.items():
        assert sha(ROOT.parent/p)==h,p
        for body in SOURCE_CONTROLS[p].values():contains((ROOT.parent/p).read_text(),body)
    for m,bodies in ROCQ_CONTROLS.items():
        for body in bodies:contains((ROOT/'rocq'/f'{m}.v').read_text(),body)
    print(json.dumps({'status':'passed','source_files':PINS,'complete_source_controls':SOURCE_CONTROLS,
      'rocq_sources':{f'rocq/{m}.v':sha(ROOT/'rocq'/f'{m}.v')for m in MODULES},
      'endpoints':['ExportOwnerGather.source','ExportOwnerGather.gathered','ExportOwnerStart.fromNext','ExportOwnerFinish.reply','ExportOwnerRound.reply','ExportOwnerRound.next','ExportOwnerCollected.round0','ExportOwnerCollected.later','ExportOwnerCollected.window'],'scope':SCOPE},indent=2))
if __name__=='__main__':main()
