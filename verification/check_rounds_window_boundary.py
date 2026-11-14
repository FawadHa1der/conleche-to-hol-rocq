#!/usr/bin/env python3
"""Identity gate for reviewed accepted-window source contracts."""
import hashlib,json
from pathlib import Path
from check_string_iteration_boundary import contains
ROOT=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
PINS = {'upstream-con-leche/ConLeche/Frontend/RoundsWork.lean': 'b00c145b937629de43bedacffea8bf6766553e182aef19c098ce9393cadb7ff7',
 'upstream-con-leche/ConLeche/Verify/Frontend/Rounds.lean': '031e86f1f8f61fa8792ced93abba07286725834b948530907cd2bf96f9ba5be1'}
MODULES = ['ExportRoundsChunkOffsets',
 'ExportRoundsStarts',
 'ExportRoundsAssembly',
 'ExportRoundsWindowInvariant',
 'ExportRoundsWindowSelect',
 'ExportRoundsWindowStarts',
 'ExportRoundsWindowStore',
 'ExportRoundsWindowContext',
 'ExportRoundsWindowRound',
 'ExportRoundsWindowUpdate']
SOURCE_CONTROLS = {'upstream-con-leche/ConLeche/Frontend/RoundsWork.lean': {'startsGo': 'def startsGo (ks : @& Array Keys) (i '
                                                                      'a : Nat) (acc : Array Nat) : Array '
                                                                      'Nat :=\n'
                                                                      '  if h : i < ks.size then\n'
                                                                      '    let K := ks[i]\n'
                                                                      "    let a' := if K.cnt == 0 then a "
                                                                      'else K.keyOf (K.cnt - 1) + 1\n'
                                                                      "    startsGo ks (i + 1) a' (acc.push "
                                                                      "a')\n"
                                                                      '  else acc\n'
                                                                      'termination_by ks.size - i',
                                                          "Seg.mk'": "def Seg.mk' (a : Nat) (ts : Array "
                                                                     '(CTab α)) (ks : Array Keys) : Seg α '
                                                                     ':=\n'
                                                                     '  ⟨ts, ks, startsGo ks 0 a #[a]⟩',
                                                          'Win.ofRound0': 'def Win.ofRound0 (c0 : Ctr) (os : '
                                                                          'Array R0) : Win :=\n'
                                                                          "  ⟨c0, Seg.mk' c0.n (os.map "
                                                                          '(·.n.tab)) (os.map (·.n.keys)),\n'
                                                                          "   Seg.mk' c0.l (os.map "
                                                                          '(·.l.tab)) (os.map (·.l.keys)),\n'
                                                                          "   Seg.mk' c0.e (os.map "
                                                                          '(·.e.tab)) (os.map (·.e.keys)), '
                                                                          'os.size⟩',
                                                          'Seg.setLate': 'def Seg.setLate (s : Seg α) (lvs : '
                                                                         'Array (Array α × ByteArray)) : Seg '
                                                                         'α :=\n'
                                                                         '  { s with tabs := (s.tabs.zip '
                                                                         'lvs).map fun (t, lv, ld) => { t '
                                                                         'with lv := lv, ldone := ld } }',
                                                          'Win.setLate': 'def Win.setLate (W : Win) (os : '
                                                                         'Array RR) : Win :=\n'
                                                                         '  { W with n := W.n.setLate '
                                                                         '(os.map fun o => (o.vn, o.dn)),\n'
                                                                         '           l := W.l.setLate '
                                                                         '(os.map fun o => (o.vl, o.dl)),\n'
                                                                         '           e := W.e.setLate '
                                                                         '(os.map fun o => (o.ve, o.de)) }',
                                                          'Seg.firstOK': '@[inline] def Seg.firstOK (s : @& '
                                                                         'Seg α) (c : Nat) : Bool :=\n'
                                                                         '  match s.keys[c]? with\n'
                                                                         '  | some K => K.cnt == 0 || '
                                                                         's.starts.getD c 0 ≤ K.first\n'
                                                                         '  | none => false',
                                                          'after0': 'def after0 (W : Win) (os : Array R0) : '
                                                                    'Bool :=\n'
                                                                    '  os.size == W.nc &&\n'
                                                                    '    (List.range os.size).all (fun c => '
                                                                    'match os[c]? with\n'
                                                                    '      | some o => !o.bad && W.n.firstOK '
                                                                    'c && W.l.firstOK c && W.e.firstOK c\n'
                                                                    '      | none => false)',
                                                          'Win.fullAt': 'def Win.fullAt (W : @& Win) (c : '
                                                                        'Nat) : Bool :=\n'
                                                                        '  (W.n.tabs.getD c .blank).full && '
                                                                        '(W.l.tabs.getD c .blank).full &&\n'
                                                                        '    (W.e.tabs.getD c .blank).full'},
 'upstream-con-leche/ConLeche/Verify/Frontend/Rounds.lean': {'recsOf': '@[expose] def recsOf (b : ByteArray) '
                                                                       ': Array LineRec := (scanChunk '
                                                                       'b).recs',
                                                             'chunkRecs': '@[expose] def chunkRecs (bs : '
                                                                          'List ByteArray) : List LineRec '
                                                                          ':=\n'
                                                                          '  (bs.map fun b => (recsOf '
                                                                          'b).toList).flatten',
                                                             'chunkOff': '@[expose] def chunkOff (bs : List '
                                                                         'ByteArray) (c : Nat) : Nat :=\n'
                                                                         '  ((bs.take c).map fun b => '
                                                                         '(recsOf b).size).sum',
                                                             'winCtx': '@[expose] def winCtx (P : Prior) (c0 '
                                                                       ': Ctr) (bs : List ByteArray) : WCtx '
                                                                       ':= ⟨P, c0, chunkRecs bs⟩',
                                                             'TabAt': '@[expose] def TabAt (s : Seg α) (c : '
                                                                      'Nat) (t : TB α) (Q : Array α → '
                                                                      'ByteArray → Prop) : Prop :=\n'
                                                                      '  (∃ T, s.tabs[c]? = some T ∧ T.d0 = '
                                                                      't.d ∧ T.late = t.late ∧ T.ls = t.ls ∧ '
                                                                      'Q T.lv T.ldone) ∧\n'
                                                                      '    s.keys[c]? = some t.keys',
                                                             'WinInv': '@[expose] def WinInv (P : Prior) (bs '
                                                                       ': List ByteArray) (W : Win) : Prop '
                                                                       ':=\n'
                                                                       '  W.nc = bs.length ∧ W.n.tabs.size = '
                                                                       'W.nc ∧ W.l.tabs.size = W.nc ∧ '
                                                                       'W.e.tabs.size = W.nc ∧\n'
                                                                       '  W.n.keys.size = W.nc ∧ '
                                                                       'W.l.keys.size = W.nc ∧ W.e.keys.size '
                                                                       '= W.nc ∧\n'
                                                                       '  (∀ c (h : c < bs.length), (round0 '
                                                                       'P W.c0 c (recsOf bs[c])).bad = false '
                                                                       '∧\n'
                                                                       '    TabAt W.n c (round0 P W.c0 c '
                                                                       '(recsOf bs[c])).n\n'
                                                                       '      (LateOK (winCtx P W.c0 bs) '
                                                                       'TV.n (round0 P W.c0 c (recsOf '
                                                                       'bs[c])).n) ∧\n'
                                                                       '    TabAt W.l c (round0 P W.c0 c '
                                                                       '(recsOf bs[c])).l\n'
                                                                       '      (LateOK (winCtx P W.c0 bs) '
                                                                       'TV.l (round0 P W.c0 c (recsOf '
                                                                       'bs[c])).l) ∧\n'
                                                                       '    TabAt W.e c (round0 P W.c0 c '
                                                                       '(recsOf bs[c])).e\n'
                                                                       '      (LateOK (winCtx P W.c0 bs) '
                                                                       'TV.e (round0 P W.c0 c (recsOf '
                                                                       'bs[c])).e) ∧\n'
                                                                       '    W.n.firstOK c = true ∧ '
                                                                       'W.l.firstOK c = true ∧ W.e.firstOK c '
                                                                       '= true) ∧\n'
                                                                       '  W.n.starts = startsGo W.n.keys 0 '
                                                                       'W.c0.n #[W.c0.n] ∧\n'
                                                                       '  W.l.starts = startsGo W.l.keys 0 '
                                                                       'W.c0.l #[W.c0.l] ∧\n'
                                                                       '  W.e.starts = startsGo W.e.keys 0 '
                                                                       'W.c0.e #[W.c0.e]',
                                                             'RR.lates': '@[expose] def RR.lates (r : RR) :\n'
                                                                         '    (Array Name × ByteArray) × '
                                                                         '(Array Level × ByteArray) × (Array '
                                                                         'Expr × ByteArray) :=\n'
                                                                         '  ((r.vn, r.dn), (r.vl, r.dl), '
                                                                         '(r.ve, r.de))',
                                                             'RRok': '@[expose] def RRok (P : Prior) (W : '
                                                                     'Win) (c : Nat) (b : ByteArray) (r : '
                                                                     'RR) : Prop :=\n'
                                                                     '  ∃ pend, PendOK P W.c0 c (recsOf b) '
                                                                     'pend ∧\n'
                                                                     '    RR.lates r = RR.lates (roundR P W '
                                                                     'c (recsOf b) pend) ∧\n'
                                                                     '    (roundR P W c (recsOf b) pend).bad '
                                                                     '= false'}}
ROCQ_CONTROLS = {'ExportRoundsChunkOffsets': ['Definition recsOf width '
                              'b:=ExportStreamScan.records(ExportStreamScan.scanChunk width b).\n',
                              'Definition chunkRecs width bs:=concat(map(recsOf width)bs).\n',
                              'Definition chunkOff width bs c:=fold_right Nat.add 0(map(fun b=>length(recsOf '
                              'width b))(firstn c bs)).\n',
                              'Definition winCtx width P c0 bs:=mkWCtx P c0(chunkRecs width bs).\n'],
 'ExportRoundsStarts': ['Definition next K a:=if count K=?0 then a else keyOf K(count K-1)+1.\n',
                        'Fixpoint collect ks a:=match ks with []=>[]|K::rest=>next K a::collect rest(next K '
                        'a)end.\n',
                        'Definition go ks i a acc:=acc++collect(skipn i ks)a.\n',
                        'Definition spec ks a c:=fold_left(fun a K=>next K a)(firstn c ks)a.\n'],
 'ExportRoundsAssembly': ['Definition segment A a ts ks:=ExportRoundsSegment.mkSeg A ts '
                          'ks(ExportRoundsStarts.go ks 0 a[a]).\n',
                          'Definition ofRound0 defaults c0 os:=ExportRoundsWindow.mkWin c0\n'
                          ' (segment Name(ExportRoundsCounters.names c0)(map(fun o=>ExportRoundsBuilder.tab '
                          'Name(ExportRoundsZero.defaultName defaults)(ExportRoundsZero.names o))os)(map(fun '
                          'o=>ExportRoundsBuilder.keys Name(ExportRoundsZero.names o))os))\n'
                          ' (segment Level(ExportRoundsCounters.levels c0)(map(fun '
                          'o=>ExportRoundsBuilder.tab Level(ExportRoundsZero.defaultLevel '
                          'defaults)(ExportRoundsZero.levels o))os)(map(fun o=>ExportRoundsBuilder.keys '
                          'Level(ExportRoundsZero.levels o))os))\n'
                          ' (segment Expr(ExportRoundsCounters.expressions c0)(map(fun '
                          'o=>ExportRoundsBuilder.tab Expr(ExportRoundsZero.defaultExpr '
                          'defaults)(ExportRoundsZero.expressions o))os)(map(fun o=>ExportRoundsBuilder.keys '
                          'Expr(ExportRoundsZero.expressions o))os))(length os).\n',
                          'Definition replace A(t:ExportRoundsChunkTable.CTab A)(pair:list A*list '
                          'nat):=ExportRoundsChunkTable.mkCTab A\n'
                          ' (ExportRoundsChunkTable.initial t)(ExportRoundsChunkTable.late '
                          't)(ExportRoundsChunkTable.slots t)(fst pair)(snd pair).\n',
                          'Definition setLate A(s:ExportRoundsSegment.Seg A)lvs:=ExportRoundsSegment.mkSeg '
                          'A\n'
                          ' (map(fun pair=>replace A(fst pair)(snd pair))(combine(ExportRoundsSegment.tabs '
                          's)lvs))\n'
                          ' (ExportRoundsSegment.keys s)(ExportRoundsSegment.starts s).\n',
                          'Definition setWindow W os:=ExportRoundsWindow.mkWin(ExportRoundsWindow.c0 W)\n'
                          ' (setLate Name(ExportRoundsWindow.names W)(map(fun o=>(ExportRoundsLater.vn '
                          'o,ExportRoundsLater.dn o))os))\n'
                          ' (setLate Level(ExportRoundsWindow.levels W)(map(fun o=>(ExportRoundsLater.vl '
                          'o,ExportRoundsLater.dl o))os))\n'
                          ' (setLate Expr(ExportRoundsWindow.expressions W)(map(fun o=>(ExportRoundsLater.ve '
                          'o,ExportRoundsLater.de o))os))(ExportRoundsWindow.chunks W).\n',
                          'Definition firstOK A(s:ExportRoundsSegment.Seg A)c:=match '
                          'nth_error(ExportRoundsSegment.keys s)c with\n'
                          ' |Some K=>(ExportRoundsKeys.count K=?0)||(nth c(ExportRoundsSegment.starts '
                          's)0<=?ExportRoundsKeys.first K)|None=>false end.\n',
                          'Definition after0 W os:=(length os=?ExportRoundsWindow.chunks W)&&forallb(fun '
                          'c=>match nth_error os c with\n'
                          ' |Some o=>negb(ExportRoundsZero.bad o)&&firstOK Name(ExportRoundsWindow.names '
                          'W)c&&\n'
                          ' firstOK Level(ExportRoundsWindow.levels W)c&&firstOK '
                          'Expr(ExportRoundsWindow.expressions W)c|None=>false end)(seq 0(length os)).\n',
                          'Definition fullAt W c:=ExportRoundsChunkTable.full Name(nth '
                          'c(ExportRoundsSegment.tabs(ExportRoundsWindow.names '
                          'W))(ExportRoundsChunkTable.blank Name))&&\n'
                          ' ExportRoundsChunkTable.full Level(nth '
                          'c(ExportRoundsSegment.tabs(ExportRoundsWindow.levels '
                          'W))(ExportRoundsChunkTable.blank Level))&&\n'
                          ' ExportRoundsChunkTable.full Expr(nth '
                          'c(ExportRoundsSegment.tabs(ExportRoundsWindow.expressions '
                          'W))(ExportRoundsChunkTable.blank Expr)).\n'],
 'ExportRoundsWindowInvariant': ['Definition TabAt A(s:ExportRoundsSegment.Seg A)c(t:ExportRoundsBuilder.TB '
                                 'A)(Q:list A->list nat->Prop):=\n'
                                 ' (exists T,nth_error(ExportRoundsSegment.tabs s)c=Some T/\\\n'
                                 '  ExportRoundsChunkTable.initial T=ExportRoundsBuilder.data t/\\\n'
                                 '  ExportRoundsChunkTable.late T=ExportRoundsBuilder.late t/\\\n'
                                 '  ExportRoundsChunkTable.slots T=ExportRoundsBuilder.slots '
                                 't/\\Q(ExportRoundsChunkTable.values T)(ExportRoundsChunkTable.done T))/\\\n'
                                 ' nth_error(ExportRoundsSegment.keys s)c=Some(ExportRoundsBuilder.keys A '
                                 't).\n',
                                 'Definition ChunkInv defaults width P bs W c b:=\n'
                                 ' let r:=ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 '
                                 'W)c(ExportRoundsChunkOffsets.recsOf width b)in\n'
                                 ' let G:=ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs '
                                 'in\n'
                                 ' ExportRoundsZero.bad r=false/\\\n'
                                 ' TabAt Name(ExportRoundsWindow.names W)c(ExportRoundsZero.names '
                                 'r)(ExportRoundsLate.LateOK Name G '
                                 'ExportRoundsTagged.NameValue(ExportRoundsZero.names r))/\\\n'
                                 ' TabAt Level(ExportRoundsWindow.levels W)c(ExportRoundsZero.levels '
                                 'r)(ExportRoundsLate.LateOK Level G '
                                 'ExportRoundsTagged.LevelValue(ExportRoundsZero.levels r))/\\\n'
                                 ' TabAt Expr(ExportRoundsWindow.expressions '
                                 'W)c(ExportRoundsZero.expressions r)(ExportRoundsLate.LateOK Expr G '
                                 'ExportRoundsTagged.ExprValue(ExportRoundsZero.expressions r))/\\\n'
                                 ' ExportRoundsAssembly.firstOK Name(ExportRoundsWindow.names W)c=true/\\\n'
                                 ' ExportRoundsAssembly.firstOK Level(ExportRoundsWindow.levels W)c=true/\\\n'
                                 ' ExportRoundsAssembly.firstOK Expr(ExportRoundsWindow.expressions '
                                 'W)c=true.\n',
                                 'Record WinInv defaults width P bs W:Prop:=mkWinInv{\n'
                                 ' count:ExportRoundsWindow.chunks W=length bs;\n'
                                 ' name_tables:length(ExportRoundsSegment.tabs(ExportRoundsWindow.names '
                                 'W))=ExportRoundsWindow.chunks W;\n'
                                 ' level_tables:length(ExportRoundsSegment.tabs(ExportRoundsWindow.levels '
                                 'W))=ExportRoundsWindow.chunks W;\n'
                                 ' '
                                 'expr_tables:length(ExportRoundsSegment.tabs(ExportRoundsWindow.expressions '
                                 'W))=ExportRoundsWindow.chunks W;\n'
                                 ' name_keys:length(ExportRoundsSegment.keys(ExportRoundsWindow.names '
                                 'W))=ExportRoundsWindow.chunks W;\n'
                                 ' level_keys:length(ExportRoundsSegment.keys(ExportRoundsWindow.levels '
                                 'W))=ExportRoundsWindow.chunks W;\n'
                                 ' expr_keys:length(ExportRoundsSegment.keys(ExportRoundsWindow.expressions '
                                 'W))=ExportRoundsWindow.chunks W;\n'
                                 ' chunk:forall c b,nth_error bs c=Some b->ChunkInv defaults width P bs W c '
                                 'b;\n'
                                 ' name_starts:ExportRoundsSegment.starts(ExportRoundsWindow.names '
                                 'W)=ExportRoundsStarts.go(ExportRoundsSegment.keys(ExportRoundsWindow.names '
                                 'W))0(ExportRoundsCounters.names(ExportRoundsWindow.c0 '
                                 'W))[ExportRoundsCounters.names(ExportRoundsWindow.c0 W)];\n'
                                 ' level_starts:ExportRoundsSegment.starts(ExportRoundsWindow.levels '
                                 'W)=ExportRoundsStarts.go(ExportRoundsSegment.keys(ExportRoundsWindow.levels '
                                 'W))0(ExportRoundsCounters.levels(ExportRoundsWindow.c0 '
                                 'W))[ExportRoundsCounters.levels(ExportRoundsWindow.c0 W)];\n'
                                 ' expr_starts:ExportRoundsSegment.starts(ExportRoundsWindow.expressions '
                                 'W)=ExportRoundsStarts.go(ExportRoundsSegment.keys(ExportRoundsWindow.expressions '
                                 'W))0(ExportRoundsCounters.expressions(ExportRoundsWindow.c0 '
                                 'W))[ExportRoundsCounters.expressions(ExportRoundsWindow.c0 W)]}.\n',
                                 'Definition discard r:=ExportRoundsZero.mkR0(ExportRoundsZero.names '
                                 'r)(ExportRoundsZero.levels r)(ExportRoundsZero.expressions '
                                 'r)[](ExportRoundsZero.progress r)(ExportRoundsZero.bad r).\n'],
 'ExportRoundsWindowSelect': ['Definition builder A(Sel:Sel A):ExportRoundsZero.R0->ExportRoundsBuilder.TB '
                              'A:=\n'
                              ' match Sel in Sel B return ExportRoundsZero.R0->ExportRoundsBuilder.TB B '
                              'with\n'
                              ' '
                              '|Names=>ExportRoundsZero.names|Levels=>ExportRoundsZero.levels|Expressions=>ExportRoundsZero.expressions '
                              'end.\n'],
 'ExportRoundsWindowRound': ['Definition PendOK defaults P c0 c recs '
                             'ps:=ExportRoundsZero.bad(ExportRoundsZero.round0 defaults P c0 c '
                             'recs)=false->\n'
                             ' ExportRoundsPending.PendI recs(length '
                             'recs)ps(ExportRoundsZero.names(ExportRoundsZero.round0 defaults P c0 c recs))\n'
                             ' (ExportRoundsZero.levels(ExportRoundsZero.round0 defaults P c0 c '
                             'recs))(ExportRoundsZero.expressions(ExportRoundsZero.round0 defaults P c0 c '
                             'recs)).\n',
                             'Definition lates r:=((ExportRoundsLater.vn r,ExportRoundsLater.dn '
                             'r),(ExportRoundsLater.vl r,ExportRoundsLater.dl r),(ExportRoundsLater.ve '
                             'r,ExportRoundsLater.de r)).\n',
                             'Definition live A(Sel:Sel A):ExportRoundsLater.RR->list A*list nat:=\n'
                             ' match Sel in Sel B return ExportRoundsLater.RR->list B*list nat with\n'
                             ' |Names=>fun r=>(ExportRoundsLater.vn r,ExportRoundsLater.dn r)\n'
                             ' |Levels=>fun r=>(ExportRoundsLater.vl r,ExportRoundsLater.dl r)\n'
                             ' |Expressions=>fun r=>(ExportRoundsLater.ve r,ExportRoundsLater.de r)end.\n',
                             'Definition RRok defaults width P W c b r:=exists ps,PendOK defaults '
                             'P(ExportRoundsWindow.c0 W)c(ExportRoundsChunkOffsets.recsOf width b)ps/\\\n'
                             ' lates r=lates(ExportRoundsLater.roundR P W c(ExportRoundsChunkOffsets.recsOf '
                             'width b)ps)/\\\n'
                             ' ExportRoundsLater.bad(ExportRoundsLater.roundR P W '
                             'c(ExportRoundsChunkOffsets.recsOf width b)ps)=false.\n']}
SCOPE = ('The actual scanned chunks embed at their original window offsets. Exact startsGo/ofRound0/after0 and '
 'setLate/fullAt operations are transcribed. Successful after0 over actual pending-cleared round0 outputs '
 'constructs source WinInv. Its starts equal original serial counters, stored entries are Good, and its '
 'exact geometry and earlier-entry/initial-late contracts establish the audited roundR hypotheses. '
 'Installing actual successful later-round outputs preserves WinInv using the source owner pending and RRok '
 'contracts. Full completed-window GoodTabs/serial publication, owner scheduling/protocol and native '
 'execution remain to be connected.')
def main():
    for p,h in PINS.items():
        assert sha(ROOT.parent/p)==h,p
        for body in SOURCE_CONTROLS[p].values():contains((ROOT.parent/p).read_text(),body)
    for m,bodies in ROCQ_CONTROLS.items():
        for body in bodies:contains((ROOT/'rocq'/f'{m}.v').read_text(),body)
    print(json.dumps({'status':'passed','source_files':PINS,'complete_source_controls':SOURCE_CONTROLS,
      'rocq_sources':{f'rocq/{m}.v':sha(ROOT/'rocq'/f'{m}.v')for m in MODULES},
      'endpoints':['ExportRoundsChunkOffsets.embedded','ExportRoundsWindowInvariant.ofRound0','ExportRoundsWindowStarts.starts',
        'ExportRoundsWindowStore.store','ExportRoundsWindowContext.chunk_context','ExportRoundsWindowUpdate.setWindow'],'scope':SCOPE},indent=2))
if __name__=='__main__':main()
