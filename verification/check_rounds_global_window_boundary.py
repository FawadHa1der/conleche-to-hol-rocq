#!/usr/bin/env python3
"""Identity gate for reviewed completed-window serial publication contracts."""
import hashlib,json
from pathlib import Path
from check_string_iteration_boundary import contains
ROOT=Path(__file__).resolve().parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
PINS = {'upstream-con-leche/ConLeche/Frontend/Rounds.lean': 'fc7bbc31a733a6cc0651cb8cd1634977f55416ea4d2c47b963a514a117d8ab87',
 'upstream-con-leche/ConLeche/Frontend/RoundsWork.lean': 'b00c145b937629de43bedacffea8bf6766553e182aef19c098ce9393cadb7ff7',
 'upstream-con-leche/ConLeche/Verify/Frontend/Rounds.lean': '031e86f1f8f61fa8792ced93abba07286725834b948530907cd2bf96f9ba5be1'}
MODULES = ['ExportRoundsByteWindow',
 'ExportRoundsJoinParts',
 'ExportRoundsFinishing',
 'ExportRoundsDeclarationPieces',
 'ExportRoundsFinishDeclarations',
 'ExportRoundsGlobal',
 'ExportRoundsGlobalWindow']
SOURCE_CONTROLS = {'upstream-con-leche/ConLeche/Frontend/Rounds.lean': {'scanEnds': '@[inline] def scanEnds (b : @& ByteArray) '
                                                                  '(sc : @& ScannedChunk) : Bool :=\n'
                                                                  '  match sc.stop with\n'
                                                                  '  | .tail i => i.toNat == b.size\n'
                                                                  '  | _ => false',
                                                      'GSt': 'structure GSt where\n'
                                                             '  P : Prior\n'
                                                             '  c : Ctr\n'
                                                             '  ds : Array Declaration\n'
                                                             '  lineNo : Nat\n'
                                                             '  total : Nat',
                                                      'GSt.init': 'def GSt.init : GSt := ⟨Prior.init, ⟨1, 1, '
                                                                  '0⟩, #[], 0, 0⟩'},
 'upstream-con-leche/ConLeche/Frontend/RoundsWork.lean': {'Prior.setFrom': 'def Prior.setFrom (P : Prior) (W '
                                                                           ': Win) (nn : Array (Array '
                                                                           'Name))\n'
                                                                           '    (nl : Array (Array Level)) '
                                                                           '(ne : Array (Array Expr)) : '
                                                                           'Prior :=\n'
                                                                           '  ⟨P.n.after W.n nn, P.l.after '
                                                                           'W.l nl, P.e.after W.e ne⟩'},
 'upstream-con-leche/ConLeche/Verify/Frontend/Rounds.lean': {'GOK': 'def GOK (g : GSt) : Prop :=\n'
                                                                    '  ∃ st, Reached st .empty g.lineNo '
                                                                    'g.total ∧ Holds st g.P.tabs g.c ∧ '
                                                                    'st.decls = g.ds ∧\n'
                                                                    '    g.P.Inv g.c',
                                                             'FinPart': 'structure FinPart where\n'
                                                                        '  pn : Array (Array Name)\n'
                                                                        '  pl : Array (Array Level)\n'
                                                                        '  pe : Array (Array Expr)\n'
                                                                        '  ds : Array Declaration\n'
                                                                        '  deriving Inhabited',
                                                             'FinOK': '@[expose] def FinOK (P : Prior) (W : '
                                                                      'Win) (m c : Nat) (b : ByteArray) (x : '
                                                                      'FinPart) : Prop :=\n'
                                                                      '  x.pn = finSlice P.n W.n m c ∧ x.pl '
                                                                      '= finSlice P.l W.l m c ∧ x.pe = '
                                                                      'finSlice P.e W.e m c ∧\n'
                                                                      '  scanEnds b (scanChunk b) = true ∧ '
                                                                      'W.fullAt c = true ∧ chunkDecls P W c '
                                                                      '(recsOf b) = some x.ds',
                                                             'joinN': 'def joinN (ps : Array FinPart) : '
                                                                      'Array (Array Name) := ps.foldl (fun a '
                                                                      'x => a ++ x.pn) #[]\n'
                                                                      'def joinL (ps : Array FinPart) : '
                                                                      'Array (Array Level) := ps.foldl (fun '
                                                                      'a x => a ++ x.pl) #[]\n'
                                                                      'def joinE (ps : Array FinPart) : '
                                                                      'Array (Array Expr) := ps.foldl (fun a '
                                                                      'x => a ++ x.pe) #[]\n'
                                                                      'def joinD (ps : Array FinPart) : '
                                                                      'Array Declaration := ps.foldl (fun a '
                                                                      'x => a ++ x.ds) #[]',
                                                             'joinL': 'def joinL (ps : Array FinPart) : '
                                                                      'Array (Array Level) := ps.foldl (fun '
                                                                      'a x => a ++ x.pl) #[]\n'
                                                                      'def joinE (ps : Array FinPart) : '
                                                                      'Array (Array Expr) := ps.foldl (fun a '
                                                                      'x => a ++ x.pe) #[]\n'
                                                                      'def joinD (ps : Array FinPart) : '
                                                                      'Array Declaration := ps.foldl (fun a '
                                                                      'x => a ++ x.ds) #[]',
                                                             'joinE': 'def joinE (ps : Array FinPart) : '
                                                                      'Array (Array Expr) := ps.foldl (fun a '
                                                                      'x => a ++ x.pe) #[]\n'
                                                                      'def joinD (ps : Array FinPart) : '
                                                                      'Array Declaration := ps.foldl (fun a '
                                                                      'x => a ++ x.ds) #[]',
                                                             'joinD': 'def joinD (ps : Array FinPart) : '
                                                                      'Array Declaration := ps.foldl (fun a '
                                                                      'x => a ++ x.ds) #[]'}}
ROCQ_CONTROLS = {'ExportRoundsByteWindow': ['Definition scanEnds(b:list nat)sc:=match ExportStreamScan.stop sc with\n'
                            ' |ExportStreamScan.Tail i=>i=?length b|_=>false end.\n',
                            'Definition byteOff(bs:list(list nat))k:=fold_right Nat.add 0(map (@length '
                            'nat)(firstn k bs)).\n',
                            'Definition byteSize(bs:list(list nat)):=fold_right Nat.add 0(map (@length '
                            'nat)bs).\n'],
 'ExportRoundsJoinParts': ['Definition join A B(f:A->list B)(xs:list A):=fold_left(fun acc x=>acc++f '
                           'x)xs[].\n'],
 'ExportRoundsFinishing': ['Record FinPart:=mkFinPart{pn:list(list Name);pl:list(list Level);pe:list(list '
                           'Expr);ds:list Declaration}.\n',
                           'Definition part A(Sel:Sel A):FinPart->list(list A):=match Sel in Sel B return '
                           'FinPart->list(list B)with\n'
                           ' |Names=>pn|Levels=>pl|Expressions=>pe end.\n',
                           'Definition FinOK defaults width P W owners c b x:=\n'
                           ' pn x=ExportRoundsPageSlices.finSlice Name(ExportRoundsZero.defaultName '
                           'defaults)(ExportRoundsPages.names P)(ExportRoundsWindow.names W)owners c/\\\n'
                           ' pl x=ExportRoundsPageSlices.finSlice Level(ExportRoundsZero.defaultLevel '
                           'defaults)(ExportRoundsPages.levels P)(ExportRoundsWindow.levels W)owners c/\\\n'
                           ' pe x=ExportRoundsPageSlices.finSlice Expr(ExportRoundsZero.defaultExpr '
                           'defaults)(ExportRoundsPages.expressions P)(ExportRoundsWindow.expressions '
                           'W)owners c/\\\n'
                           ' ExportRoundsByteWindow.scanEnds b(ExportStreamScan.scanChunk width '
                           'b)=true/\\ExportRoundsAssembly.fullAt W c=true/\\\n'
                           ' ExportRoundsDeclarations.chunkDecls P W c(ExportRoundsChunkOffsets.recsOf width '
                           'b)=Some(ds x).\n',
                           'Definition AllFinished defaults width P bs W ps:=length ps=length bs/\\\n'
                           ' forall c b x,nth_error bs c=Some b->nth_error ps c=Some x->FinOK defaults width '
                           'P W(length ps)c b x.\n',
                           'Definition joinN ps:=ExportRoundsJoinParts.join FinPart(list Name)pn ps.\n',
                           'Definition joinL ps:=ExportRoundsJoinParts.join FinPart(list Level)pl ps.\n',
                           'Definition joinE ps:=ExportRoundsJoinParts.join FinPart(list Expr)pe ps.\n',
                           'Definition joinD ps:=ExportRoundsJoinParts.join FinPart Declaration ds ps.\n',
                           'Definition setFrom P W nn nl ne:=ExportRoundsPages.mkPrior\n'
                           ' (ExportRoundsPublishedPages.after Name(ExportRoundsPages.names '
                           'P)(ExportRoundsWindow.names W)nn)\n'
                           ' (ExportRoundsPublishedPages.after Level(ExportRoundsPages.levels '
                           'P)(ExportRoundsWindow.levels W)nl)\n'
                           ' (ExportRoundsPublishedPages.after Expr(ExportRoundsPages.expressions '
                           'P)(ExportRoundsWindow.expressions W)ne).\n',
                           'Definition published P W ps:=setFrom P W(joinN ps)(joinL ps)(joinE ps).\n'],
 'ExportRoundsDeclarationPieces': ['Fixpoint pieces T ct chunks:=match chunks with\n'
                                   ' |[]=>[]|rs::rest=>ExportRoundsAllOK.declsAlong T ct rs[]::pieces '
                                   'T(stepAll ct rs)rest end.\n'],
 'ExportRoundsGlobal': ['Record '
                        'GSt:=mkGSt{prior:ExportRoundsPages.Prior;counters:ExportRoundsCounters.Ctr;declarations:list '
                        'Declaration;lineNo:nat;total:nat}.\n',
                        'Definition initial:=mkGSt ExportRoundsPages.initial ExportRoundsCounters.initial[]0 '
                        '0.\n',
                        'Definition GOK width g:=exists st,ExportStreamReached.Reached width st[](lineNo '
                        'g)(total g)/\\\n'
                        ' ExportRoundsHolds.Holds st(ExportRoundsPages.tabs(prior g))(counters g)/\\st_decls '
                        'st=declarations g/\\\n'
                        ' ExportRoundsWindowPublication.PriorInv(prior g)(counters g).\n'],
 'ExportRoundsGlobalWindow': ['Definition after width g bs W ps:=mkGSt(published(prior g)W '
                              'ps)(ExportRoundsWindow.cEnd W)(declarations g++joinD ps)\n'
                              ' (lineNo g+length(ExportRoundsChunkOffsets.chunkRecs width bs))(total '
                              'g+ExportRoundsByteWindow.byteSize bs).\n']}
SCOPE = ('Exact scanEnds and the guarded chunkStep connect successful record folds to the actual serial byte-parser '
 'Reached invariant. Actual FinPart/FinOK owner outputs publish the joined page slices and original '
 'declaration order. The source GSt/GOK initial and finish invariants are proved; the complete GOK.window '
 'theorem now derives serial reachability, held published tables, declarations, line counts, byte counts and '
 'prior invariants from the actual accepted window and owner finish contracts. Owner execution/identity '
 'checks and coordinator protocol, fallback state reconstruction, native IO/scheduling/compiler execution '
 'remain to be connected.')
def main():
    for p,h in PINS.items():
        assert sha(ROOT.parent/p)==h,p
        for body in SOURCE_CONTROLS[p].values():contains((ROOT.parent/p).read_text(),body)
    for m,bodies in ROCQ_CONTROLS.items():
        for body in bodies:contains((ROOT/'rocq'/f'{m}.v').read_text(),body)
    print(json.dumps({'status':'passed','source_files':PINS,'complete_source_controls':SOURCE_CONTROLS,
      'rocq_sources':{f'rocq/{m}.v':sha(ROOT/'rocq'/f'{m}.v')for m in MODULES},
      'endpoints':['ExportRoundsByteWindow.reached','ExportRoundsFinishing.publication','ExportRoundsFinishDeclarations.joined','ExportRoundsGlobal.init','ExportRoundsGlobal.finish','ExportRoundsGlobalWindow.window'],'scope':SCOPE},indent=2))
if __name__=='__main__':main()
