#!/usr/bin/env python3
"""Retain every complete declaration through an actual whole ten line."""
import argparse
from pathlib import Path
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaNameLevelState
 AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontSourceLineResultPayload AguaLFrontSourceNameLevelLines
 AguaLFrontSourceLineForward AguaLFrontSourceLinePhysical AguaLFrontSourceLineObject AguaLFrontSourceLineDispatchRun
 AguaLFrontLineInvocationRun AguaLFrontLineSelectedRun AguaLFrontSourceSubEnd AguaLFrontLineRecInvocation
 AguaCheckerSourceProgram AguaCheckerFrontLineRecCalls AguaCheckerFrontLineRecComplete
 AguaCheckerFrontLineSource AguaCheckerFrontLinePayload AguaCheckerFrontLineDriver
 AguaCheckerFrontSourceNameApply AguaCheckerFrontSourceLevelApply
 ScanTypes ScanCursor ScanCursorResult ScanFastLineLoop ScanFastLineNatural.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLArenaPool AguaLArenaNamePoolBounded
 AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaNameLevelState AguaLFrontNameTable AguaLFrontLevelTable
 AguaLFrontSourceLineResultPayload AguaLFrontSourceNameLevelLines AguaLFrontSourceLineForward AguaLFrontSourceLinePhysical
 AguaLFrontSourceLineObject AguaLFrontSourceLineDispatchRun AguaLFrontLineInvocationRun AguaLFrontLineSelectedRun
 AguaLFrontSourceSubEnd AguaLFrontLineRecInvocation ScanTypes ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke checkerLineReaders lineRecValue checkerLineRecBudget.

From ConLeche Require Import AguaCheckerFrontWholeSource AguaCheckerFrontWholeTenSource AguaCheckerByteFrame
 AguaLFrontTenSourceState AguaLFrontTenSourceRecord AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena
 AguaCheckerFrontApplyMixedNameFullHistory AguaCheckerFrontApplyMixedLevelFullHistory AguaCheckerFrontApplyTenFullHistory.
Import AguaLFrontTenSourceState AguaLFrontTenSourceRecord AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena.
From ConLeche Require Import AguaLFrontSourceExprDispatch AguaLFrontNatSpanLineResultPayload.
Import AguaLFrontSourceExprDispatch AguaLFrontNatSpanLineResultPayload.
Theorem checker_front_line_ten_full_history names levels lists graph persistent scratch fuel s cursor i record ending returned final handles nameHandles levelHandles st:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(LRExpr i(tenScanRecord record))ending->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 ParamReady(heap s)->FullDeclarationArena levels(heap s)(st_decls st)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]s=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)] /\locals final=locals s /\exists lists' graph' persistent' scratch' value st',
 applyLine st(tenFrontendLine i record)=inr st' /\
 TenSourceState names levels lists' graph' persistent' scratch'(heap final)((i,value)::handles)nameHandles levelHandles st' /\
 st_names st'=st_names st /\st_levels st'=st_levels st /\st_decls st'=st_decls st /\
 AguaL.bytes(heap final)243=AguaL.bytes(heap s)243 /\
 ParamReady(heap final)/\FullDeclarationArena levels(heap final)(st_decls st').
Proof.
 intros Size Enough Parsed Initial Ready Arena Run.
 pose proof(@checker_source_byte_frame _ _ _ _ _ _ Run 243%nat)as Input.
 pose proof(checker_front_line_source_natspan_payload(heap s)cursor _ ending Size Parsed ltac:(discriminate))as Payload.
 pose proof(checker_front_line_source_object fuel cursor s _ ending Size Enough Parsed ltac:(discriminate))as Driver.
 cbn zeta in Payload,Driver.
 set(start:=W(Z.of_nat(ScanCursor.skipWs(frontInput(heap s))(Z.to_nat(U cursor)))))in *.
 set(words:=lineRecValue checkerLineReaders(heap s)(add start(W 1)))in *.
 rewrite Driver in Run;rewrite front_line_selected_expr in Run by
 (exact(natspan_source_expr_tag(heap s)i(tenScanRecord record)(nth 1 words(W 0))(nth 2 words(W 0))
 (nth 3 words(W 0))(nth 4 words(W 0))(nth 5 words(W 0))Payload)).
 destruct(front_line_return_success _ _ _ _ Run)as[Return[applied Applied]].
 destruct(checker_apply_ten_full_history names levels lists graph persistent scratch fuel s i record
 (nth 1 words(W 0))(nth 2 words(W 0))(nth 3 words(W 0))(nth 4 words(W 0))(nth 5 words(W 0))
 applied final handles nameHandles levelHandles st Payload Initial Ready Arena Size Applied)
 as(_ & Locals & lists' & graph' & persistent' & scratch' & value & st' & Source & After & Names & Levels & Decls & ReadyFinal & ArenaFinal).
 split;[exact Return|split;[exact Locals|]].
 exists lists',graph',persistent',scratch',value,st';exact(conj Source(conj After(conj Names(conj Levels(conj Decls(conj Input(conj ReadyFinal ArenaFinal))))))).
Qed.
Print Assumptions checker_front_line_ten_full_history.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontWholeTenFullHistory.v').write_text(TEXT)
 print('Generated whole actual ten line preserving complete declaration arena.')
if __name__=='__main__':main()
