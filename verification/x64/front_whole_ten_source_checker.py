#!/usr/bin/env python3
"""Connect original direct scanning and front_line to all ten concrete expression cases."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_line_source_arena_checker import HEADER
TEXT=r'''
From ConLeche Require Import AguaCheckerFrontWholeSource AguaCheckerFrontTenSourceState AguaCheckerByteFrame
 AguaLFrontSourceExprDispatch AguaLFrontTenSourceState AguaLFrontTenSourceRecord AguaLFrontNatSpanLineResultPayload AguaLFrontNatSpanLinePayload AguaCheckerFrontNatSpanPayload.
Import AguaLFrontSourceExprDispatch AguaLFrontTenSourceState AguaLFrontTenSourceRecord AguaLFrontNatSpanLineResultPayload AguaLFrontNatSpanLinePayload AguaCheckerFrontNatSpanPayload.
Theorem checker_front_line_source_natspan_payload m index value ending:
 Z.of_nat(List.length(AguaL.bytes m 243))+4<wordModulus->
 ScanFastLineNatural.scanLineFwd(frontInput m)(Z.to_nat(U index))=Success value ending->value<>LRBlank->
 let start:=W(Z.of_nat(ScanCursor.skipWs(frontInput m)(Z.to_nat(U index))))in
 let words:=lineRecValue checkerLineReaders m(add start(W 1))in
 NatSpanOutputWords m value(nth 1 words(W 0))(nth 2 words(W 0))(nth 3 words(W 0))(nth 4 words(W 0))(nth 5 words(W 0)).
Proof.
 intros Size Parsed Nonblank;cbn zeta.
 destruct(line_forward_source _ _ _ _ Parsed Nonblank)as[Inside[Brace[inner[Object[Bounds End]]]]].
 set(start:=ScanCursor.skipWs(frontInput m)(Z.to_nat(U index)))in *.
 pose proof(line_input_length m)as Length.
 pose proof(checker_line_rec_natspan_payload m(add(W(Z.of_nat start))(W 1))ltac:(lia))as Payload.
 assert(Cursor:Z.to_nat(U(add(W(Z.of_nat start))(W 1)))=(start+1)%nat).
 { rewrite line_natural_next,word_constant_value by lia;apply Nat2Z.id. }
 rewrite Cursor,Object in Payload;exact Payload.
Qed.
Lemma natspan_source_expr_tag m i record tag index a b c:
 NatSpanOutputWords m(LRExpr i record)tag index a b c->7<U tag.
Proof.
 intros[Index Payload];destruct record;cbn[NatSpanPayloadWords]in Payload;destruct Payload as[Tag Rest];rewrite Tag;vm_compute;reflexivity.
Qed.
Theorem checker_front_line_ten_source names levels lists graph persistent scratch fuel s cursor i record ending returned final handles nameHandles levelHandles st:
 Z.of_nat(List.length(AguaL.bytes(heap s)243))+4<wordModulus->
 (checkerLineRecBudget(heap s)<=Datatypes.S fuel)%nat->
 ScanFastLineNatural.scanLineFwd(frontInput(heap s))(Z.to_nat(U cursor))=Success(LRExpr i(tenScanRecord record))ending->
 TenSourceState names levels lists graph persistent scratch(heap s)handles nameHandles levelHandles st->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S(Datatypes.S fuel)))"front_line"[cursor]s=Ok(returned,final)->
 returned=[W 1;W(Z.of_nat ending)] /\locals final=locals s /\exists lists' graph' persistent' scratch' value st',
 applyLine st(tenFrontendLine i record)=inr st' /\
 TenSourceState names levels lists' graph' persistent' scratch'(heap final)((i,value)::handles)nameHandles levelHandles st' /\
 st_names st'=st_names st /\st_levels st'=st_levels st /\st_decls st'=st_decls st /\
 AguaL.bytes(heap final)243=AguaL.bytes(heap s)243.
Proof.
 intros Size Enough Parsed Initial Run.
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
 destruct(checker_apply_ten_source names levels lists graph persistent scratch fuel s i record
 (nth 1 words(W 0))(nth 2 words(W 0))(nth 3 words(W 0))(nth 4 words(W 0))(nth 5 words(W 0))
 applied final handles nameHandles levelHandles st Payload Initial Size Applied)
 as(_ & Locals & lists' & graph' & persistent' & scratch' & value & st' & Source & After & Names & Levels & Decls).
 split;[exact Return|split;[exact Locals|]].
 exists lists',graph',persistent',scratch',value,st';exact(conj Source(conj After(conj Names(conj Levels(conj Decls Input))))).
Qed.
Print Assumptions checker_front_line_ten_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 if hashlib.sha256((ROOT/'con-agua-hol-light/artifact/staged/checker.prog').read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontWholeTenSource.v').write_text(HEADER+TEXT)
 print('Generated whole original front_line to mixed-ten concrete source semantics.')
if __name__=='__main__':main()
