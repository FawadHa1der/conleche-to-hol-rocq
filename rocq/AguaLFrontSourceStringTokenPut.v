(** A validated token cursor supplies the exact body to actual str_put_esc.
    The resulting physical POOL slice is the source parser's string value,
    with UTF8 validity and all previously live pool bytes preserved. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaNamePoolBytes
  AguaLFrontInputList AguaLFrontEscapeLoopCode AguaLFrontEscapeTail AguaLFrontSourceStrPutOutput
  AguaLFrontSourceScanStringReadout AguaLFrontSourceStringInterval Scan ScanTypes.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaNamePoolBytes
  AguaLFrontInputList AguaLFrontEscapeLoopCode AguaLFrontEscapeTail AguaLFrontSourceStrPutOutput
  AguaLFrontSourceScanStringReadout AguaLFrontSourceStringInterval.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceStringTokenPut.
Local Opaque word byte U W add sub.
Theorem string_token_put p fuel name escapeName utf8Name state index cursor values final :
  lookup p name=Some(exactStrPutEscape escapeClasses escapeName utf8Name) ->
  EscapeReadContract p escapeName -> EscapeWriteContract p utf8Name -> PoolOK(heap state) ->
  Z.of_nat(List.length(bytes(heap state)243))+4<wordModulus ->
  cursor=sourceScanString(heap state)index -> cursor<>W 0 ->
  invoke p(exec p fuel)name[add index(W 1);sub cursor(W 1)]state=Ok(values,final) ->
  exists count output,values=[poolTop(heap state);count] /\
    Scan.naiveStr(skipn(Z.to_nat(U index))(frontInput(heap state)))=
      ScanTypes.ok output(skipn(Z.to_nat(U cursor))(frontInput(heap state))) /\
    Scan.validUTF8 output=true /\ U count=Z.of_nat(List.length output) /\
    namePoolBytes(heap final)(poolTop(heap state))count=output /\
    PoolOK(heap final) /\ PoolPrefixAgree(heap state)(heap final)(poolTop(heap state)).
Proof.
  intros Lookup Read Write OK Size Cursor Nonzero Run.
  destruct(source_string_interval(heap state)index cursor Size Cursor Nonzero)as[output[Parsed[Decoded[Valid Bounds]]]].
  destruct(str_put_source_output p fuel name escapeName utf8Name state(add index(W 1))(sub cursor(W 1))values final
    Lookup Read Write OK Run)as[count[stored[Values[Written[Count[Cells[Final Frame]]]]]]].
  rewrite Decoded in Written;injection Written as Same;subst stored.
  exists count,output;repeat first[assumption|split].
Qed.
Print Assumptions string_token_put.
End AguaLFrontSourceStringTokenPut.
