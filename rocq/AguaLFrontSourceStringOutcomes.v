(** Nonzero and zero scanner returns correspond to the exact source
    parser success suffix and error outcome, respectively. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
  AguaLFrontSourceScanStringReadout ScanTypes Scan ScanCursorResult ScanFastString.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontSourceScanStringReadout ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceStringOutcomes.
Local Opaque word byte U W.
Theorem source_string_success m index value : value=sourceScanString m index -> value<>W 0 ->
  exists output next,value=W(Z.of_nat next) /\
    Scan.naiveStr(skipn(Z.to_nat(U index))(frontInput m))=ok output(skipn next(frontInput m)) /\
    (Z.to_nat(U index)<next<=List.length(frontInput m))%nat.
Proof.
  intros Value Nonzero;unfold sourceScanString,stringReadout in Value.
  destruct(ScanFastString.scanString(frontInput m)(Z.to_nat(U index)))as[output next|tag position]eqn:Parsed;
    [|contradiction].
  exists output,next;split;[exact Value|split].
  - pose proof(ScanFastString.refines(frontInput m)(Z.to_nat(U index)))as Source;
      rewrite Parsed in Source;cbn[ScanCursorResult.erase]in Source;symmetry;exact Source.
  - apply(ScanFastString.success_bounds _ _ _ _ Parsed).
Qed.
Theorem source_string_failure m index : Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus ->
  sourceScanString m index=W 0 ->
  exists tag,Scan.naiveStr(skipn(Z.to_nat(U index))(frontInput m))=err tag(skipn(Z.to_nat(U index))(frontInput m)).
Proof.
  intros Size Value;unfold sourceScanString,stringReadout in Value.
  destruct(ScanFastString.scanString(frontInput m)(Z.to_nat(U index)))as[output next|tag position]eqn:Parsed.
  - pose proof(ScanFastString.success_bounds _ _ _ _ Parsed)as Bounds.
    assert(InputLength:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply map_length).
    rewrite InputLength in Bounds;pose proof(f_equal U Value)as Same.
    rewrite word_constant_value in Same by lia;change(U(W 0))with 0 in Same;lia.
  - pose proof(ScanFastString.error_position _ _ _ _ Parsed)as Position;subst position;exists tag.
    pose proof(ScanFastString.refines(frontInput m)(Z.to_nat(U index)))as Source;
      rewrite Parsed in Source;cbn[ScanCursorResult.erase]in Source;symmetry;exact Source.
Qed.
Print Assumptions source_string_success.
Print Assumptions source_string_failure.
End AguaLFrontSourceStringOutcomes.
