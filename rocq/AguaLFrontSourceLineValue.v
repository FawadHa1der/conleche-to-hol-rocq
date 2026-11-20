(** Complete actual line_rec value equals the direct Fast source line-loop
    endpoint, with all callee and loop success constructed independently.
    Full source payload values are threaded by the loop simulation; numeric
    representation and arena hydration remain separate obligations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontLineRecLoop AguaLFrontLineRecInvocation
 AguaLFrontSourceLineState AguaLFrontSourceLineFields AguaLFrontSourceLineLoop AguaLFrontSourceSubEnd
 ScanTypes ScanCursorLineControl ScanCursorPayload ScanFastLineLoop.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontLineRecLoop AguaLFrontLineRecInvocation
 AguaLFrontSourceLineState AguaLFrontSourceLineFields AguaLFrontSourceLineLoop AguaLFrontSourceSubEnd ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceLineValue.
Local Opaque word byte U W sourceLineReaders lineRecCount lineRecFuel.
Theorem line_value_source m index:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 hd(W 0)(lineRecValue sourceLineReaders m index)=
 W(Z.of_nat(readerEnd(ScanFastLineLoop.scanLineLoop(frontInput m)(Z.to_nat(U index))true 0 0 LPAbsent))).
Proof.
 intro Size;destruct(line_rec_value_model sourceLineReaders m index Size)as[last Model].
 set(i:=Z.to_nat(U index));assert(Index:Z.of_nat i=U index)by(unfold i;rewrite Z2Nat.id by apply(U_range _);reflexivity).
 assert(Frame:LineSourceState m i true 0 LPAbsent(lineRecInitial m index)).
 { constructor;try reflexivity;cbn[lineRecInitial setLoc locals Nat.eqb localsInit nth];rewrite Index;apply eq_sym,W_U. }
 unfold ScanFastLineLoop.scanLineLoop;rewrite ScanFastLineLoop.loop_spec.
 change(hd(W 0)(lineRecValue sourceLineReaders m index)=W(Z.of_nat(readerEnd(
 ScanCursorLineControl.scanLoop ScanCursorPayload.readers(frontInput m)i true 0 0 LPAbsent)))).
 exact(line_loop_source m lineRecCount Size(lineRecInitial m index)i true 0 0 LPAbsent
 (lineRecValue sourceLineReaders m index)last Frame ltac:(rewrite Index;apply(U_range _))ltac:(lia)Model).
Qed.
End AguaLFrontSourceLineValue.
Print Assumptions AguaLFrontSourceLineValue.line_value_source.
