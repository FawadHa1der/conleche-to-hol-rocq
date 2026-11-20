(** The computed complete line_rec result retains the direct source numeric and string/list payload denotation. Arena hydration is separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontLineRecLoop AguaLFrontLineRecInvocation
 AguaLFrontNatSpanLinePayload AguaLFrontNatSpanLineResultPayload AguaLFrontSourceLineState AguaLFrontSourceLineFields AguaLFrontNatSpanLineLoopPayload AguaLFrontSourceSubEnd
 ScanTypes ScanCursorLineControl ScanCursorPayload ScanFastLineLoop.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontLineRecLoop AguaLFrontLineRecInvocation
 AguaLFrontNatSpanLinePayload AguaLFrontNatSpanLineResultPayload AguaLFrontSourceLineState AguaLFrontSourceLineFields AguaLFrontNatSpanLineLoopPayload AguaLFrontSourceSubEnd ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatSpanLineValuePayload.
Local Opaque word byte U W sourceLineReaders lineRecCount lineRecFuel.
Theorem natspan_line_value_payload m index:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 NatSpanResultPayload m(ScanFastLineLoop.scanLineLoop(frontInput m)(Z.to_nat(U index))true 0 0 LPAbsent)
 (lineRecValue sourceLineReaders m index).
Proof.
 intro Size;destruct(line_rec_value_model sourceLineReaders m index Size)as[last Model].
 set(i:=Z.to_nat(U index));assert(Index:Z.of_nat i=U index)by(unfold i;rewrite Z2Nat.id by apply(U_range _);reflexivity).
 assert(Frame:LineSourceState m i true 0 LPAbsent(lineRecInitial m index)).
 { constructor;try reflexivity;cbn[lineRecInitial setLoc locals Nat.eqb localsInit nth];rewrite Index;apply eq_sym,W_U. }
 unfold ScanFastLineLoop.scanLineLoop;rewrite ScanFastLineLoop.loop_spec.
 change(NatSpanResultPayload m(ScanCursorLineControl.scanLoop ScanCursorPayload.readers(frontInput m)i true 0 0 LPAbsent)
 (lineRecValue sourceLineReaders m index)).
 assert(Payload:NatSpanPayloadState m 0 LPAbsent(lineRecInitial m index)).
 { apply natspan_absent_initial;reflexivity. }
 exact(natspan_line_loop_payload m lineRecCount Size(lineRecInitial m index)i true 0 0 LPAbsent
 (lineRecValue sourceLineReaders m index)last Payload Frame ltac:(rewrite Index;apply(U_range _))ltac:(lia)Model).
Qed.
End AguaLFrontNatSpanLineValuePayload.
Print Assumptions AguaLFrontNatSpanLineValuePayload.natspan_line_value_payload.
