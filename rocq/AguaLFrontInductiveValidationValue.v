(** The computed original line_rec result has tag zero for every complete
    accepted inductive declaration source object. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL ScanTypes ScanCursorResult ScanFastLineLoop
 AguaLFrontInputList AguaLFrontLineRecLoop AguaLFrontLineRecInvocation AguaLFrontSourceLineState AguaLFrontSourceLineFields
 AguaLFrontInductiveLineReader AguaLFrontInductiveLineView AguaLFrontInductiveValidationLoop.
Import ListNotations X64Words AguaL ScanTypes ScanCursorResult AguaLFrontInputList
 AguaLFrontLineRecLoop AguaLFrontLineRecInvocation AguaLFrontSourceLineState AguaLFrontSourceLineFields
 AguaLFrontInductiveLineReader AguaLFrontInductiveLineView AguaLFrontInductiveValidationLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveValidationValue.
Local Opaque word byte U W sourceLineReaders lineRecCount lineRecFuel.
Theorem inductive_validation_value m index types ctors recs ending:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 ScanFastLineLoop.scanLineLoop(frontInput m)(Z.to_nat(U index))true 0 0 LPAbsent=Success(LRDecl(DRInd types ctors recs))ending->
 nth 1(lineRecValue sourceLineReaders m index)(W 0)=W 0.
Proof.
 intros Size Source.
 destruct(inductive_line_view _ _ _ _ _ _ Source)
 as(position & start & endpoint & closing & Field & Read & Progress & Close & End).
 destruct(line_rec_value_model sourceLineReaders m index Size)as[last Model].
 set(i:=Z.to_nat(U index))in *;assert(Index:Z.of_nat i=U index)by(unfold i;rewrite Z2Nat.id by apply(U_range _);reflexivity).
 assert(Frame:LineSourceState m i true 0 LPAbsent(lineRecInitial m index)).
 { constructor;try reflexivity;cbn[lineRecInitial setLoc locals Nat.eqb localsInit nth];rewrite Index;apply eq_sym,W_U. }
 eapply inductive_validation_loop;[exact Size|exact Frame|reflexivity|rewrite Index;apply(U_range _)|
 exact Field|exact Read|exact Progress|exact Close|exact Model].
Qed.
End AguaLFrontInductiveValidationValue.
Print Assumptions AguaLFrontInductiveValidationValue.inductive_validation_value.
