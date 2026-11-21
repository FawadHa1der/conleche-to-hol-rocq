(** The computed original line_rec result has tag zero for every complete
    accepted ordinary declaration source object. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL ScanTypes ScanCursorResult ScanFastLineLoop
 AguaLFrontInputList AguaLFrontLineRecLoop AguaLFrontLineRecInvocation AguaLFrontSourceLineState AguaLFrontSourceLineFields
 AguaLFrontSourceDeclLineReader AguaLFrontSourceDeclLineView AguaLFrontDeclValidationLoop.
Import ListNotations X64Words AguaL ScanTypes ScanCursorResult AguaLFrontInputList
 AguaLFrontLineRecLoop AguaLFrontLineRecInvocation AguaLFrontSourceLineState AguaLFrontSourceLineFields
 AguaLFrontSourceDeclLineReader AguaLFrontSourceDeclLineView AguaLFrontDeclValidationLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclValidationValue.
Local Opaque word byte U W sourceLineReaders lineRecCount lineRecFuel.
Theorem ordinary_validation_value m index record ending:
 Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->OrdinaryDeclaration record->
 ScanFastLineLoop.scanLineLoop(frontInput m)(Z.to_nat(U index))true 0 0 LPAbsent=Success(LRDecl record)ending->
 nth 1(lineRecValue sourceLineReaders m index)(W 0)=W 0.
Proof.
 intros Size Ordinary Source.
 destruct(declaration_line_view _ _ _ _ Ordinary Source)
 as(kind & position & start & endpoint & closing & Field & Read & Progress & Close & End).
 destruct(line_rec_value_model sourceLineReaders m index Size)as[last Model].
 set(i:=Z.to_nat(U index))in *;assert(Index:Z.of_nat i=U index)by(unfold i;rewrite Z2Nat.id by apply(U_range _);reflexivity).
 assert(Frame:LineSourceState m i true 0 LPAbsent(lineRecInitial m index)).
 { constructor;try reflexivity;cbn[lineRecInitial setLoc locals Nat.eqb localsInit nth];rewrite Index;apply eq_sym,W_U. }
 eapply ordinary_validation_loop;[exact Size|exact Frame|reflexivity|rewrite Index;apply(U_range _)|
 exact Field|exact Read|exact Progress|exact Close|exact Model].
Qed.
End AguaLFrontDeclValidationValue.
Print Assumptions AguaLFrontDeclValidationValue.ordinary_validation_value.
