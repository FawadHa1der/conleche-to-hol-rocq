(** The actual order-vector lookup and address arithmetic select the same
    definition name as the full source row. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax SourceUsedConstants X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning
 AguaLFrontDeclPushCode AguaLFrontDeclPushGeometry AguaLHoistCloseGo AguaLHoistOrderedRows AguaLHoistOperationRow.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLFrontDeclPushCode
 AguaLFrontDeclPushGeometry AguaLHoistCloseGo AguaLHoistOrderedRows AguaLHoistOperationRow.
Unset Implicit Arguments.
Module AguaLHoistOperationSelected.
Definition Selected m address declaration:=match declaration with
 |DeclDefn cv _ _=>readWord m(tier0 67)address=W 2 /\
  FrontNameMeaning m(readWord m(tier0 67)(add address(W 1)))(cv_name cv)
 |_=>readWord m(tier0 67)address<>W 2 /\SourceUsedConstants.operation declaration=None end.
Local Opaque U W add readWord.
Theorem selected levels m order declarations current position declaration:
 OrderedRows levels m order declarations->U current=Z.of_nat position->nth_error declarations position=Some declaration->
 Selected m(sourceRow m order current)declaration.
Proof.
 intros Rows Position Found.
 destruct(AguaLHoistOrderedRows.selected levels m order declarations current position declaration Rows Position Found)
  as[row[Address Meaning]].
 pose proof(AguaLHoistOperationRow.full levels m row declaration Meaning)as Operation.
 rewrite Address;destruct declaration;cbn[Selected OperationRow]in *;
  unfold declField in Operation;rewrite add_zero in Operation;exact Operation.
Qed.
End AguaLHoistOperationSelected.
Print Assumptions AguaLHoistOperationSelected.selected.
