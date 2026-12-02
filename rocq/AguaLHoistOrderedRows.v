(** The actual hoist order vector selects full live declaration rows and
    retains that selection through every bounded dependency traversal. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLArenaUniverseListPhysical AguaLArenaExprObservation
 AguaLPrepareUsedMeaning AguaLFrontParamPutRoom AguaLFrontDeclPushCode AguaLFrontFullDeclarationRow
 AguaLHoistFrame AguaLHoistNoteOutside AguaLHoistDeclarationFrame AguaLHoistCloseGo.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLArenaUniverseListPhysical AguaLArenaExprObservation
 AguaLPrepareUsedMeaning AguaLFrontParamPutRoom AguaLFrontDeclPushCode AguaLFrontFullDeclarationRow AguaLHoistFrame AguaLHoistNoteOutside AguaLHoistCloseGo.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistOrderedRows.
Definition OrderedRows levels m order declarations:=forall position declaration,
 nth_error declarations position=Some declaration->exists row,
 readWord m(tier0 200)(add order(W(Z.of_nat position)))=row/\FullDeclarationRow levels m row declaration.
Theorem frame names levels lists graph before after order target stack total declarations:
 HoistFrame before after->Outside target stack total before after->
 NameStores names before->UniverseListsObserved lists before->ExprObserved graph before->
 ParamReady before->U total=Z.of_nat(List.length declarations)->U order+U total<=U target->
 OrderedRows levels before order declarations->OrderedRows levels after order declarations.
Proof.
 intros Frame Outside Names Lists Observed Parameters Total Order Rows position declaration Found.
 destruct(Rows position declaration Found)as[row[Read Meaning]];exists row;split.
 - assert(Bound:(position<List.length declarations)%nat)by(apply nth_error_Some;rewrite Found;discriminate).
   rewrite(AguaLHoistNoteOutside.order_cell target stack total before after order(W(Z.of_nat position))Outside Order).
   + exact Read.
   + rewrite(preparation_index_unsigned total position)by(rewrite Total;lia);rewrite Total;lia.
 - exact(AguaLHoistDeclarationFrame.row names levels lists graph before after row declaration Frame Names Lists Observed Parameters Meaning).
Qed.
Theorem selected levels m order declarations current position declaration:
 OrderedRows levels m order declarations->U current=Z.of_nat position->nth_error declarations position=Some declaration->
 exists row,sourceRow m order current=declRowBase row/\FullDeclarationRow levels m row declaration.
Proof.
 intros Rows Current Found;destruct(Rows position declaration Found)as[row[Read Meaning]];exists row;split;[|exact Meaning].
 assert(Word:current=W(Z.of_nat position))by(rewrite <-Current;symmetry;apply W_U).
 unfold sourceRow,declRowBase;rewrite Word,Read;f_equal;apply U_injective;rewrite !mul_unsigned,Z.mul_comm;reflexivity.
Qed.
End AguaLHoistOrderedRows.
Print Assumptions AguaLHoistOrderedRows.frame.
Print Assumptions AguaLHoistOrderedRows.selected.
