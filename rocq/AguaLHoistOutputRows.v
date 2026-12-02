(** Ordered physical output writes retain complete declaration meanings.
    Distinct source positions need not have distinct structural declarations. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia Sorting.Permutation.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLArenaUniverseListPhysical
 AguaLArenaExprObservation AguaLFrontParamPutRoom AguaLHoistOrderedRows AguaLHoistDeclarationFrame
 AguaLHoistFrame SourceHoistSort AguaLHoistCopyRows AguaLPinVectorWrites AguaLPinVectorRead AguaLPinVectorCompose.
Import ListNotations Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLArenaUniverseListPhysical
 AguaLArenaExprObservation AguaLFrontParamPutRoom AguaLHoistOrderedRows AguaLPinVectorWrites.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistOutputRows.
Local Opaque U W add readWord set64.
Theorem selected names levels lists graph before after order out declarations positions:
 NameStores names before->UniverseListsObserved lists before->ExprObserved graph before->ParamReady before->
 OrderedRows levels before order declarations->Forall(fun index=>(index<List.length declarations)%nat)positions->
 Writes out 0(AguaLHoistCopyRows.rows before order positions)before after->
 U out+Z.of_nat(List.length positions)<=wordModulus->
 OrderedRows levels after out(map(fun index=>nth index declarations(DeclBasis BasisFalse))positions).
Proof.
 intros Names Lists Observed Parameters Rows Bounds Written Small position declaration Found.
 rewrite nth_error_map in Found;destruct(nth_error positions position)as[index|]eqn:At;[|discriminate].
 injection Found as Declaration;subst declaration.
 assert(Inside:(index<List.length declarations)%nat).
 { rewrite Forall_forall in Bounds;apply Bounds;eapply nth_error_In;exact At. }
 destruct(nth_error declarations index)as[declaration|]eqn:Read;[|apply nth_error_None in Read;lia].
 rewrite(nth_error_nth declarations index(DeclBasis BasisFalse)Read).
 destruct(Rows index declaration Read)as[handle[Original Meaning]];exists handle;split.
 - pose proof(AguaLPinVectorRead.read out 0(AguaLHoistCopyRows.rows before order positions)before after position handle Written
    ltac:(unfold AguaLHoistCopyRows.rows;rewrite map_length;exact Small)
    ltac:(unfold AguaLHoistCopyRows.rows;rewrite nth_error_map,At;cbn[option_map];rewrite Original;reflexivity))as Output.
   rewrite AguaLPinVectorCompose.address_add in Output;exact Output.
 - exact(AguaLHoistDeclarationFrame.row names levels lists graph before after handle declaration
    (AguaLPinVectorWrites.frame out 0 _ before after Written)Names Lists Observed Parameters Meaning).
Qed.
Theorem source names levels lists graph before after order out declarations targets:
 NameStores names before->UniverseListsObserved lists before->ExprObserved graph before->ParamReady before->
 OrderedRows levels before order declarations->
 Writes out 0(AguaLHoistCopyRows.rows before order(SourceHoistSort.order targets(List.length declarations)))before after->
 U out+Z.of_nat(List.length declarations)<=wordModulus->
 OrderedRows levels after out(fst(SourceHoistSort.applyHoist declarations targets)).
Proof.
 intros Names Lists Observed Parameters Rows Written Small;unfold SourceHoistSort.applyHoist;cbn[fst].
 apply(selected names levels lists graph before after order out declarations(SourceHoistSort.order targets(List.length declarations))
  Names Lists Observed Parameters Rows).
 - apply Forall_forall;intros index Member.
   assert(In index(seq 0(List.length declarations))).
   { eapply Permutation_in;[apply SourceHoistSort.order_permutation|exact Member]. }
   apply in_seq in H;lia.
 - exact Written.
 - pose proof(Permutation_length(SourceHoistSort.order_permutation targets(List.length declarations)))as Length.
   rewrite seq_length in Length;rewrite Length;exact Small.
Qed.
Theorem selected_lifetime names levels lists graph before middle after order out declarations positions:
 AguaLHoistFrame.HoistFrame before after->NameStores names before->UniverseListsObserved lists before->ExprObserved graph before->ParamReady before->
 OrderedRows levels before order declarations->Forall(fun index=>(index<List.length declarations)%nat)positions->
 Writes out 0(AguaLHoistCopyRows.rows before order positions)middle after->
 U out+Z.of_nat(List.length positions)<=wordModulus->
 OrderedRows levels after out(map(fun index=>nth index declarations(DeclBasis BasisFalse))positions).
Proof.
 intros Frame Names Lists Observed Parameters Rows Bounds Written Small position declaration Found.
 rewrite nth_error_map in Found;destruct(nth_error positions position)as[index|]eqn:At;[|discriminate].
 injection Found as Declaration;subst declaration.
 assert(Inside:(index<List.length declarations)%nat).
 { rewrite Forall_forall in Bounds;apply Bounds;eapply nth_error_In;exact At. }
 destruct(nth_error declarations index)as[declaration|]eqn:Read;[|apply nth_error_None in Read;lia].
 rewrite(nth_error_nth declarations index(DeclBasis BasisFalse)Read).
 destruct(Rows index declaration Read)as[handle[Original Meaning]];exists handle;split.
 - pose proof(AguaLPinVectorRead.read out 0(AguaLHoistCopyRows.rows before order positions)middle after position handle Written
    ltac:(unfold AguaLHoistCopyRows.rows;rewrite map_length;exact Small)
    ltac:(unfold AguaLHoistCopyRows.rows;rewrite nth_error_map,At;cbn[option_map];rewrite Original;reflexivity))as Output.
   rewrite AguaLPinVectorCompose.address_add in Output;exact Output.
 - exact(AguaLHoistDeclarationFrame.row names levels lists graph before after handle declaration
    Frame Names Lists Observed Parameters Meaning).
Qed.
Theorem source_lifetime names levels lists graph before middle after order out declarations targets:
 AguaLHoistFrame.HoistFrame before after->NameStores names before->UniverseListsObserved lists before->ExprObserved graph before->ParamReady before->
 OrderedRows levels before order declarations->
 Writes out 0(AguaLHoistCopyRows.rows before order(SourceHoistSort.order targets(List.length declarations)))middle after->
 U out+Z.of_nat(List.length declarations)<=wordModulus->
 OrderedRows levels after out(fst(SourceHoistSort.applyHoist declarations targets)).
Proof.
 intros Frame Names Lists Observed Parameters Rows Written Small;unfold SourceHoistSort.applyHoist;cbn[fst].
 apply(selected_lifetime names levels lists graph before middle after order out declarations(SourceHoistSort.order targets(List.length declarations))
  Frame Names Lists Observed Parameters Rows).
 - apply Forall_forall;intros index Member.
   assert(In index(seq 0(List.length declarations))).
   { eapply Permutation_in;[apply SourceHoistSort.order_permutation|exact Member]. }
   apply in_seq in H;lia.
 - exact Written.
 - pose proof(Permutation_length(SourceHoistSort.order_permutation targets(List.length declarations)))as Length.
   rewrite seq_length in Length;rewrite Length;exact Small.
Qed.
End AguaLHoistOutputRows.
Print Assumptions AguaLHoistOutputRows.source.
