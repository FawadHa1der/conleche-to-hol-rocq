(** The concrete declarations, source name index and order-vector setting
    retained while the literal closure repeatedly invokes dependency walks. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaNameStores AguaLArenaUniverseListPhysical AguaLArenaExprObservation
 SourceHoistIndex AguaLFrontParamPutRoom AguaLHoistSourceIndex AguaLHoistFrame AguaLHoistNoteOutside
 AguaLHoistNamesFrame AguaLHoistUniverseFrame AguaLHoistExprFrame AguaLHoistDeclarationFrame AguaLHoistOrderedRows.
Import X64Words AguaL AguaLArenaNameStores AguaLArenaUniverseListPhysical AguaLArenaExprObservation
 AguaLFrontParamPutRoom AguaLHoistSourceIndex AguaLHoistFrame AguaLHoistNoteOutside AguaLHoistOrderedRows.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistEnvironment.
Record Environment names levels lists graph nameTable lookup order target total declarations m:Prop:={
 environment_names:NameStores names m;
 environment_lists:UniverseListsObserved lists m;
 environment_exprs:ExprObserved graph m;
 environment_params:ParamReady m;
 environment_index:IndexMeaning m nameTable lookup;
 environment_bounded:SourceHoistIndex.Bounded(List.length declarations)lookup;
 environment_rows:OrderedRows levels m order declarations;
 environment_total:U total=Z.of_nat(List.length declarations);
 environment_order:U order+U total<=U target
}.
Theorem frame names levels lists graph nameTable lookup order target stack total declarations before after:
 Environment names levels lists graph nameTable lookup order target total declarations before->
 HoistFrame before after->Outside target stack total before after->
 Environment names levels lists graph nameTable lookup order target total declarations after.
Proof.
 intros[Names Lists Exprs Params Index Bounded Rows Total Order]Frame Outside;constructor.
 - exact(AguaLHoistNamesFrame.stores names before after Frame Names).
 - exact(AguaLHoistUniverseFrame.observed lists before after Frame Lists).
 - exact(AguaLHoistExprFrame.observed graph before after Frame Exprs).
 - exact(AguaLHoistDeclarationFrame.parameters before after Frame Params).
 - exact(AguaLHoistNamesFrame.index names before after nameTable lookup Frame Names Index).
 - exact Bounded.
 - exact(AguaLHoistOrderedRows.frame names levels lists graph before after order target stack total declarations Frame Outside Names Lists Exprs Params Total Order Rows).
 - exact Total.
 - exact Order.
Qed.
End AguaLHoistEnvironment.
Print Assumptions AguaLHoistEnvironment.frame.
