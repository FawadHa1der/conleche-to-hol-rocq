(** Every ordinary or inductive declaration keeps its complete live row
    across a hoist dependency traversal, including owned parameter vectors. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLArenaUniverseListPhysical AguaLArenaExprObservation
 AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontFullDeclarationRow AguaLFrontFullDeclarationFrame
 AguaLHoistFrame AguaLHoistFullReadbackFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLArenaUniverseListPhysical AguaLArenaExprObservation
 AguaLFrontParamPutRoom AguaLFrontParamPutPrefix AguaLFrontFullDeclarationRow AguaLFrontFullDeclarationFrame AguaLHoistFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistDeclarationFrame.
Theorem read before after array address:
 HoistFrame before after->(array<75)%nat->array<>1%nat->
 readWord after(tier0 array)address=readWord before(tier0 array)address.
Proof.
 intros Frame Low Other;unfold readWord;rewrite(hoist_frame_arrays _ _ Frame(tier0 array));[reflexivity|exact Low|intro Same;apply(f_equal arr)in Same;exact(Other Same)].
Qed.
Theorem parameters before after:HoistFrame before after->ParamReady before->ParamReady after.
Proof.
 intros Frame Ready.
 assert(Array:words after(tier0 68)=words before(tier0 68))by(apply(hoist_frame_arrays _ _ Frame);[cbn[arr tier0];lia|discriminate]).
 unfold ParamReady,ParamSmall in *;rewrite Array.
 rewrite(read before after 68(W 0)Frame ltac:(lia)ltac:(discriminate));exact Ready.
Qed.
Theorem row names levels lists graph before after position declaration:
 HoistFrame before after->NameStores names before->UniverseListsObserved lists before->ExprObserved graph before->
 ParamReady before->FullDeclarationRow levels before position declaration->FullDeclarationRow levels after position declaration.
Proof.
 intros Frame Names Lists Observed Parameters Row.
 apply(full_declaration_row_prefix levels levels before after position declaration).
 - exact(AguaLHoistFullReadbackFrame.readbacks names levels lists graph before after Frame Names Lists Observed).
 - exact Parameters.
 - exact(parameters before after Frame Parameters).
 - intros address Bound;apply read;[exact Frame|lia|discriminate].
 - rewrite(read before after 68(W 0)Frame ltac:(lia)ltac:(discriminate));lia.
 - intros field Bound;apply read;[exact Frame|lia|discriminate].
 - exact Row.
Qed.
End AguaLHoistDeclarationFrame.
Print Assumptions AguaLHoistDeclarationFrame.row.
