(** Exact workspace retention and the existing semantic frame preserve
    every selected declaration row through a subsequent allocation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaNameLevelState
 AguaLArenaUniverseListRelation AguaLArenaUniverseListPhysical AguaLFrontTenSourceState AguaLFrontEightSourceState
 AguaLFrontParamPutRoom AguaLHoistFrame AguaLHoistOrderedRows AguaLHoistDeclarationFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaNameLevelState AguaLArenaUniverseListRelation
 AguaLArenaUniverseListPhysical AguaLFrontTenSourceState AguaLFrontEightSourceState AguaLFrontParamPutRoom
 AguaLHoistFrame AguaLHoistOrderedRows.
Unset Implicit Arguments.
Module AguaLHoistOrderedArrayFrame.
Theorem frame names levels lists graph persistent scratch handles nameHandles levelHandles raw before after order output:
 TenSourceState names levels lists graph persistent scratch before handles nameHandles levelHandles raw->ParamReady before->
 HoistFrame before after->words after(tier0 200)=words before(tier0 200)->
 OrderedRows levels before order output->OrderedRows levels after order output.
Proof.
 intros SourceState Params Frame Workspace Rows position declaration Found.
 pose proof SourceState as[[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals].
 pose proof(state_names _ _ _ Shared)as NameStores.
 pose proof(universe_list_store_observed lists before(proj1 Lists))as ListsObserved.
 destruct(Rows position declaration Found)as[row[Read Meaning]];exists row;split.
 - unfold readWord;rewrite Workspace;exact Read.
 - exact(AguaLHoistDeclarationFrame.row names levels lists graph before after row declaration Frame NameStores ListsObserved Observed Params Meaning).
Qed.
End AguaLHoistOrderedArrayFrame.
Print Assumptions AguaLHoistOrderedArrayFrame.frame.
