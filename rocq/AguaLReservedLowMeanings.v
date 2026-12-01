(** The final high-array writes preserve the concrete leaf readers used by
    reserved level, universe-list and expression meanings. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameLevelState AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListRelation AguaLArenaUniverseListReadback AguaLArenaUniverseListSyntax
 AguaLFrontLowArrayFrame AguaLFrontLowArrayState AguaLFrontTenSourceState AguaLFrontEightSourceState
 AguaLFrontLevelMeaning AguaLFrontFullMemoryExprTable AguaLReservedEmptyList.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListRelation AguaLArenaUniverseListReadback AguaLArenaUniverseListSyntax
 AguaLFrontLowArrayFrame AguaLFrontLowArrayState AguaLFrontTenSourceState AguaLFrontEightSourceState
 AguaLFrontLevelMeaning AguaLFrontFullMemoryExprTable AguaLReservedEmptyList.
Unset Implicit Arguments.
Module AguaLReservedLowMeanings.
Theorem reserved_low_level names levels before after h value:
 NameLevelState names levels before->LowArrayFrame before after->FrontLevelMeaning levels before h value->FrontLevelMeaning levels after h value.
Proof.
 intros Shared Frame Meaning.
 exact(front_level_meaning_names names names levels before after h value(state_names _ _ _ Shared)
 (state_names _ _ _(low_array_shared names levels before after Frame Shared))(fun _ _ Old=>Old)Meaning).
Qed.
Theorem reserved_low_empty names levels lists graph persistent scratch before after handles nameHandles levelHandles st h:
 TenSourceState names levels lists graph persistent scratch before handles nameHandles levelHandles st->LowArrayFrame before after->
 denoteMemoryUniverseList levels before 0 0 h=Some[]->forall nf lf,denoteMemoryUniverseList levels after nf lf h=Some[].
Proof.
 intros Before Frame Empty.
 pose proof(low_array_source names levels lists graph persistent scratch before after handles nameHandles levelHandles st Before Frame)as After.
 pose proof(eight_lists _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ Before))as Lists.
 pose proof(eight_lists _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ After))as Lists'.
 apply(empty_universe_list_frame levels levels before after h);[|exact Empty].
 rewrite(universe_list_view_readback lists after h(universe_list_store_observed lists after(proj1 Lists'))),
 (universe_list_view_readback lists before h(universe_list_store_observed lists before(proj1 Lists)));reflexivity.
Qed.
Theorem reserved_low_expression names levels lists graph persistent scratch before after handles nameHandles levelHandles st nf lf h value:
 TenSourceState names levels lists graph persistent scratch before handles nameHandles levelHandles st->LowArrayFrame before after->
 FullMemoryExprMeaning levels graph before nf lf h value->FullMemoryExprMeaning levels graph after nf lf h value.
Proof.
 intros Before Frame Meaning.
 pose proof(low_array_source names levels lists graph persistent scratch before after handles nameHandles levelHandles st Before Frame)as After.
 pose proof(eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ Before))as Shared.
 pose proof(eight_shared _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ After))as Shared'.
 pose proof(eight_lists _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ Before))as Lists.
 pose proof(eight_lists _ _ _ _ _ _ _ _ _(ten_earlier _ _ _ _ _ _ _ _ _ _ _ After))as Lists'.
 exact(full_memory_expr_meaning_extend names levels lists lists graph graph before after nf lf nf lf
 (state_names _ _ _ Shared)(state_names _ _ _ Shared')
 (universe_list_store_observed lists before(proj1 Lists))(universe_list_store_observed lists after(proj1 Lists'))
 (fun _ _ Old=>Old)(fun _ _ Old=>Old)(Nat.le_refl _)(Nat.le_refl _)h value Meaning).
Qed.
End AguaLReservedLowMeanings.
Print Assumptions AguaLReservedLowMeanings.reserved_low_expression.
